import BashLean.Semantics.StaticWord

/-!
# Argument-word expansion

Expanding a command's argument words into fields, including the
field splitting of unquoted `$@` / `$*` on `IFS`.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Split one field on `IFS`: any character of `IFS` separates
fields, and empty fields between separators are dropped (a
leading separator does not produce an empty field either), as
Bash word splitting does for unquoted `$@` / `$*`. An unset
`IFS` is the default space-tab-newline. -/
def splitIwsGo (seps : List Char) : List Char → String → List String
  | [], acc => if acc.isEmpty then [] else [acc]
  | c :: cs, acc => if c ∈ seps then (if acc.isEmpty then [] else [acc]) ++ splitIwsGo seps cs "" else splitIwsGo seps cs (acc.push c)

def splitIws (ctx : WEnv) (s : String) : List String :=
  splitIwsGo ((Env.lookup ctx.env "IFS").getD " \t\n").toList s.toList ""

/-- Whether a word is exactly a bare `$@` or `$*` parameter. -/
def isAtStarWord (w : Word) : Option SpecialParam :=
  match w.parts with
  | [.parameter (.bare (.special sp))] => some sp
  | _ => none

/-- Whether a word is exactly a double-quoted `$@` or `$*` parameter. -/
def isQuotedAtStarWord (w : Word) : Option SpecialParam :=
  match w.parts with
  | [.doubleQuoted [.parameter (.bare (.special sp))]] => some sp
  | _ => none

/-- Expand argument words, in order. An unquoted empty expansion yields no field; a quoted word always yields one field, possibly empty. A bare `$@` splits each parameter on IFS whitespace; a bare `$*` joins the parameters with the first character of `IFS` and then splits; a double-quoted `$@` keeps one field per parameter and a double-quoted `$*` yields the single joined string, as in Bash. -/
def expandArgs (ctx : WEnv) : List Word → Option (List String)
  | [] => some []
  | w :: ws =>
    match isQuotedAtStarWord w with
    | some .at =>
      match expandArgs ctx ws with
      | none => none
      | some rest => some (ctx.params ++ rest)
    | some .star =>
      match expandArgs ctx ws with
      | none => none
      | some rest =>
        match expandSpecial ctx .star with
        | none => none
        | some bs =>
          match String.fromUTF8? bs.toByteArray with
          | none => none
          | some joined => some (joined :: rest)
    | some _ => none
    | none =>
      match isAtStarWord w with
      | some .at =>
        match expandArgs ctx ws with
        | none => none
        | some rest => some ((ctx.params.flatMap (splitIws ctx)) ++ rest)
      | some .star =>
        match expandArgs ctx ws with
        | none => none
        | some rest =>
          match expandSpecial ctx .star with
          | none => none
          | some bs =>
            match String.fromUTF8? bs.toByteArray with
            | none => none
            | some joined => some ((splitIws ctx joined) ++ rest)
      | some _ => none
      | none =>
        match staticString? ctx w with
        | none => none
        | some s =>
          match expandArgs ctx ws with
          | none => none
          | some rest =>
              if s.isEmpty && !wordHasQuotedPart w then some rest
              else some (s :: rest)

end BashLean.Semantics
