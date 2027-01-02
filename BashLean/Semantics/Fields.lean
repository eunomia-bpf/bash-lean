import BashLean.Semantics.StaticWord

/-! # Field-producing word expansion

The field-list layer above `StaticWord`: a word expands to a list
of byte-string fields, not a single joined byte string. Most static
parts contribute exactly one field segment, but a quoted
`${!prefix@}` contributes one field per matching name (or no field
at all when nothing matches), and a quoted `${!prefix*}` always
contributes exactly one field, joined by the first character of
`IFS` as `expandNames` renders it. This is the layer `expandArgs`
reads, so command arguments and `for` lists share the same field
boundaries: no rendered string is ever split on spaces.

A word's expansion is tracked as a list of finished fields plus
the current field. The current field is empty until something
contributes to it. A quoted `${!prefix@}` closes every field
before it into the finished list and opens a fresh field per
match: with matches, the first match absorbs any bytes already
accumulated in the current field and the last match carries the
bytes that follow; with no matches, the current field continues
unchanged, so `"x${!ZZ_@}y"` yields `xy` when nothing matches.
Whether the word yields a field at the end is decided once, in
`staticFields?`: the current field is kept when a quoted part
opened it or it is nonempty. So `""${!ZZ_@}` yields one empty
field, `"${!ZZ_@}"` yields zero fields, and `"x${!ZZ_@}"` yields
`x`. An unquoted `${!prefix@}` keeps the single joined rendering
of `expandNames`, as before. A `*` expansion is a single segment
like any other part. The single-word expansion (`expandParts` /
`staticWord?`) is unchanged: it keeps joining `@` matches with a
space, as the redirection layer consumes a single string.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The `@` match list of a prefix-name expansion, or `none` for a
bad stem. Reuses `matchingNames`, so the ordering and
deduplication of `expandNames` are shared. -/
def atMatches (env : Env) (stem : ByteArray) : Option (List (List UInt8)) :=
  match String.fromUTF8? stem with
  | some stemStr =>
      if stemStr.isEmpty || !isVarName stemStr then none
      else some ((matchingNames env stemStr).map fun n => n.toUTF8.toList)
  | none => none

/-- Whether a part is a quoted part whose expansion opens a field
even when it expands to nothing: `""`, `''`, `$''`, and `$'...'`. -/
def isQuotedPart : WordPart → Bool
  | .doubleQuoted _ | .localized _ | .singleQuoted _ | .ansiCQuoted _ => true
  | _ => false

/-- All but the last match of a nonempty match list. -/
def initMatches : List (List UInt8) → List (List UInt8)
  | [] => []
  | [_] => []
  | m :: rest => m :: initMatches rest

/-- The last match of a match list, or the empty field. -/
def lastMatch : List (List UInt8) → List UInt8
  | [] => []
  | [m] => m
  | _ :: rest => lastMatch rest

/-- Fold a quoted `${!prefix@}` match list into the field state:
no matches leaves the current field untouched, so affixes join
across the expansion; one match absorbs the current field and
becomes the new current field, opened; further matches close the
current field as a finished field and continue with a fresh
current field, so the last match carries the bytes that follow. -/
def applyMatches (fields : List (List UInt8)) (cur : List UInt8) (opened : Bool) :
    List (List UInt8) → List (List UInt8) × List UInt8 × Bool
  | [] => (fields, cur, opened)
  | [m] => (fields, cur ++ m, true)
  | m :: rest => (fields ++ [cur ++ m] ++ initMatches rest, lastMatch rest, true)

mutual
/-- Continue after a quoted group: the group's result threads the
rest of the list, and an empty group (`""`) opens the current
field. -/
def continueAfterGroup (env : Env) (parts : List WordPart) (ps : List WordPart)
    (r : Option (List (List UInt8) × List UInt8 × Bool)) :
    Option (List (List UInt8) × List UInt8 × Bool) :=
  match r with
  | none => none
  | some (fields', cur', opened') =>
      expandFieldParts env ps fields' cur' (opened' || parts.isEmpty) false

/-- Expand a part list to `(finished fields, current field,
opened?)`, threading the finished fields, the current field, and
whether a quoted part has opened the current field. `quoted`
records whether the parts are inside double quotes, where an `@`
expansion splits into fields. A quoted `${!prefix@}` distributes
through `applyMatches`; every other part appends one segment to
the current field. A double-quoted group recurses with the same
current field and marks it opened when the group is empty (`""`);
a nonempty group leaves `opened` to its parts. -/
def expandFieldParts (env : Env) (parts : List WordPart) (fields : List (List UInt8))
    (cur : List UInt8) (opened : Bool) (quoted : Bool) :
    Option (List (List UInt8) × List UInt8 × Bool) :=
  match parts with
  | [] => some (fields, cur, opened)
  | .doubleQuoted ps :: rest =>
      continueAfterGroup env ps rest (expandFieldParts env ps fields cur opened true)
  | .localized ps :: rest =>
      continueAfterGroup env ps rest (expandFieldParts env ps fields cur opened true)
  | .parameter (.names stem .at) :: rest =>
      if quoted then continueAtMatches env rest fields cur opened (atMatches env stem)
      else match expandPart env (.parameter (.names stem .at)) with
        | none => none
        | some bs => expandFieldParts env rest fields (cur ++ bs) opened quoted
  | p :: rest =>
      match expandPart env p with
      | none => none
      | some bs => expandFieldParts env rest fields (cur ++ bs) (opened || isQuotedPart p) quoted

/-- Continue after a quoted `${!prefix@}`: distribute its match
list through `applyMatches` and resume the remaining parts. -/
def continueAtMatches (env : Env) (ps : List WordPart) (fields : List (List UInt8))
    (cur : List UInt8) (opened : Bool) (m : Option (List (List UInt8))) :
    Option (List (List UInt8) × List UInt8 × Bool) :=
  match m with
  | none => none
  | some ms =>
      let r := applyMatches fields cur opened ms
      expandFieldParts env ps r.1 r.2.1 r.2.2 true
end

/-- The field list of a word, decoded to strings. The current
field is kept when a quoted part opened it or it is nonempty, so
an unquoted empty expansion yields no field and a quoted empty
expansion yields one. A word that expands to no fields yields
`some []` (the `@` zero-match case); a word whose expansion is
dynamic yields `none`. -/
def staticFields? (env : Env) (w : Word) : Option (List String) :=
  match expandFieldParts env w.parts [] [] false false with
  | none => none
  | some (fields, cur, opened) =>
      (if opened || !cur.isEmpty then fields ++ [cur] else fields).mapM fun bs =>
        String.fromUTF8? (List.toByteArray bs)

end BashLean.Semantics
