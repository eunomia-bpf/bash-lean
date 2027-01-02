import BashLean.Semantics.CaseConversion
import BashLean.Syntax.Ast

namespace BashLean.Semantics

open BashLean.Syntax

/-! # Glob pattern matching for removal and replacement

The pure matcher behind `${NAME#pat}` / `${NAME##pat}` / `${NAME%pat}` /
`${NAME%%pat}` and `${NAME/pat/repl}` / `${NAME//pat/repl}` /
`${NAME/#pat/repl}` / `${NAME/%pat/repl}`. The pattern is compiled
through `compilePattern` in `StaticWord`: unquoted `*`, `?` and
bracket classes are glob operators, quoted and escaped
metacharacters stay literal, and unquoted expansions are re-read as
glob syntax. Removal takes the shortest (`#` / `%`) or longest
(`##` / `%%`) matching prefix or suffix; replacement takes the
leftmost-longest match, every non-overlapping match for `//`, or the
longest match anchored at the start or finish. -/

def globMatchFuel' : Nat → List GlobTok → List UInt8 → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | 0, _, _ => false
  | fuel + 1, .all :: ts, [] => globMatchFuel' fuel ts []
  | fuel + 1, _ :: _, [] => false
  | fuel + 1, .all :: ts, b :: bs =>
      globMatchFuel' fuel ts (b :: bs) || globMatchFuel' fuel (.all :: ts) bs
  | fuel + 1, t :: ts, b :: bs =>
      tokMatches t b && globMatchFuel' fuel ts bs

/-- Whether a compiled pattern matches the whole subject byte string. -/
def globMatches (toks : List GlobTok) (subject : List UInt8) : Bool :=
  globMatchFuel' (toks.length + subject.length + 1) toks subject

/-- The shortest prefix of `value` matched by `toks`, if any: the
first length, scanning upward from `0`, whose prefix matches. -/
def globPrefixMatch (toks : List GlobTok) (value : List UInt8) : Option Nat :=
  (List.range (value.length + 1)).find? fun k => globMatches toks (value.take k)

/-- The longest prefix of `value` matched by `toks`, if any: the
last length, scanning upward from `0`, whose prefix matches. -/
def globPrefixMatchLongest (toks : List GlobTok) (value : List UInt8) : Option Nat :=
  ((List.range (value.length + 1)).filter fun k => globMatches toks (value.take k)).getLast?

/-- The shortest suffix of `value` matched by `toks`, if any, as its
length: the first length, scanning upward from `0`, whose suffix
matches. -/
def globSuffixMatch (toks : List GlobTok) (value : List UInt8) : Option Nat :=
  (List.range (value.length + 1)).find?
    fun k => globMatches toks (value.drop (value.length - k))

/-- The longest suffix of `value` matched by `toks`, if any, as its
length: the last length, scanning upward from `0`, whose suffix
matches. -/
def globSuffixMatchLongest (toks : List GlobTok) (value : List UInt8) : Option Nat :=
  ((List.range (value.length + 1)).filter
    fun k => globMatches toks (value.drop (value.length - k))).getLast?

/-- Remove the prefix or suffix of `value` matched by `toks`:
the shortest match for `#` / `%`, the longest for `##` / `%%`.
No match leaves the value unchanged. -/
def globRemove (side : Side) (longest : Bool) (toks : List GlobTok)
    (value : List UInt8) : List UInt8 :=
  match side with
  | .start =>
    match (if longest then globPrefixMatchLongest toks value
           else globPrefixMatch toks value) with
    | some k => value.drop k
    | none => value
  | .finish =>
    match (if longest then globSuffixMatchLongest toks value
           else globSuffixMatch toks value) with
    | some k => value.take (value.length - k)
    | none => value

/-- The leftmost match of `toks` in `value`, as the offset of the
match and its length: offsets are tried left to right, and at each
offset the longest length first, so the first hit is the leftmost
and longest match. -/
def globFind (toks : List GlobTok) (value : List UInt8) : Option (Nat × Nat) :=
  ((List.range (value.length + 1)).flatMap fun off =>
    (List.range (value.length - off + 1)).reverse.map fun len => (off, len)
  ).find? fun p => globMatches toks (value.drop p.1 |>.take p.2)

/-- One piece of a compiled replacement: literal bytes, or the
matched text itself, which an unquoted `&` stands for. -/
inductive ReplPiece where
  | lit (bs : List UInt8)
  | matched
  deriving Repr, DecidableEq

/-- Splice a compiled replacement for a match of length `len` at
offset `off`: literal pieces verbatim, `matched` pieces as the
matched bytes. -/
def spliceRepl (pieces : List ReplPiece) (value : List UInt8)
    (off len : Nat) : List UInt8 :=
  pieces.flatMap fun piece => match piece with
    | .lit bs => bs
    | .matched => value.drop off |>.take len

/-- Replace every non-overlapping match of `toks` in `value` by
the compiled replacement, with fuel. After a match, scanning
resumes just past the match; a zero-length match advances one
byte, so each step consumes at least one byte and `value.length
+ 1` fuel always suffices. -/
def globReplaceAllFuel : Nat → List GlobTok → List ReplPiece → List UInt8 → List UInt8
  | 0, _, _, value => value
  | fuel + 1, toks, repl, [] => []
  | fuel + 1, toks, repl, value =>
    match globFind toks value with
    | none => value
    | some (off, len) =>
      match len with
      | 0 => (value.take off) ++ spliceRepl repl value off 0 ++
          value[off]! :: globReplaceAllFuel fuel toks repl (value.drop (off + 1))
      | len + 1 => (value.take off) ++ spliceRepl repl value off (len + 1) ++
          globReplaceAllFuel fuel toks repl (value.drop (off + (len + 1)))

/-- Replace every non-overlapping match of `toks` in `value` by
the compiled replacement. -/
def globReplaceAll (toks : List GlobTok) (repl : List ReplPiece)
    (value : List UInt8) : List UInt8 :=
  globReplaceAllFuel (value.length + 1) toks repl value

/-- Replace according to the mode: the first match, every
non-overlapping match, or the match anchored at the start or
finish of the value. An anchored replacement uses the longest
match at that end. -/
def globReplace : ReplaceMode → List GlobTok → List ReplPiece → List UInt8 → List UInt8
  | .first, toks, repl, value =>
    if toks.isEmpty then value
    else match globFind toks value with
    | none => value
    | some (off, len) => (value.take off) ++ spliceRepl repl value off len ++
      value.drop (off + len)
  | .all, toks, repl, value => if toks.isEmpty then value else globReplaceAll toks repl value
  | .anchored .start, toks, repl, value =>
    match globPrefixMatchLongest toks value with
    | some k => spliceRepl repl value 0 k ++ value.drop k
    | none => value
  | .anchored .finish, toks, repl, value =>
    match globSuffixMatchLongest toks value with
    | some k => value.take (value.length - k) ++ spliceRepl repl value (value.length - k) k
    | none => value

end BashLean.Semantics
