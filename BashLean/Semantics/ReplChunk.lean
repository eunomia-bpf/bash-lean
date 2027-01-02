import BashLean.Syntax.Ast

/-!
# Compiled replacements

A compiled replacement for `${NAME/pat/repl}`: literal byte pieces and
markers for the matched text, where an unquoted `&` in the operand
stands for the matched text in Bash. These helpers depend only on the
pattern matcher `hasPrefix` and the `ReplaceMode` type.
-/

namespace BashLean.Semantics

open BashLean.Syntax

/-- A literal pattern byte string's match at the head of a value. -/
def hasPrefix (pat value : List UInt8) : Bool :=
  match pat, value with
  | [], _ => true
  | _ :: _, [] => false
  | b :: ps, c :: cs => b == c && hasPrefix ps cs

/-- One piece of a compiled replacement: literal bytes, or the matched
text for an unquoted `&`. -/
inductive ReplChunk where
  | bytes (bs : List UInt8)
  | matched
deriving Repr, DecidableEq

/-- Render compiled replacement chunks against a matched byte string. -/
def renderRepl : List ReplChunk → List UInt8 → List UInt8
  | [], _ => []
  | .bytes bs :: cs, matched => bs ++ renderRepl cs matched
  | .matched :: cs, matched => matched ++ renderRepl cs matched

/-- Replace the first occurrence of a literal pattern in `value` with a
compiled replacement; the value is unchanged when the pattern does not
occur. -/
def replaceFirstC (pat : List UInt8) (chunks : List ReplChunk) : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if hasPrefix pat (b :: bs)
               then renderRepl chunks (List.take pat.length (b :: bs)) ++ bs.drop (pat.length - 1)
               else b :: replaceFirstC pat chunks bs

/-- Replace every non-overlapping occurrence of a literal pattern in
`value` with a compiled replacement, scanning left to right. An empty
pattern leaves the value unchanged. -/
def replaceAllC : List UInt8 → List ReplChunk → List UInt8 → List UInt8
  | [], _, value => value
  | _ :: _, _, [] => []
  | pat@(_ :: _), chunks, b :: bs =>
    if hasPrefix pat (b :: bs)
    then renderRepl chunks (List.take pat.length (b :: bs)) ++ replaceAllC pat chunks (bs.drop (pat.length - 1))
    else b :: replaceAllC pat chunks bs
termination_by _ _ value => value.length
decreasing_by
  · rw [List.length_drop]
    simp only [List.length_cons]
    omega
  · simp only [List.length_cons]
    omega

/-- Replace a literal pattern according to the mode, rendering a compiled
replacement against each match. -/
def replaceModeC : ReplaceMode → List UInt8 → List ReplChunk → List UInt8 → List UInt8
  | .first, pat, chunks, value => replaceFirstC pat chunks value
  | .all, pat, chunks, value => replaceAllC pat chunks value
  | .anchored .start, pat, chunks, value =>
    if hasPrefix pat value then renderRepl chunks (value.take pat.length) ++ value.drop pat.length
    else value
  | .anchored .finish, pat, chunks, value =>
    if pat.length ≤ value.length && hasPrefix pat (value.drop (value.length - pat.length))
    then value.take (value.length - pat.length) ++ renderRepl chunks (value.drop (value.length - pat.length))
    else value

end BashLean.Semantics
