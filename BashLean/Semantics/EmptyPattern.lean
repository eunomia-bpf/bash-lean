import BashLean.Syntax.Ast
import BashLean.Semantics.LiteralMatch

/-!
# Empty patterns

GNU Bash 5.2 reads an empty pattern as matching the empty string at
the start of the value. Removing an empty pattern leaves the value
unchanged; an unanchored replacement with an empty pattern leaves
the value unchanged, while an anchored replacement (`/#pat/repl`,
`/%pat/repl`) inserts the replacement at the start or the end. In a case
conversion, a pattern that expands to nothing without quotes (`${X^^$E}`)
is the same as no pattern, so each character converts. A quoted empty
pattern matches no character.

The helpers here are pure byte-string functions. `StaticWord` keeps
its existing guards for glob metacharacters, quoted or escaped
pieces, and dynamic operands, and only consults these helpers when
the pattern expanded to `[]` and the pattern operand is built solely
from unquoted literals, continuations and expansions.
-/

namespace BashLean.Semantics

open BashLean.Syntax

/-- Replacement of an empty pattern: unanchored modes leave the value
unchanged; the anchored modes insert the replacement at the start
or the end of the value. -/
def emptyReplaceMode : ReplaceMode → List UInt8 → List UInt8 → List UInt8
  | .first, _repl, value => value
  | .all, _repl, value => value
  | .anchored .start, repl, value => repl ++ value
  | .anchored .finish, repl, value => value ++ repl

/-- Whether a pattern or replacement byte string is a plain literal: no
glob metacharacters, quoting characters, backslashes or substitution
syntax. Any other byte stays legal in the pattern language but would need
matching against a glob or against quoting rules this fragment does not
model, so it is rejected. -/
def literalBytesOk : List UInt8 → Bool
  | [] => true
  | b :: bs => !([42, 63, 91, 93, 92, 39, 34, 36, 96].contains b) && literalBytesOk bs

/-- Whether a replacement is a plain literal. Bash 5.2 replaces an unquoted `&`
with the matched text, so `&` is rejected too. -/
def replacementBytesOk (bs : List UInt8) : Bool :=
  literalBytesOk bs && !bs.contains 38

/-- Whether a pattern or replacement operand is built only from unquoted
literals and continuations: a quoted or escaped piece expands to the same
bytes as the plain literal, but Bash keeps the quote or backslash in the
pattern and matches that byte, so such operands are rejected rather than
matched literally. -/
def literalPartsOk : List WordPart → Bool
  | [] => true
  | .literal _ :: ps => literalPartsOk ps
  | .continuation :: ps => literalPartsOk ps
  | _ :: _ => false

/-- Whether a pattern operand may take the empty-pattern reading: built
solely from unquoted literals, continuations and expansions. Quoted or
escaped pieces keep their quote or backslash bytes in the pattern in
Bash, so they reject even when they expand to nothing. -/
def emptyPatternPartsOk : List WordPart → Bool
  | [] => true
  | .literal _ :: ps => emptyPatternPartsOk ps
  | .continuation :: ps => emptyPatternPartsOk ps
  | .parameter _ :: ps => emptyPatternPartsOk ps
  | .arithmetic _ _ :: ps => emptyPatternPartsOk ps
  | _ :: _ => false

/-- Whether an empty case-conversion pattern has no quotes for sure. The
expansion `${E:-""}` gives a quoted empty pattern, and the bytes do not show
that, so only plain parameters pass. -/
def emptyCasePartsOk : List WordPart → Bool
  | [] => true
  | .literal _ :: ps | .continuation :: ps => emptyCasePartsOk ps
  | .parameter (.bare _) :: ps | .parameter (.braced _ _ .value) :: ps => emptyCasePartsOk ps
  | _ :: _ => false

end BashLean.Semantics
