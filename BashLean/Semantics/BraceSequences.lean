import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# Brace expansion

The statically determined fragment of brace expansion for
`BashLean.Semantics.StaticWord`: alternatives `{a,b,...}` and sequences
`{x..y}` / `{x..y..step}`, for integer and single-letter endpoints.

Brace expansion runs before other expansions in Bash and yields a list
of words, so a brace part expands to a list of byte strings, combined
with the surrounding parts by cartesian product. A word whose expansion
has exactly one word is the single result `staticWord?` reports; any
other count rejects with `none`, rather than guessing a join.

The parser only produces a `sequence` when both endpoints parse as
integers or single letters and the step, when present, parses as an
integer, so the readers here re-check that shape and reject anything
else. Integer endpoints read in decimal (never octal or hex) with an
optional sign, bounded by the signed 64-bit range Bash uses for sequence
endpoints; a step's sign is ignored and a zero step steps by one. The
padding follows Bash: only when an endpoint has a leading zero, and
then to the longer endpoint string, sign included. Letter endpoints
step by one code point through the ASCII
letters; every other byte is rejected.

A sequence that would generate more than the `2 ^ 22` words Bash
allows rejects with `none`, before any list is built, so the count
check is a decision on the endpoints, not a materialisation.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The most words a brace sequence may generate. Bash refuses a
sequence whose word count already exceeds this limit. -/
def braceLimit : Nat := 2 ^ 22

/-- Is `s` a decimal integer with an optional sign, with no other
characters? -/
def isSignedDecimal (s : String) : Bool :=
  match s.toList with
  | [] => false
  | '+' :: ds => !ds.isEmpty && ds.all Char.isDigit
  | '-' :: ds => !ds.isEmpty && ds.all Char.isDigit
  | d :: ds => d.isDigit && ds.all Char.isDigit

/-- The digit characters of a signed decimal, dropping the sign. -/
def digitChars (s : String) : List Char :=
  match s.toList with
  | '+' :: ds => ds
  | '-' :: ds => ds
  | ds => ds

/-- The width of a signed decimal, sign excluded. -/
def decimalWidth (s : String) : Nat := (digitChars s).length

/-- Read a signed decimal as an integer, or `none` when it is not one
or its magnitude reaches `2 ^ 63` in either direction, except for the
negative endpoint `-2 ^ 63` itself. The magnitude is built in `Nat`,
so conversion stays exact. -/
def decimalValue? (s : String) : Option Int :=
  if !isSignedDecimal s then none
  else
    let mag := (digitChars s).foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) (0 : Nat)
    if mag > 2 ^ 63 || (mag = 2 ^ 63 && !s.startsWith "-") then none
    else some (if s.startsWith "-" then -(mag : Int) else (mag : Int))

/-- Pad the decimal rendering of `n` to total `width` with leading
zeros. A negative sign occupies one of the `width` positions, so the
digits pad to `width - 1`. A `width` of zero leaves `n` unpadded. -/
def padDecimal (width : Nat) (n : Int) : String :=
  let digits := if n < 0 then (-n).repr.toList else n.repr.toList
  let pad := List.replicate ((if n < 0 then width - 1 else width) - digits.length) '0'
  if n < 0 then String.ofList ('-' :: pad ++ digits) else String.ofList (pad ++ digits)

/-- The padding width of an integer sequence: Bash pads only when one
of the endpoints has a leading zero, and then to the longer endpoint
string, sign included. -/
def seqWidth (aS bS : String) : Nat :=
  let hasLeadingZero (s : String) : Bool :=
    let ds := digitChars s
    ds.length > 1 && ds.head? == some '0'
  if hasLeadingZero aS || hasLeadingZero bS then max aS.length bS.length else 0

/-- Is `c` one of the ASCII letters Bash steps through in a letter
sequence? -/
def isAsciiLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- The number of integers in a sequence from `lo` to `hi` stepping by
a positive `st` in the direction from `lo` to `hi`. -/
def seqCount (lo hi st : Int) : Nat :=
  if lo = hi then 1
  else if lo < hi then ((hi - lo).toNat / st.toNat) + 1
  else ((lo - hi).toNat / st.toNat) + 1

/-- The positive step of a sequence: an absent step is `1`, a zero
step is `1`, and any other step is its absolute value. -/
def stepValue? (step : Option ByteArray) : Option Int :=
  match step with
  | none => some 1
  | some raw =>
    match String.fromUTF8? raw with
    | some txt =>
      match decimalValue? txt with
      | some v => some (if v = 0 then 1 else v.natAbs)
      | none => none
    | none => none

/-- The values of an integer sequence, or `none` when an endpoint or
the step does not read as a decimal integer, or the sequence would
exceed `braceLimit` words. -/
def intSequence? (a b : ByteArray) (step : Option ByteArray) : Option (List String) :=
  match String.fromUTF8? a, String.fromUTF8? b, stepValue? step with
  | some aS, some bS, some st =>
    match decimalValue? aS, decimalValue? bS with
    | some lo, some hi =>
      if seqCount lo hi st > braceLimit then none
      else
        let width := seqWidth aS bS
        let dir : Int := if lo ≤ hi then 1 else -1
        some ((List.range (seqCount lo hi st)).map
          fun (k : Nat) => padDecimal width (lo + dir * (k : Int) * st))
    | _, _ => none
  | _, _, _ => none

/-- The values of a letter sequence, or `none` when an endpoint is not
a single ASCII letter, the step does not read as an integer, or the
sequence would exceed `braceLimit` words. -/
def letterSequence? (a b : ByteArray) (step : Option ByteArray) : Option (List String) :=
  match String.fromUTF8? a, String.fromUTF8? b, stepValue? step with
  | some aS, some bS, some st =>
    match aS.toList, bS.toList with
    | [ca], [cb] =>
      if !isAsciiLetter ca || !isAsciiLetter cb then none
      else
        let lo : Int := ca.toNat
        let hi : Int := cb.toNat
        if seqCount lo hi st > braceLimit then none
        else
          let dir : Int := if lo ≤ hi then 1 else -1
          some ((List.range (seqCount lo hi st)).map
            fun (k : Nat) => String.ofList [Char.ofNat (lo + dir * (k : Int) * st).toNat])
    | _, _ => none
  | _, _, _ => none

/-- Expand a sequence part into its words, or `none` when neither the
integer nor the letter reading applies. -/
def expandSequence (a b : ByteArray) (step : Option ByteArray) : Option (List (List UInt8)) :=
  (intSequence? a b step).or (letterSequence? a b step) |>.map (fun ss => ss.map (·.toUTF8.toList))
