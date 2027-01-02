import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.BraceSequences

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Brace expansion proofs

Proofs for the brace-expansion fragment in
`BashLean.Semantics.BraceSequences` and `BashLean.Semantics.StaticWord`:
integer and letter sequences, padding, direction, step handling, the
word limit, and the single-word boundary of `staticWord?`.
-/

namespace BashLean.Semantics

/-- The sequence count of a forward run is the number of steps. -/
theorem seqCount_forward (lo hi st : Int) (hlo : lo < hi) (hst : 0 < st) :
    seqCount lo hi st = ((hi - lo).toNat / st.toNat) + 1 := by
  unfold seqCount
  rw [if_neg (by omega), if_pos hlo]

/-- The sequence count of a backward run is the number of steps. -/
theorem seqCount_backward (lo hi st : Int) (hlo : hi < lo) (hst : 0 < st) :
    seqCount lo hi st = ((lo - hi).toNat / st.toNat) + 1 := by
  unfold seqCount
  rw [if_neg (by omega), if_neg (by omega)]

/-- The sequence count of a single point is one. -/
theorem seqCount_self (lo : Int) (st : Int) : seqCount lo lo st = 1 := by
  simp [seqCount]

/-- A zero step steps by one. -/
theorem stepValue?_zero : stepValue? (some "0".toUTF8) = some 1 := by
  simp [stepValue?, decimalValue?, isSignedDecimal, digitChars, fromUTF8?_toByteArray]

/-- A negative step is its absolute value. -/
theorem stepValue?_neg : stepValue? (some "-2".toUTF8) = some 2 := by
  simp [stepValue?, decimalValue?, isSignedDecimal, digitChars, fromUTF8?_toByteArray]

/-- An absent step steps by one. -/
theorem stepValue?_none : stepValue? none = some 1 := rfl

/-- A decimal literal reads as its value. -/
theorem decimalValue?_12 : decimalValue? "12" = some 12 := by
  simp [decimalValue?, isSignedDecimal, digitChars]

/-- A signed decimal literal reads as its signed value. -/
theorem decimalValue?_neg01 : decimalValue? "-01" = some (-1) := by
  simp [decimalValue?, isSignedDecimal, digitChars]

/-- The integer sequence `{1..3}`. -/
theorem intSequence?_1_3 : intSequence? "1".toUTF8 "3".toUTF8 none = some ["1", "2", "3"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- The integer sequence `{3..1}` runs backwards. -/
theorem intSequence?_3_1 : intSequence? "3".toUTF8 "1".toUTF8 none = some ["3", "2", "1"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- The integer sequence `{1..5..2}` skips. -/
theorem intSequence?_step : intSequence? "1".toUTF8 "5".toUTF8 (some "2".toUTF8) =
    some ["1", "3", "5"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- A zero step is one. -/
theorem intSequence?_step_zero : intSequence? "1".toUTF8 "3".toUTF8 (some "0".toUTF8) =
    some ["1", "2", "3"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- A negative step is its absolute value. -/
theorem intSequence?_step_neg : intSequence? "1".toUTF8 "5".toUTF8 (some "-2".toUTF8) =
    some ["1", "3", "5"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- A leading zero pads every generated number. -/
theorem intSequence?_pad : intSequence? "01".toUTF8 "03".toUTF8 none =
    some ["01", "02", "03"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- Padding follows the wider endpoint even when it is the second one. -/
theorem intSequence?_pad_second : intSequence? "1".toUTF8 "03".toUTF8 none =
    some ["01", "02", "03"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- Negative numbers keep the sign outside the padding. -/
theorem intSequence?_pad_neg : intSequence? "-01".toUTF8 "01".toUTF8 none =
    some ["-01", "000", "001"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- A plus sign drops out of the output but counts toward the width. -/
theorem intSequence?_pad_plus : intSequence? "1".toUTF8 "+03".toUTF8 none =
    some ["001", "002", "003"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- A single point sequence has one element. -/
theorem intSequence?_single : intSequence? "2".toUTF8 "2".toUTF8 none = some ["2"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- The letter sequence `{a..c}`. -/
theorem letterSequence?_a_c : letterSequence? "a".toUTF8 "c".toUTF8 none =
    some ["a", "b", "c"] := by
  simp [letterSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount,
    braceLimit, isAsciiLetter, fromUTF8?_toByteArray]
  decide

/-- The letter sequence `{c..a}` runs backwards. -/
theorem letterSequence?_c_a : letterSequence? "c".toUTF8 "a".toUTF8 none =
    some ["c", "b", "a"] := by
  simp [letterSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount,
    braceLimit, isAsciiLetter, fromUTF8?_toByteArray]
  decide

/-- The letter sequence `{a..e..2}` skips. -/
theorem letterSequence?_step : letterSequence? "a".toUTF8 "e".toUTF8 (some "2".toUTF8) =
    some ["a", "c", "e"] := by
  simp [letterSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount,
    braceLimit, isAsciiLetter, fromUTF8?_toByteArray]
  decide

/-- A non-letter endpoint rejects. -/
theorem letterSequence?_nonletter : letterSequence? "a".toUTF8 "1".toUTF8 none = none := by
  simp [letterSequence?, stepValue?, isAsciiLetter, fromUTF8?_toByteArray]

/-- A multi-character endpoint rejects. -/
theorem letterSequence?_long : letterSequence? "aa".toUTF8 "ab".toUTF8 none = none := by
  simp [letterSequence?, stepValue?, fromUTF8?_toByteArray]

/-- A sequence beyond the word limit rejects. -/
theorem intSequence?_limit : intSequence? "1".toUTF8 "4194305".toUTF8 none = none := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    fromUTF8?_toByteArray]

/-- A non-decimal endpoint rejects. -/
theorem intSequence?_bad : intSequence? "1".toUTF8 "x".toUTF8 none = none := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, fromUTF8?_toByteArray]

/-- A sequence at the signed 64-bit edge reads. -/
theorem intSequence?_min : intSequence? "-9223372036854775808".toUTF8
    "-9223372036854775806".toUTF8 none =
    some ["-9223372036854775808", "-9223372036854775807", "-9223372036854775806"] := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    seqWidth, padDecimal, fromUTF8?_toByteArray]
  decide

/-- A magnitude of `2 ^ 63` on the positive side rejects. -/
theorem intSequence?_overflow : intSequence? "9223372036854775808".toUTF8
    "9223372036854775809".toUTF8 none = none := by
  simp [intSequence?, stepValue?, decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit,
    fromUTF8?_toByteArray]

/-- A multi-word brace expansion has no single-word result. -/
theorem staticWord?_alternatives_none (env : Env) :
    staticWord? env ⟨⟨0, 0⟩, [.alternatives [.literal "a".toUTF8] [.literal "b".toUTF8] []]⟩ =
      none := by
  simp [staticWord?, expandPartsList, expandPartList, expandAlternatives, expandAltList,
    expandPart, expandPartsList, expandPartList]

/-- A single-element sequence is the single word. -/
theorem staticWord?_sequence_single (env : Env) :
    staticWord? env ⟨⟨0, 0⟩, [.sequence "1".toUTF8 "1".toUTF8 none]⟩ =
      some "1".toUTF8.toList := by
  simp [staticWord?, expandPartsList, expandPartList, expandSequence, intSequence?, stepValue?,
    decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit, seqWidth, padDecimal,
    fromUTF8?_toByteArray, Int.repr]
  rfl

/-- A multi-element sequence has no single-word result. -/
theorem staticWord?_sequence_multi (env : Env) :
    staticWord? env ⟨⟨0, 0⟩, [.sequence "1".toUTF8 "3".toUTF8 none]⟩ = none := by
  simp [staticWord?, expandPartsList, expandPartList, expandSequence, intSequence?, stepValue?,
    decimalValue?, isSignedDecimal, digitChars, seqCount, braceLimit, seqWidth, padDecimal,
    fromUTF8?_toByteArray]
  decide

end BashLean.Semantics
