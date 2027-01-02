import BashLean.Semantics.TransformQuoting

/-!
# Transform quoting proofs

Boundary proofs for the `\u`/`\U` decoding in `TransformQuoting`:
the five- and six-byte UTF-8 forms GNU Bash 5.2 uses, and the
dropping of code points of `2^31` or above.
-/

namespace BashLean.Semantics

/-- Five- and six-byte `\U` encodings follow Bash 5.2's pre-2010
UTF-8 forms, including the last value each form can hold, and an
oversized escape consumes its digits and preserves the suffix. -/
theorem decodeEscapes_unicode_long :
    decodeEscapes [97, 92, 85, 48, 48, 50, 48, 48, 48, 48, 48, 122] =
      [97, 248, 136, 128, 128, 128, 122] ∧
    decodeEscapes [97, 92, 85, 48, 48, 55, 70, 70, 70, 70, 70, 122] =
      [97, 248, 159, 191, 191, 191, 122] ∧
    decodeEscapes [97, 92, 85, 48, 48, 56, 48, 48, 48, 48, 48, 122] =
      [97, 248, 160, 128, 128, 128, 122] ∧
    decodeEscapes [97, 92, 85, 48, 48, 70, 70, 70, 70, 70, 70, 122] =
      [97, 248, 191, 191, 191, 191, 122] ∧
    decodeEscapes [97, 92, 85, 48, 49, 48, 48, 48, 48, 48, 48, 122] =
      [97, 249, 128, 128, 128, 128, 122] ∧
    decodeEscapes [97, 92, 85, 48, 51, 70, 70, 70, 70, 70, 70, 122] =
      [97, 251, 191, 191, 191, 191, 122] ∧
    decodeEscapes [97, 92, 85, 48, 52, 48, 48, 48, 48, 48, 48, 122] =
      [97, 252, 132, 128, 128, 128, 128, 122] ∧
    decodeEscapes [97, 92, 85, 51, 70, 70, 70, 70, 70, 70, 70, 122] =
      [97, 252, 191, 191, 191, 191, 191, 122] ∧
    decodeEscapes [97, 92, 85, 52, 48, 48, 48, 48, 48, 48, 48, 122] =
      [97, 253, 128, 128, 128, 128, 128, 122] ∧
    decodeEscapes [97, 92, 85, 55, 70, 70, 70, 70, 70, 70, 70, 122] =
      [97, 253, 191, 191, 191, 191, 191, 122] ∧
    decodeEscapes [97, 92, 85, 56, 48, 48, 48, 48, 48, 48, 48, 122] =
      [97, 122] ∧
    decodeEscapes [97, 92, 85, 70, 70, 70, 70, 70, 70, 70, 70, 122] =
      [97, 122] := by
  have h1 : digitValueOf.go 16 8 [48, 48, 50, 48, 48, 48, 48, 48, 122] 0 = 2097152 := by decide
  have h2 : digitValueOf.go 16 8 [48, 48, 55, 70, 70, 70, 70, 70, 122] 0 = 8388607 := by decide
  have h3 : digitValueOf.go 16 8 [48, 48, 56, 48, 48, 48, 48, 48, 122] 0 = 8388608 := by decide
  have h4 : digitValueOf.go 16 8 [48, 48, 70, 70, 70, 70, 70, 70, 122] 0 = 16777215 := by decide
  have h5 : digitValueOf.go 16 8 [48, 49, 48, 48, 48, 48, 48, 48, 122] 0 = 16777216 := by decide
  have h6 : digitValueOf.go 16 8 [48, 51, 70, 70, 70, 70, 70, 70, 122] 0 = 67108863 := by decide
  have h7 : digitValueOf.go 16 8 [48, 52, 48, 48, 48, 48, 48, 48, 122] 0 = 67108864 := by decide
  have h8 : digitValueOf.go 16 8 [51, 70, 70, 70, 70, 70, 70, 70, 122] 0 = 1073741823 := by decide
  have h9 : digitValueOf.go 16 8 [52, 48, 48, 48, 48, 48, 48, 48, 122] 0 = 1073741824 := by decide
  have h10 : digitValueOf.go 16 8 [55, 70, 70, 70, 70, 70, 70, 70, 122] 0 = 2147483647 := by decide
  have h11 : digitValueOf.go 16 8 [56, 48, 48, 48, 48, 48, 48, 48, 122] 0 = 2147483648 := by decide
  have h12 : digitValueOf.go 16 8 [70, 70, 70, 70, 70, 70, 70, 70, 122] 0 = 4294967295 := by decide
  simp [decodeEscapes, escapeByteE, digitCount, digitValueOf, hexValue, utf8OfCode,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- `utf8OfCode` keeps Bash 5.2's pre-2010 forms at each length
threshold and drops a value of `2^31` or above. -/
theorem utf8OfCode_boundaries :
    utf8OfCode 127 = [127] ∧ utf8OfCode 128 = [194, 128] ∧
    utf8OfCode 2047 = [223, 191] ∧ utf8OfCode 2048 = [224, 160, 128] ∧
    utf8OfCode 65535 = [239, 191, 191] ∧
    utf8OfCode 65536 = [240, 144, 128, 128] ∧
    utf8OfCode 2097151 = [247, 191, 191, 191] ∧
    utf8OfCode 2097152 = [248, 136, 128, 128, 128] ∧
    utf8OfCode 8388607 = [248, 159, 191, 191, 191] ∧
    utf8OfCode 8388608 = [248, 160, 128, 128, 128] ∧
    utf8OfCode 16777215 = [248, 191, 191, 191, 191] ∧
    utf8OfCode 16777216 = [249, 128, 128, 128, 128] ∧
    utf8OfCode 67108863 = [251, 191, 191, 191, 191] ∧
    utf8OfCode 67108864 = [252, 132, 128, 128, 128, 128] ∧
    utf8OfCode 1073741823 = [252, 191, 191, 191, 191, 191] ∧
    utf8OfCode 1073741824 = [253, 128, 128, 128, 128, 128] ∧
    utf8OfCode 2147483647 = [253, 191, 191, 191, 191, 191] ∧
    utf8OfCode 2147483648 = [] ∧ utf8OfCode 4294967295 = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide

end BashLean.Semantics
