import BashLean.Semantics.StaticWord

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Prompt-string transform proofs

Proofs for the state-free fragment of `${NAME@P}` in
`BashLean.Semantics.TransformQuoting.decodePrompt`, reached through
`expandTransform` in `BashLean.Semantics.StaticWord`.
-/

namespace BashLean.Semantics

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

/-- `@P` decodes the state-free fragment of the prompt-string escapes
in the value's bytes. -/
theorem expandTransform_promptString {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .promptString =
      decodePrompt v.toUTF8.toList := by
  simp [expandTransform, lookupVar, lookupScalar, fromUTF8?_toByteArray, hv, hascii]

/-- `@P` named control escapes decode byte-wise. -/
theorem decodePrompt_named :
    decodePrompt [97, 92, 97, 98, 92, 101, 99, 92, 110, 100, 92, 114, 101] =
      some [97, 7, 98, 27, 99, 10, 100, 13, 101] := by
  simp [decodePrompt, promptEscapeByte, isStateEscapeP]

/-- `@P` drops the readline markers and a backslash-newline, and
turns `\\` into one backslash. -/
theorem decodePrompt_markers :
    decodePrompt [92, 91, 120, 92, 93, 92, 10, 121, 92, 92] =
      some [120, 121, 92] := by
  simp [decodePrompt, promptEscapeByte, isStateEscapeP]

/-- `@P` octal escapes decode exactly three digits; a value of `0` or
above `256` drops the escape, keeping a following digit. -/
theorem decodePrompt_octal :
    decodePrompt [92, 49, 48, 49, 50, 92, 51, 55, 55, 92, 52, 48, 48, 92, 48, 48, 48] =
      some [65, 50, 255] := by
  have h1 : digitValueOf.go 8 3 [49, 48, 49, 50, 92, 51, 55, 55, 92, 52, 48, 48, 92, 48, 48, 48] 0 = 65 := by decide
  have h2 : digitValueOf.go 8 3 [51, 55, 55, 92, 52, 48, 48, 92, 48, 48, 48] 0 = 255 := by decide
  have h3 : digitValueOf.go 8 3 [52, 48, 48, 92, 48, 48, 48] 0 = 256 := by decide
  have h4 : digitValueOf.go 8 3 [48, 48, 48] 0 = 0 := by decide
  simp [decodePrompt, promptEscapeByte, isStateEscapeP, digitCount, digitValueOf, h1, h2, h3, h4] <;> decide

/-- `@P` decodes a one- or two-digit octal escape only at the end of
the value. -/
theorem decodePrompt_octalShort :
    decodePrompt [92, 49, 50] = some [10] ∧
    decodePrompt [92, 49, 50, 120] = some [92, 49, 50, 120] := by
  have h1 : digitValueOf.go 8 3 [49, 50] 0 = 10 := by decide
  constructor <;> simp [decodePrompt, promptEscapeByte, isStateEscapeP, digitCount, digitValueOf, h1] <;> decide

/-- `@P` keeps an unknown escape literal, unescapes a backtick and
keeps a trailing backslash; `\$` rejects, since Bash yields `#`
only for a root effective user. -/
theorem decodePrompt_literal :
    decodePrompt [92, 113, 92, 96, 92] = some [92, 113, 96, 92] ∧
      decodePrompt [92, 36, 120] = none := by
  constructor <;> simp [decodePrompt, promptEscapeByte, isStateEscapeP]

/-- `@P` rejects every state escape, `D` and `v`, and every raw `$`
or backtick. -/
theorem decodePrompt_rejects :
    decodePrompt [92, 117] = none ∧ decodePrompt [92, 33] = none ∧
    decodePrompt [92, 72] = none ∧ decodePrompt [36, 120] = none ∧
    decodePrompt [96] = none ∧ decodePrompt [97, 92, 116, 98] = none ∧
    decodePrompt [92, 68] = none ∧ decodePrompt [92, 118] = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [decodePrompt, promptEscapeByte, isStateEscapeP]

/-- `@P` rejects an octal escape that produces a space, punctuation,
dollar sign, quote, backslash, readline marker or backtick, and
keeps the other supported bytes. -/
theorem decodePrompt_octalReject :
    decodePrompt [92, 48, 52, 52] = none ∧
    decodePrompt [92, 48, 52, 52, 88] = none ∧
    decodePrompt [92, 48, 52, 48] = none ∧
    decodePrompt [92, 48, 52, 55] = none ∧
    decodePrompt [92, 49, 51, 52] = none ∧
    decodePrompt [92, 49, 51, 51] = none ∧
    decodePrompt [92, 49, 51, 53] = none ∧
    decodePrompt [92, 49, 52, 48] = none ∧
    decodePrompt [92, 49, 48, 49] = some [65] ∧
    decodePrompt [92, 48, 51, 54] = some [30] ∧
    decodePrompt [92, 51, 55, 55] = some [255] := by
  have h1 : digitValueOf.go 8 3 [48, 52, 52] 0 = 36 := by decide
  have h2 : digitValueOf.go 8 3 [48, 52, 52, 88] 0 = 36 := by decide
  have h3 : digitValueOf.go 8 3 [48, 52, 48] 0 = 32 := by decide
  have h4 : digitValueOf.go 8 3 [48, 52, 55] 0 = 39 := by decide
  have h5 : digitValueOf.go 8 3 [49, 51, 52] 0 = 92 := by decide
  have h6 : digitValueOf.go 8 3 [49, 51, 51] 0 = 91 := by decide
  have h7 : digitValueOf.go 8 3 [49, 51, 53] 0 = 93 := by decide
  have h8 : digitValueOf.go 8 3 [49, 52, 48] 0 = 96 := by decide
  have h9 : digitValueOf.go 8 3 [49, 48, 49] 0 = 65 := by decide
  have h10 : digitValueOf.go 8 3 [48, 51, 54] 0 = 30 := by decide
  have h11 : digitValueOf.go 8 3 [51, 55, 55] 0 = 255 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [decodePrompt, promptEscapeByte, isStateEscapeP, digitCount, digitValueOf,
      isPromptOctalReject, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> decide

end BashLean.Semantics
