import BashLean.Semantics.Substring
import BashLean.Semantics.ByteList
import BashLean.Semantics.ArithParseProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Substring bound sign-fold proofs

Kernel proofs that `intBound?` folds repeated unary signs by parity,
with bound whitespace allowed between signs and before the constant,
and rejects a run of signs with no constant after it. The constant
itself is read by the existing arithmetic-constant proofs for `1`,
`0x1` and `010`; the sign fold is proved once in
`intBound?_of_signs` and instantiated per bound below. Values match
GNU Bash 5.3.
-/

namespace BashLean.Semantics

/-- `--1` reads as `1`: two minus signs cancel. -/
theorem intBound?_double_minus_one : intBound? "--1".toUTF8.toList = some 1 := by
  have h : String.fromUTF8? "--1".toUTF8.toList.toByteArray = some "--1" :=
    fromUTF8?_toByteArray_toList "--1"
  have h2 := intBound?_of_signs (raw := "--1") (trimmed := "--1") (neg := false) (digits := "1") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_one]
  simp

/-- `---1` reads as `-1`: three minus signs leave one. -/
theorem intBound?_triple_minus_one : intBound? "---1".toUTF8.toList = some (-1) := by
  have h : String.fromUTF8? "---1".toUTF8.toList.toByteArray = some "---1" :=
    fromUTF8?_toByteArray_toList "---1"
  have h2 := intBound?_of_signs (raw := "---1") (trimmed := "---1") (neg := true) (digits := "1") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_one]
  simp
  rw [show wrap64 (-1) = -1 from wrap64_of_range (by decide) (by decide)]

/-- `- -1` reads as `1`: whitespace between signs is allowed. -/
theorem intBound?_spaced_minus_minus_one : intBound? "- -1".toUTF8.toList = some 1 := by
  have h : String.fromUTF8? "- -1".toUTF8.toList.toByteArray = some "- -1" :=
    fromUTF8?_toByteArray_toList "- -1"
  have h2 := intBound?_of_signs (raw := "- -1") (trimmed := "- -1") (neg := false) (digits := "1") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_one]
  simp

/-- `+-1` reads as `-1`: a plus sign does not cancel a minus. -/
theorem intBound?_plus_minus_one : intBound? "+-1".toUTF8.toList = some (-1) := by
  have h : String.fromUTF8? "+-1".toUTF8.toList.toByteArray = some "+-1" :=
    fromUTF8?_toByteArray_toList "+-1"
  have h2 := intBound?_of_signs (raw := "+-1") (trimmed := "+-1") (neg := true) (digits := "1") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_one]
  simp
  rw [show wrap64 (-1) = -1 from wrap64_of_range (by decide) (by decide)]

/-- `-+1` reads as `-1`: the plus does not cancel the minus. -/
theorem intBound?_minus_plus_one : intBound? "-+1".toUTF8.toList = some (-1) := by
  have h : String.fromUTF8? "-+1".toUTF8.toList.toByteArray = some "-+1" :=
    fromUTF8?_toByteArray_toList "-+1"
  have h2 := intBound?_of_signs (raw := "-+1") (trimmed := "-+1") (neg := true) (digits := "1") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_one]
  simp
  rw [show wrap64 (-1) = -1 from wrap64_of_range (by decide) (by decide)]

/-- `++1` reads as `1`. -/
theorem intBound?_double_plus_one : intBound? "++1".toUTF8.toList = some 1 := by
  have h : String.fromUTF8? "++1".toUTF8.toList.toByteArray = some "++1" :=
    fromUTF8?_toByteArray_toList "++1"
  have h2 := intBound?_of_signs (raw := "++1") (trimmed := "++1") (neg := false) (digits := "1") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_one]
  simp

/-- ` -+1 ` reads as `-1`: surrounding bound whitespace trims first,
then the signs fold. -/
theorem intBound?_padded_minus_plus_one : intBound? " -+1 ".toUTF8.toList = some (-1) := by
  have h : String.fromUTF8? " -+1 ".toUTF8.toList.toByteArray = some " -+1 " :=
    fromUTF8?_toByteArray_toList " -+1 "
  have h2 := intBound?_of_signs (raw := " -+1 ") (trimmed := "-+1") (neg := true) (digits := "1") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_one]
  simp
  rw [show wrap64 (-1) = -1 from wrap64_of_range (by decide) (by decide)]

/-- `-0x1` reads as `-1`: the sign applies to a hex constant. -/
theorem intBound?_minus_hex_one : intBound? "-0x1".toUTF8.toList = some (-1) := by
  have h : String.fromUTF8? "-0x1".toUTF8.toList.toByteArray = some "-0x1" :=
    fromUTF8?_toByteArray_toList "-0x1"
  have h2 := intBound?_of_signs (raw := "-0x1") (trimmed := "-0x1") (neg := true) (digits := "0x1") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_0x1]
  simp
  rw [show wrap64 (-1) = -1 from wrap64_of_range (by decide) (by decide)]

/-- `--0x1` reads as `1`. -/
theorem intBound?_double_minus_hex_one : intBound? "--0x1".toUTF8.toList = some 1 := by
  have h : String.fromUTF8? "--0x1".toUTF8.toList.toByteArray = some "--0x1" :=
    fromUTF8?_toByteArray_toList "--0x1"
  have h2 := intBound?_of_signs (raw := "--0x1") (trimmed := "--0x1") (neg := false) (digits := "0x1") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_0x1]
  simp

/-- ` -010 ` reads as `-8`: the sign applies to an octal constant. -/
theorem intBound?_padded_minus_octal : intBound? " -010 ".toUTF8.toList = some (-8) := by
  have h : String.fromUTF8? " -010 ".toUTF8.toList.toByteArray = some " -010 " :=
    fromUTF8?_toByteArray_toList " -010 "
  have h2 := intBound?_of_signs (raw := " -010 ") (trimmed := "-010") (neg := true) (digits := "010") h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h2, parseNumber_010]
  simp
  rw [show wrap64 (-8) = -8 from wrap64_of_range (by decide) (by decide)]

/-- A lone `-` is an arithmetic syntax error in Bash. -/
theorem intBound?_minus_none : intBound? "-".toUTF8.toList = none := by
  have h : String.fromUTF8? "-".toUTF8.toList.toByteArray = some "-" :=
    fromUTF8?_toByteArray_toList "-"
  simp only [intBound?, h]
  rw [show trimBoundWs "-" = "-" from by decide,
    show foldSigns "-".toList = (true, ([] : List Char)) from by decide,
    show trimBoundWs (String.ofList ([] : List Char)) = "" from by decide]
  simp

/-- A lone `+` is an arithmetic syntax error in Bash. -/
theorem intBound?_plus_none : intBound? "+".toUTF8.toList = none := by
  have h : String.fromUTF8? "+".toUTF8.toList.toByteArray = some "+" :=
    fromUTF8?_toByteArray_toList "+"
  simp only [intBound?, h]
  rw [show trimBoundWs "+" = "+" from by decide,
    show foldSigns "+".toList = (false, ([] : List Char)) from by decide,
    show trimBoundWs (String.ofList ([] : List Char)) = "" from by decide]
  simp

/-- A run of signs with no constant after it rejects. -/
theorem intBound?_double_minus_none : intBound? "--".toUTF8.toList = none := by
  have h : String.fromUTF8? "--".toUTF8.toList.toByteArray = some "--" :=
    fromUTF8?_toByteArray_toList "--"
  simp only [intBound?, h]
  rw [show trimBoundWs "--" = "--" from by decide,
    show foldSigns "--".toList = (false, ([] : List Char)) from by decide,
    show trimBoundWs (String.ofList ([] : List Char)) = "" from by decide]
  simp

/-- A padded lone sign rejects after trimming. -/
theorem intBound?_padded_minus_none : intBound? " - ".toUTF8.toList = none := by
  have h : String.fromUTF8? " - ".toUTF8.toList.toByteArray = some " - " :=
    fromUTF8?_toByteArray_toList " - "
  simp only [intBound?, h]
  rw [show trimBoundWs " - " = "-" from by decide,
    show foldSigns "-".toList = (true, ([] : List Char)) from by decide,
    show trimBoundWs (String.ofList ([] : List Char)) = "" from by decide]
  simp

end BashLean.Semantics
