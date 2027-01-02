import BashLean.Semantics.Subscript

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Scalar subscript proofs

Proofs for the subscript lookup in `BashLean.Semantics.Subscript`:
index `0` and `-1` select the variable, other indices are unset, and
the length form rejects negative indices.
-/

namespace BashLean.Semantics

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem sub_fromUTF8?_toUTF8 (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

theorem sub_fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n :=
  sub_fromUTF8?_toUTF8 n

/-- A subscript-free named variable looks up exactly like the plain
variable lookup, whatever the negative-index gate. -/
theorem lookupScalarAt_none {env : Env} {n : String} {negOk : Bool} :
    lookupScalarAt env (.variable n.toUTF8 none) negOk = some (Env.lookup env n) := by
  simp only [lookupScalarAt, sub_fromUTF8?_toUTF8]

theorem lookupScalarAt_none_bt {env : Env} {n : String} {negOk : Bool} :
    lookupScalarAt env (.variable n.toByteArray none) negOk = some (Env.lookup env n) := by
  simp only [lookupScalarAt, sub_fromUTF8?_toByteArray]

/-- A subscript whose bytes are a single literal reads as those bytes. -/
theorem indexValue?_literal {bs : List UInt8} {v : Int}
    (h : subscriptInt? bs = some v) :
    indexValue? [.literal bs.toByteArray] = some v := by
  simp [indexValue?, indexBytes, List.toList_data_toByteArray, h]

/-- Index `0` selects the variable itself. -/
theorem lookupScalarAt_zero_bt {env : Env} {n : String} :
    lookupScalarAt env (.variable n.toByteArray (some (.index [.literal "0".toByteArray]))) true =
      some (Env.lookup env n) := by
  have hi : indexValue? [.literal "0".toByteArray] = some 0 := by
    have h : ("0".toByteArray : ByteArray) = [48].toByteArray := rfl
    rw [h]; exact indexValue?_literal (by decide)
  simp only [lookupScalarAt, sub_fromUTF8?_toByteArray, hi]
  simp [scalarAt]

theorem lookupScalarAt_zero {env : Env} {n : String} :
    lookupScalarAt env (.variable n.toUTF8 (some (.index [.literal "0".toUTF8]))) true =
      some (Env.lookup env n) := by
  have hi : indexValue? [.literal "0".toUTF8] = some 0 := by
    have h : ("0".toUTF8 : ByteArray) = [48].toByteArray := rfl
    rw [h]; exact indexValue?_literal (by decide)
  show (match String.fromUTF8? n.toUTF8 with
      | some n => match indexValue? [.literal "0".toUTF8] with
        | some idx => if idx < 0 && !true then none else scalarAt env n idx
        | none => none
      | none => none) = some (Env.lookup env n)
  rw [sub_fromUTF8?_toUTF8, hi]
  simp [scalarAt]

/-- Index `-1` selects the variable itself in the value form. -/
theorem lookupScalarAt_negOne_bt {env : Env} {n : String} :
    lookupScalarAt env (.variable n.toByteArray (some (.index [.literal "-1".toByteArray]))) true =
      some (Env.lookup env n) := by
  have hi : indexValue? [.literal "-1".toByteArray] = some (-1 : Int) := by
    have h : ("-1".toByteArray : ByteArray) = [45, 49].toByteArray := rfl
    rw [h]; exact indexValue?_literal (by decide)
  simp only [lookupScalarAt, sub_fromUTF8?_toByteArray, hi]
  simp [scalarAt]

theorem lookupScalarAt_negOne {env : Env} {n : String} :
    lookupScalarAt env (.variable n.toUTF8 (some (.index [.literal "-1".toUTF8]))) true =
      some (Env.lookup env n) := by
  have hi : indexValue? [.literal "-1".toUTF8] = some (-1 : Int) := by
    have h : ("-1".toUTF8 : ByteArray) = [45, 49].toByteArray := rfl
    rw [h]; exact indexValue?_literal (by decide)
  simp only [lookupScalarAt, sub_fromUTF8?_toUTF8, hi]
  simp [scalarAt]

/-- Index `1` is unset for a scalar. -/
theorem lookupScalarAt_one_bt {env : Env} {n : String} :
    lookupScalarAt env (.variable n.toByteArray (some (.index [.literal "1".toByteArray]))) true =
      some none := by
  have hi : indexValue? [.literal "1".toByteArray] = some 1 := by
    have h : ("1".toByteArray : ByteArray) = [49].toByteArray := rfl
    rw [h]; exact indexValue?_literal (by decide)
  simp only [lookupScalarAt, sub_fromUTF8?_toByteArray, hi]
  simp [scalarAt]

theorem lookupScalarAt_one {env : Env} {n : String} :
    lookupScalarAt env (.variable n.toUTF8 (some (.index [.literal "1".toUTF8]))) true =
      some none := by
  have hi : indexValue? [.literal "1".toUTF8] = some 1 := by
    have h : ("1".toUTF8 : ByteArray) = [49].toByteArray := rfl
    rw [h]; exact indexValue?_literal (by decide)
  simp only [lookupScalarAt, sub_fromUTF8?_toUTF8, hi]
  simp [scalarAt]

/-- Index `-1` is rejected by the length form. -/
theorem lookupScalarAt_negOne_length_bt {env : Env} {n : String} :
    lookupScalarAt env (.variable n.toByteArray (some (.index [.literal "-1".toByteArray]))) false =
      none := by
  have hi : indexValue? [.literal "-1".toByteArray] = some (-1 : Int) := by
    have h : ("-1".toByteArray : ByteArray) = [45, 49].toByteArray := rfl
    rw [h]; exact indexValue?_literal (by decide)
  simp only [lookupScalarAt, sub_fromUTF8?_toByteArray, hi]
  rfl

theorem lookupScalarAt_negOne_length {env : Env} {n : String} :
    lookupScalarAt env (.variable n.toUTF8 (some (.index [.literal "-1".toUTF8]))) false =
      none := by
  have hi : indexValue? [.literal "-1".toUTF8] = some (-1 : Int) := by
    have h : ("-1".toUTF8 : ByteArray) = [45, 49].toByteArray := rfl
    rw [h]; exact indexValue?_literal (by decide)
  simp only [lookupScalarAt, sub_fromUTF8?_toUTF8, hi]
  simp [scalarAt]

/-- A hex index reads in base 16. -/
theorem indexValue?_hex : indexValue? [.literal "0x1".toUTF8] = some 1 := by
  have h : ("0x1".toUTF8 : ByteArray) = [48, 120, 49].toByteArray := rfl
  rw [h]; exact indexValue?_literal (by decide)

/-- An octal index reads in base 8. -/
theorem indexValue?_octal : indexValue? [.literal "010".toUTF8] = some 8 := by
  have h : ("010".toUTF8 : ByteArray) = [48, 49, 48].toByteArray := rfl
  rw [h]; exact indexValue?_literal (by decide)

/-- A quoted index is not a statically determined integer. -/
theorem indexValue?_quoted_none :
    indexValue? [.singleQuoted "0".toUTF8] = none := by
  rfl


end BashLean.Semantics
