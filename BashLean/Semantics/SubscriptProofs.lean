import BashLean.Semantics.StaticWord
import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Static word subscript expansion proofs

Proofs for the scalar indexed-subscript fragment in
`BashLean.Semantics.StaticWord`: `selectedVar?` selection through
`expandParam`, `lookupVar`, `expandBraced` and `expandTransform`.
-/

namespace BashLean.Semantics

theorem selectedVar?_zero (n : String) :
    selectedVar? (.variable n.toUTF8 (some (.index [.literal "0".toUTF8]))) =
      some (n, true) := by
  have h0 : subscriptValue? "0" = some 0 := by decide
  simp [selectedVar?, fromUTF8?_toByteArray, h0]

/-- A negative index is an error for a scalar in GNU Bash 5.2, so it
selects nothing. -/
theorem selectedVar?_negative_none (n : String) (idx : String)
    (h : subscriptValue? idx = some (-1)) :
    selectedVar? (.variable n.toUTF8 (some (.index [.literal idx.toUTF8]))) = none := by
  simp [selectedVar?, fromUTF8?_toByteArray, h]

/-- A non-negative nonzero integer index of a scalar is unset,
including `1`, `010` (octal, read as `8`) and `0x1` (hex, read as
`1`). -/
theorem selectedVar?_other_index (n : String) (idx : String) (k : Int)
    (h : subscriptValue? idx = some k) (hk : 0 < k) :
    selectedVar? (.variable n.toUTF8 (some (.index [.literal idx.toUTF8]))) =
      some (n, false) := by
  have hk0 : k ≠ 0 := by omega
  have hkn : ¬ k < 0 := by omega
  simp [selectedVar?, fromUTF8?_toByteArray, h, hk0, hkn]

/-- A name index is an arithmetic variable reference, not a literal
integer constant, so it selects nothing. -/
theorem selectedVar?_name_index_none (n : String) :
    selectedVar? (.variable n.toUTF8 (some (.index [.literal "i".toUTF8]))) = none := by
  have hi : subscriptValue? "i" = none := by decide
  simp [selectedVar?, fromUTF8?_toByteArray, hi]

/-- Index `0` expands to the variable's value. -/
theorem expandParam_zero {env : Env} {n v : String} (h : Env.lookup env n = some v) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal "0".toUTF8]))) =
      some v.toUTF8.toList := by
  have h0 : subscriptValue? "0" = some 0 := by decide
  simp [expandParam, selectedVar?, fromUTF8?_toByteArray, h0, h]

/-- A negative index is an error, so it does not expand. -/
theorem expandParam_negative_none {env : Env} {n : String} (idx : String)
    (h : subscriptValue? idx = some (-1)) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal idx.toUTF8]))) = none := by
  simp [expandParam, selectedVar?, fromUTF8?_toByteArray, h]

/-- An out-of-range index expands to empty, set variable or not. -/
theorem expandParam_other_index {env : Env} {n : String} (idx : String) (k : Int)
    (h : subscriptValue? idx = some k) (hk : 0 < k) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal idx.toUTF8]))) = some [] := by
  have hk0 : k ≠ 0 := by omega
  have hkn : ¬ k < 0 := by omega
  simp [expandParam, selectedVar?, fromUTF8?_toByteArray, h, hk0, hkn]

/-- Index `0` looks up the variable itself, through `lookupVar`. -/
theorem lookupVar_zero {env : Env} {n : String} :
    lookupVar (.variable n.toUTF8 (some (.index [.literal "0".toUTF8]))) env =
      some (Env.lookup env n) := by
  have h0 : subscriptValue? "0" = some 0 := by decide
  simp [lookupVar, selectedVar?, fromUTF8?_toByteArray, h0]

/-- An out-of-range index looks up as unset, through `lookupVar`. -/
theorem lookupVar_other_index {env : Env} {n : String} (idx : String) (k : Int)
    (h : subscriptValue? idx = some k) (hk : 0 < k) :
    lookupVar (.variable n.toUTF8 (some (.index [.literal idx.toUTF8]))) env = some none := by
  have hk0 : k ≠ 0 := by omega
  have hkn : ¬ k < 0 := by omega
  simp [lookupVar, selectedVar?, fromUTF8?_toByteArray, h, hk0, hkn]

/-- `${#NAME[0]}` counts the characters of the value. -/
theorem expandBraced_length_zero {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandBraced env false (.variable n.toUTF8 (some (.index [.literal "0".toUTF8]))) .length =
      some ((toString v.length).toUTF8.toList) := by
  have h0 : subscriptValue? "0" = some 0 := by decide
  simp [expandBraced, selectedVar?, fromUTF8?_toByteArray, h0, h]

/-- `${#NAME[1]}` is zero: the index is unset. -/
theorem expandBraced_length_other {env : Env} {n : String} (idx : String) (k : Int)
    (h : subscriptValue? idx = some k) (hk : 0 < k) :
    expandBraced env false (.variable n.toUTF8 (some (.index [.literal idx.toUTF8]))) .length =
      some "0".toUTF8.toList := by
  have hk0 : k ≠ 0 := by omega
  have hkn : ¬ k < 0 := by omega
  simp [expandBraced, selectedVar?, fromUTF8?_toByteArray, h, hk0, hkn]

/-- `${NAME[0]@U}` uppercases the value. -/
theorem expandTransform_zero_upper {env : Env} {n v : String}
    (h : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 (some (.index [.literal "0".toUTF8]))) .upper =
      some (applyCase true true none v.toUTF8.toList) := by
  have h0 : subscriptValue? "0" = some 0 := by decide
  simp [expandTransform, selectedVar?, fromUTF8?_toByteArray, h0, h, hascii]

/-- `${NAME[1]@U}` is empty: the index is unset. -/
theorem expandTransform_other_upper {env : Env} {n : String} (idx : String) (k : Int)
    (h : subscriptValue? idx = some k) (hk : 0 < k) :
    expandTransform env (.variable n.toUTF8 (some (.index [.literal idx.toUTF8]))) .upper =
      some [] := by
  have hk0 : k ≠ 0 := by omega
  have hkn : ¬ k < 0 := by omega
  simp [expandTransform, selectedVar?, fromUTF8?_toByteArray, h, hk0, hkn]

end BashLean.Semantics
