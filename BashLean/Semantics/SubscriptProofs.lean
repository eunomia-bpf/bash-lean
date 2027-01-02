import BashLean.Semantics.StaticWord
import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Scalar subscript expansion proofs

Proofs for the statically determined scalar subscripts in
`BashLean.Semantics.Subscript`, wired into word expansion through
`lookupVar` in `BashLean.Semantics.StaticWord`.
-/

namespace BashLean.Semantics

/-- A literal subscript with a statically determined integer index
names the variable at that index. -/
theorem scalarNameAndIndex?_lit {n : String} {s : ByteArray} {i : Int}
    (hi : intIndex? s.data.toList = some i) :
    scalarNameAndIndex? (.variable n.toUTF8 (some (.index [.literal s]))) = some (n, i) := by
  simp only [scalarNameAndIndex?, subscriptIndex?, subscriptBytes?, Option.map_some,
    Option.bind_some, List.append_nil, String.toUTF8, fromUTF8?_toByteArray]
  rw [hi]

/-- A literal subscript that is not an integer has no scalar index. -/
theorem scalarNameAndIndex?_lit_none {n : String} {s : ByteArray}
    (hi : intIndex? s.data.toList = none) :
    scalarNameAndIndex? (.variable n.toUTF8 (some (.index [.literal s]))) = none := by
  simp only [scalarNameAndIndex?, subscriptIndex?, subscriptBytes?, Option.map_some,
    Option.bind_some, List.append_nil]
  rw [hi]
  cases String.fromUTF8? n.toUTF8 <;> rfl

/-- `${NAME[0]}` reads the scalar value itself. -/
theorem expandParam_index_zero {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal "0".toUTF8]))) =
      some v.toUTF8.toList := by
  have hi : intIndex? "0".toUTF8.data.toList = some 0 := by decide
  simp only [expandParam, lookupVar]
  rw [scalarNameAndIndex?_lit hi]
  simp [selectScalar, h]

/-- `-1` is a bad subscript on a scalar, set value or not. -/
theorem expandParam_index_last_none {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal "-1".toUTF8]))) = none := by
  have hi : intIndex? "-1".toUTF8.data.toList = some (-1) := by decide
  simp only [expandParam, lookupVar]
  rw [scalarNameAndIndex?_lit hi]
  simp [selectScalar, h]

/-- A positive index above `0` selects the unset element, which expands
to empty. -/
theorem expandParam_index_positive_unset {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal "1".toUTF8]))) =
      some [] := by
  have hi : intIndex? "1".toUTF8.data.toList = some 1 := by decide
  simp only [expandParam, lookupVar]
  rw [scalarNameAndIndex?_lit hi]
  simp [selectScalar, h]

/-- `-1` on an unset variable is a bad subscript. -/
theorem expandParam_index_last_unset {env : Env} {n : String}
    (h : Env.lookup env n = none) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal "-1".toUTF8]))) = none := by
  have hi : intIndex? "-1".toUTF8.data.toList = some (-1) := by decide
  simp only [expandParam, lookupVar]
  rw [scalarNameAndIndex?_lit hi]
  simp [selectScalar, h]

/-- A negative index below `-1` is a bad subscript. -/
theorem expandParam_index_negative_none {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal "-2".toUTF8]))) = none := by
  have hi : intIndex? "-2".toUTF8.data.toList = some (-2) := by decide
  simp only [expandParam, lookupVar]
  rw [scalarNameAndIndex?_lit hi]
  simp [selectScalar, h]

/-- An octal subscript reads as octal, so `010` is index `8`, unset on
a scalar. -/
theorem expandParam_index_octal {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal "010".toUTF8]))) =
      some [] := by
  have hi : intIndex? "010".toUTF8.data.toList = some 8 := by decide
  simp only [expandParam, lookupVar]
  rw [scalarNameAndIndex?_lit hi]
  simp [selectScalar, h]

/-- A named subscript is dynamic, not an integer literal. -/
theorem expandParam_index_name_none {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandParam env (.variable n.toUTF8 (some (.index [.literal "x".toUTF8]))) = none := by
  have hi : intIndex? "x".toUTF8.data.toList = none := by decide
  simp only [expandParam, lookupVar]
  rw [scalarNameAndIndex?_lit_none hi]

/-- A negative index is a bad subscript in every form. -/
theorem lookupVar_negative_none {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    lookupVar (.variable n.toUTF8 (some (.index [.literal "-1".toUTF8]))) env =
      none := by
  have hi : intIndex? "-1".toUTF8.data.toList = some (-1) := by decide
  simp only [lookupVar]
  rw [scalarNameAndIndex?_lit hi]
  simp [selectScalar]

end BashLean.Semantics
