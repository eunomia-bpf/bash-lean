import BashLean.Semantics.AllElements
import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# All-elements expansion proofs

Proofs for the scalar `${NAME[@]}` / `${NAME[*]}`, `${#NAME[@]}` /
`${#NAME[*]}` and `${!NAME[@]}` / `${!NAME[*]}` fragment in
`BashLean.Semantics.AllElements`.
-/

namespace BashLean.Semantics

/-- `${NAME[@]}` and `${NAME[*]}` give the set value. -/
theorem expandAllElements_of_set {env : Env} {n v : String} {mode : AllElements}
    (h : Env.lookup env n = some v) :
    expandAllElements env (.variable n.toUTF8 none) mode = some v.toUTF8.toList := by
  simp [expandAllElements, fromUTF8?_toByteArray, h]

/-- `${NAME[@]}` and `${NAME[*]}` give the empty expansion when unset. -/
theorem expandAllElements_of_unset {env : Env} {n : String} {mode : AllElements}
    (h : Env.lookup env n = none) :
    expandAllElements env (.variable n.toUTF8 none) mode = some [] := by
  simp [expandAllElements, fromUTF8?_toByteArray, h]

/-- `${#NAME[@]}` and `${#NAME[*]}` count the single element when set. -/
theorem expandAllElementsLength_of_set {env : Env} {n v : String} {mode : AllElements}
    (h : Env.lookup env n = some v) :
    expandAllElementsLength env (.variable n.toUTF8 none) mode = some "1".toUTF8.toList := by
  simp [expandAllElementsLength, fromUTF8?_toByteArray, h]

/-- `${#NAME[@]}` and `${#NAME[*]}` count no elements when unset. -/
theorem expandAllElementsLength_of_unset {env : Env} {n : String} {mode : AllElements}
    (h : Env.lookup env n = none) :
    expandAllElementsLength env (.variable n.toUTF8 none) mode = some "0".toUTF8.toList := by
  simp [expandAllElementsLength, fromUTF8?_toByteArray, h]

/-- `${!NAME[@]}` and `${!NAME[*]}` give the single index when set. -/
theorem expandAllElementsIndices_of_set {env : Env} {n v : String} {mode : AllElements}
    (h : Env.lookup env n = some v) :
    expandAllElementsIndices env n.toUTF8 mode =
      some (List.intercalate (allElementsSeparator env mode) [[48]]) := by
  simp [expandAllElementsIndices, fromUTF8?_toByteArray, h]

/-- `${!NAME[@]}` and `${!NAME[*]}` give the empty expansion when unset. -/
theorem expandAllElementsIndices_of_unset {env : Env} {n : String} {mode : AllElements}
    (h : Env.lookup env n = none) :
    expandAllElementsIndices env n.toUTF8 mode = some [] := by
  simp [expandAllElementsIndices, fromUTF8?_toByteArray, h]

/-- An undecodable name rejects the indices form. -/
theorem expandAllElementsIndices_invalid_utf8 (env : Env) (mode : AllElements) :
    expandAllElementsIndices env (ByteArray.mk #[255]) mode = none := by
  unfold expandAllElementsIndices
  have hbad : (ByteArray.mk #[255]).IsValidUTF8 = false := by decide
  simp [String.fromUTF8?, hbad]

/-- An unset `IFS` joins the `*` form with a space. -/
theorem allElementsSeparator_star_unset (env : Env)
    (h : Env.lookup env "IFS" = none) :
    allElementsSeparator env .star = [32] := by
  simp [allElementsSeparator, h]

/-- An empty `IFS` joins the `*` form with no separator. -/
theorem allElementsSeparator_star_empty (env : Env)
    (h : Env.lookup env "IFS" = some "") :
    allElementsSeparator env .star = [] := by
  simp [allElementsSeparator, h]

/-- A nonempty `IFS` joins the `*` form with its first character. -/
theorem allElementsSeparator_star_first (env : Env) (v : String) (c : Char) (cs : List Char)
    (h : Env.lookup env "IFS" = some v) (hv : v.toList = c :: cs) (hne : v ≠ "") :
    allElementsSeparator env .star = [c.toNat.toUInt8] := by
  simp [allElementsSeparator, h, hv]

/-- A parameter with a subscript rejects the all-elements value form. -/
theorem expandAllElements_subscript_none {env : Env} {name : ByteArray}
    {sub : Subscript (List WordPart)} {mode : AllElements} :
    expandAllElements env (.variable name (some sub)) mode = none := by
  rfl

end BashLean.Semantics
