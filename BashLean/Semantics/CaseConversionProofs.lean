import BashLean.Semantics.StaticWord
import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.CaseConversionLemmas
import BashLean.OS.Env

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Case-conversion expansion theorems

The `expandChangeCase` / `expandToggleCase` lemmas over the
environment lookup in `BashLean.Semantics.StaticWord`, kept here so
that module stays under the line cap.
-/

namespace BashLean.Semantics

/-- An unset variable expands to empty under case conversion. -/
theorem expandChangeCase_unset {env : Env} {n : String}
    {upper all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandChangeCase env (.variable n.toUTF8 none) upper all pattern = some [] := by
  simp [expandChangeCase, lookupVar, scalarNameAndIndex?, fromUTF8?_toByteArray, h]

theorem expandToggleCase_unset {env : Env} {n : String}
    {all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandToggleCase env (.variable n.toUTF8 none) all pattern = some [] := by
  simp [expandToggleCase, lookupVar, scalarNameAndIndex?, fromUTF8?_toByteArray, h]

/-- A set ASCII variable with no pattern converts the whole value when
`all` is true. -/
theorem expandChangeCase_none_all {env : Env} {n v : String}
    {upper : Bool} (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true) :
    expandChangeCase env (.variable n.toUTF8 none) upper true none =
      some ((if upper then upperChar else lowerChar) v.toUTF8.toList) := by
  rw [expandChangeCase.eq_def]
  simp only [lookupVar, scalarNameAndIndex?, Option.map_some, selectScalar_zero,
    fromUTF8?_toUTF8, h, hv, ite_true]
  rw [applyCase_none_all]

/-- A set ASCII variable with no pattern toggles the whole value when
`all` is true. -/
theorem expandToggleCase_none_all {env : Env} {n v : String}
    (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true) :
    expandToggleCase env (.variable n.toUTF8 none) true none =
      some (toggleApply true none v.toUTF8.toList) := by
  rw [expandToggleCase.eq_def]
  simp only [lookupVar, scalarNameAndIndex?, Option.map_some, selectScalar_zero,
    fromUTF8?_toUTF8, h, hv, ite_true]

end BashLean.Semantics
