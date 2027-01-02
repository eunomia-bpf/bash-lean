import BashLean.Semantics.StaticWord
import BashLean.Semantics.StaticWordProofs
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
    expandChangeCase env (some (Env.lookup env n)) upper all pattern = some [] := by
  simp [expandChangeCase, h]

theorem expandToggleCase_unset {env : Env} {n : String}
    {all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandToggleCase env (some (Env.lookup env n)) all pattern = some [] := by
  simp [expandToggleCase, h]

/-- A set ASCII variable with no pattern converts the whole value when
`all` is true. -/
theorem expandChangeCase_none_all {env : Env} {n v : String}
    {upper : Bool} (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true) :
    expandChangeCase env (some (Env.lookup env n)) upper true none =
      some ((if upper then upperChar else lowerChar) v.toUTF8.toList) := by
  rw [expandChangeCase.eq_def]
  simp only [h, hv, ite_true]
  rw [applyCase_none_all]

/-- A set ASCII variable with no pattern toggles the whole value when
`all` is true. -/
theorem expandToggleCase_none_all {env : Env} {n v : String}
    (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true) :
    expandToggleCase env (some (Env.lookup env n)) true none =
      some (toggleApply true none v.toUTF8.toList) := by
  rw [expandToggleCase.eq_def]
  simp only [h, hv, ite_true]

end BashLean.Semantics
