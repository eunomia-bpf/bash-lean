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
    expandChangeCase env (.variable n.toUTF8 none) upper all pattern = some [] := by
  simp [expandChangeCase, lookupVar, varName?, fromUTF8?_toByteArray, h]

theorem expandToggleCase_unset {env : Env} {n : String}
    {all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandToggleCase env (.variable n.toUTF8 none) all pattern = some [] := by
  simp [expandToggleCase, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set ASCII variable with no pattern converts the whole value when
`all` is true. -/
theorem expandChangeCase_none_all {env : Env} {n v : String}
    {upper : Bool} (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true) :
    expandChangeCase env (.variable n.toUTF8 none) upper true none =
      some ((if upper then upperChar else lowerChar) v.toUTF8.toList) := by
  rw [expandChangeCase.eq_def]
  simp only [lookupVar, varName?, fromUTF8?_toUTF8, h, hv, ite_true]
  rw [applyCase_none_all]

/-- A set ASCII variable with no pattern toggles the whole value when
`all` is true. -/
theorem expandToggleCase_none_all {env : Env} {n v : String}
    (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true) :
    expandToggleCase env (.variable n.toUTF8 none) true none =
      some (toggleApply true none v.toUTF8.toList) := by
  rw [expandToggleCase.eq_def]
  simp only [lookupVar, varName?, fromUTF8?_toUTF8, h, hv, ite_true]

/-- An empty pattern is admitted: no character matches it, so case
conversion leaves the value unchanged. -/
theorem caseSupported_empty {v : List UInt8} (hv : v.all (· < 128) = true) :
    caseSupported (some []) v = true := by simp [caseSupported, hv]

/-- An empty operand list counts as no pattern: case conversion behaves
as if the pattern were absent. -/
theorem expandChangeCase_empty_pattern {env : Env} {n v : String}
    {upper all : Bool} (h : Env.lookup env n = some v)
    (hv : v.toUTF8.toList.all (· < 128) = true) :
    expandChangeCase env (.variable n.toUTF8 none) upper all (some []) =
      some (applyCase upper all none v.toUTF8.toList) := by
  rw [expandChangeCase.eq_def]
  simp only [lookupVar, varName?, fromUTF8?_toUTF8, h, compilePattern, noPatternPartsOk,
    caseSupported, hv, emptyPatternPartsOk, Bool.and_eq_true, Bool.true_and]
  rw [if_pos trivial]

/-- An empty operand list counts as no pattern: case toggling behaves
as if the pattern were absent. -/
theorem expandToggleCase_empty_pattern {env : Env} {n v : String}
    {all : Bool} (h : Env.lookup env n = some v)
    (hv : v.toUTF8.toList.all (· < 128) = true) :
    expandToggleCase env (.variable n.toUTF8 none) all (some []) =
      some (toggleApply all none v.toUTF8.toList) := by
  rw [expandToggleCase.eq_def]
  simp only [lookupVar, varName?, fromUTF8?_toUTF8, h, compilePattern, noPatternPartsOk,
    caseSupported, hv, emptyPatternPartsOk, Bool.and_eq_true, Bool.true_and]
  rw [if_pos trivial]

end BashLean.Semantics
