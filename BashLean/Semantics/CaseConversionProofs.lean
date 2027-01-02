import BashLean.Semantics.StaticWord
import BashLean.Semantics.NameLists
import BashLean.Semantics.StaticWordQuery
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
  simp [expandChangeCase, lookupVar, varName?, fromUTF8?_toByteArray, h]

theorem expandToggleCase_unset {env : Env} {n : String}
    {all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandToggleCase env (.variable n.toUTF8 none) all pattern = some [] := by
  simp [expandToggleCase, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- With fuel above the value's length, a present empty pattern
matches no character, so `applyCaseFuel` is the identity. -/
theorem applyCaseFuel_empty_of_lt {upper : Bool} :
    ∀ (fuel : Nat) (v : List UInt8), v.length < fuel →
      applyCaseFuel fuel upper true (some []) v = v := by
  intro fuel
  induction fuel with
  | zero => intro v h; omega
  | succ fuel ih =>
    intro v h
    cases v with
    | nil => rfl
    | cons b bs =>
      rw [applyCaseFuel.eq_4]
      simp only [patternMatchesHead_nil, Bool.false_eq_true, reduceIte]
      rw [ih bs (by simp at h; omega)]

/-- A present empty pattern matches no character, so `applyCase` is
the identity on the value. -/
theorem applyCase_empty {upper all : Bool} {v : List UInt8} :
    applyCase upper all (some []) v = v := by
  rw [applyCase.eq_def]
  cases all with
  | false => cases v <;> rfl
  | true => exact applyCaseFuel_empty_of_lt _ _ (by simp)

/-- With fuel above the value's length, a present empty pattern
matches no character, so `toggleApplyFuel` is the identity. -/
theorem toggleApplyFuel_empty_of_lt :
    ∀ (fuel : Nat) (v : List UInt8), v.length < fuel →
      toggleApplyFuel fuel true (some []) v = v := by
  intro fuel
  induction fuel with
  | zero => intro v h; omega
  | succ fuel ih =>
    intro v h
    cases v with
    | nil => rfl
    | cons b bs =>
      rw [toggleApplyFuel.eq_4]
      simp only [patternMatchesHead_nil, Bool.false_eq_true, reduceIte]
      rw [ih bs (by simp at h; omega)]

/-- A present empty pattern matches no character, so `toggleApply`
is the identity on the value. -/
theorem toggleApply_empty {all : Bool} {v : List UInt8} :
    toggleApply all (some []) v = v := by
  rw [toggleApply.eq_def]
  cases all with
  | false => cases v <;> rfl
  | true => exact toggleApplyFuel_empty_of_lt _ _ (by simp)

/-- A set ASCII variable whose pattern compiles to no tokens from a
quoted piece keeps its value: the present empty pattern matches no
character. -/
theorem expandChangeCase_empty {env : Env} {n v : String}
    {upper all : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hv : caseSupported (some []) v.toUTF8.toList = true)
    (ht : compilePattern env pattern = some [])
    (hq : casePatternUnquoted pattern = false) :
    expandChangeCase env (.variable n.toUTF8 none) upper all (some pattern) =
      some v.toUTF8.toList := by
  rw [expandChangeCase.eq_def]
  simp only [lookupVar, varName?, fromUTF8?_toUTF8, h, ht, hv, hq,
    Bool.false_eq_true, reduceIte, ite_true]
  rw [applyCase_empty]

/-- A set ASCII variable whose pattern compiles to no tokens from
unquoted pieces only converts as if the pattern were absent. -/
theorem expandChangeCase_empty_unquoted {env : Env} {n v : String}
    {upper all : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true)
    (ht : compilePattern env pattern = some [])
    (hq : casePatternUnquoted pattern = true) :
    expandChangeCase env (.variable n.toUTF8 none) upper all (some pattern) =
      some (applyCase upper all none v.toUTF8.toList) := by
  rw [expandChangeCase.eq_def]
  simp only [lookupVar, varName?, fromUTF8?_toUTF8, h, ht, hv, hq, ite_true]

/-- A set ASCII variable with a present empty pattern keeps its
value under toggling, as for `expandChangeCase`. -/
theorem expandToggleCase_empty {env : Env} {n v : String}
    {all : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hv : caseSupported (some []) v.toUTF8.toList = true)
    (ht : compilePattern env pattern = some [])
    (hq : casePatternUnquoted pattern = false) :
    expandToggleCase env (.variable n.toUTF8 none) all (some pattern) =
      some v.toUTF8.toList := by
  rw [expandToggleCase.eq_def]
  simp only [lookupVar, varName?, fromUTF8?_toUTF8, h, ht, hv, hq,
    Bool.false_eq_true, reduceIte, ite_true]
  rw [toggleApply_empty]

/-- A set ASCII variable whose toggle pattern compiles to no tokens
from unquoted pieces only toggles as if the pattern were absent. -/
theorem expandToggleCase_empty_unquoted {env : Env} {n v : String}
    {all : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true)
    (ht : compilePattern env pattern = some [])
    (hq : casePatternUnquoted pattern = true) :
    expandToggleCase env (.variable n.toUTF8 none) all (some pattern) =
      some (toggleApply all none v.toUTF8.toList) := by
  rw [expandToggleCase.eq_def]
  simp only [lookupVar, varName?, fromUTF8?_toUTF8, h, ht, hv, hq, ite_true]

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

end BashLean.Semantics
