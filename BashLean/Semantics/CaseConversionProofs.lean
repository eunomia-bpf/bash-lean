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

/-- An empty pattern is the identity for case conversion: the pattern
compiles to no tokens, and no token matches the head byte. -/
theorem applyCaseFuel_empty (upper : Bool) :
    ∀ {fuel} (all : Bool) (v : List UInt8), v.length < fuel →
      applyCaseFuel fuel upper all (some []) v = v := by
  intro fuel
  induction fuel with
  | zero => intro all v hv; omega
  | succ fuel ih =>
    intro all v hv
    cases v with
    | nil => rfl
    | cons b bs =>
      have hpat : patternMatchesHead [] (b :: bs) = false := rfl
      rw [applyCaseFuel.eq_4, hpat]
      simp only [reduceIte, Bool.false_eq_true]
      cases all with
      | false => rfl
      | true => simp only [if_true]; rw [ih true bs (by simp at hv; omega)]

theorem applyCase_empty (upper all : Bool) (v : List UInt8) :
    applyCase upper all (some []) v = v :=
  applyCaseFuel_empty upper all v (by simp)

theorem expandChangeCase_empty {env : Env} {n v : String}
    {upper all : Bool}
    (h : Env.lookup env n = some v)
    (hv : v.toUTF8.toList.all (· < 128) = true) :
    expandChangeCase env (.variable n.toUTF8 none) upper all (some []) =
      some v.toUTF8.toList := by
  have hsupp : caseSupported (some ([] : List GlobTok)) v.toByteArray.toList = true := by
    show caseSupported (some ([] : List GlobTok)) v.toUTF8.toList = true
    unfold caseSupported
    simp only [hv, Bool.and_true]
  simp [expandChangeCase, lookupVar, varName?, fromUTF8?_toByteArray, h,
    compilePattern, hsupp, applyCase_empty]

/-- An empty pattern is the identity for case toggling. -/
theorem toggleApplyFuel_empty :
    ∀ {fuel} (all : Bool) (v : List UInt8), v.length < fuel →
      toggleApplyFuel fuel all (some []) v = v := by
  intro fuel
  induction fuel with
  | zero => intro all v hv; omega
  | succ fuel ih =>
    intro all v hv
    cases v with
    | nil => rfl
    | cons b bs =>
      have hpat : patternMatchesHead [] (b :: bs) = false := rfl
      rw [toggleApplyFuel.eq_4, hpat]
      simp only [reduceIte, Bool.false_eq_true]
      cases all with
      | false => rfl
      | true => simp only [if_true]; rw [ih true bs (by simp at hv; omega)]

theorem toggleApply_empty (all : Bool) (v : List UInt8) :
    toggleApply all (some []) v = v :=
  toggleApplyFuel_empty all v (by simp)

theorem expandToggleCase_empty {env : Env} {n v : String}
    {all : Bool}
    (h : Env.lookup env n = some v)
    (hv : v.toUTF8.toList.all (· < 128) = true) :
    expandToggleCase env (.variable n.toUTF8 none) all (some []) =
      some v.toUTF8.toList := by
  have hsupp : caseSupported (some ([] : List GlobTok)) v.toByteArray.toList = true := by
    show caseSupported (some ([] : List GlobTok)) v.toUTF8.toList = true
    unfold caseSupported
    simp only [hv, Bool.and_true]
  simp [expandToggleCase, lookupVar, varName?, fromUTF8?_toByteArray, h,
    compilePattern, hsupp, toggleApply_empty]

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
