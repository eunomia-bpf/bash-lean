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
  simp [expandChangeCase, lookupVar, lookupScalar, fromUTF8?_toByteArray, h]

theorem expandToggleCase_unset {env : Env} {n : String}
    {all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandToggleCase env (.variable n.toUTF8 none) all pattern = some [] := by
  simp [expandToggleCase, lookupVar, lookupScalar, fromUTF8?_toByteArray, h]

/-- An extended pattern in a case-conversion operand is unsupported:
`compilePattern` has no arm for `.extglob` or `.unclosedExtglob`, so
the pattern fails to compile and `expandChangeCase` / `expandToggleCase`
reject the word instead of treating the operator bytes as literals. -/
theorem compilePattern_extglob {env : Env} {op : GlobOp}
    {arms : OneOrMore (List WordPart)} :
    compilePattern env [WordPartF.extglob op arms] = none := by
  simp [compilePattern]

theorem compilePattern_unclosedExtglob {env : Env} {op : GlobOp}
    {arms : OneOrMore (List WordPart)} :
    compilePattern env [WordPartF.unclosedExtglob op arms] = none := by
  simp [compilePattern]

/-- A set ASCII variable with a leading extended pattern is rejected
regardless of the value. -/
theorem expandChangeCase_extglob {env : Env} {n v : String}
    {upper all : Bool} {op : GlobOp} {arms : OneOrMore (List WordPart)}
    {rest : List WordPart} (h : Env.lookup env n = some v) :
    expandChangeCase env (.variable n.toUTF8 none) upper all
        (some (WordPartF.extglob op arms :: rest)) = none := by
  have hcp : compilePattern env (WordPartF.extglob op arms :: rest) = none := by
    simp [compilePattern]
  simp [expandChangeCase, lookupVar, varName?, fromUTF8?_toByteArray, h, hcp]

theorem expandToggleCase_extglob {env : Env} {n v : String}
    {all : Bool} {op : GlobOp} {arms : OneOrMore (List WordPart)}
    {rest : List WordPart} (h : Env.lookup env n = some v) :
    expandToggleCase env (.variable n.toUTF8 none) all
        (some (WordPartF.extglob op arms :: rest)) = none := by
  have hcp : compilePattern env (WordPartF.extglob op arms :: rest) = none := by
    simp [compilePattern]
  simp [expandToggleCase, lookupVar, varName?, fromUTF8?_toByteArray, h, hcp]

/-- A set ASCII variable with no pattern converts the whole value when
`all` is true. -/
theorem expandChangeCase_none_all {env : Env} {n v : String}
    {upper : Bool} (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true) :
    expandChangeCase env (.variable n.toUTF8 none) upper true none =
      some ((if upper then upperChar else lowerChar) v.toUTF8.toList) := by
  rw [expandChangeCase.eq_def]
  simp only [lookupVar, lookupScalar, fromUTF8?_toUTF8, h, hv, ite_true]
  rw [applyCase_none_all]

/-- A set ASCII variable with no pattern toggles the whole value when
`all` is true. -/
theorem expandToggleCase_none_all {env : Env} {n v : String}
    (h : Env.lookup env n = some v)
    (hv : caseSupported none v.toUTF8.toList = true) :
    expandToggleCase env (.variable n.toUTF8 none) true none =
      some (toggleApply true none v.toUTF8.toList) := by
  rw [expandToggleCase.eq_def]
  simp only [lookupVar, lookupScalar, fromUTF8?_toUTF8, h, hv, ite_true]

end BashLean.Semantics
