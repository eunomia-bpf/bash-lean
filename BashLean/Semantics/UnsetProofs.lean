import BashLean.Semantics.Unset

/-! # Proofs for the `unset` builtin

Unbounded characterizations of `scanUnsetOpts` and `unsetNames`:
options are scanned only before the first name, and the status and
environment of processing every name follow from the flags. -/

namespace BashLean.Semantics

open BashLean.OS

/-- A valid variable name is never an option cluster: its first
character is a letter or `_`, never `-`. -/
theorem isUnsetOption_of_isVarName {s : String} (h : isVarName s = true) :
    isUnsetOption s = false := by
  cases hs : s.toList with
  | nil => simp [isVarName, hs] at h
  | cons c cs =>
    have h' : ((c.isAlpha || c == '_') && cs.all (fun d => d.isAlpha || d.isDigit || d == '_')) = true := by
      have hh : isVarName s = true := h
      simp only [isVarName, hs] at hh
      exact hh
    have hc : (c.isAlpha || c == '_') = true := by
      cases h1 : c.isAlpha || c == '_' with
      | false => simp [h1] at h'
      | true => rfl
    by_cases hcd : c = '-'
    · subst hcd; simp at hc
    · simp [isUnsetOption, hs, hcd]

/-- A valid variable name is never `--`. -/
theorem ne_ddash_of_isVarName {s : String} (h : isVarName s = true) :
    s ≠ "--" := by
  rintro rfl
  have : isVarName "--" = false := by decide
  rw [this] at h
  exact Bool.noConfusion h

/-- An option scan with no arguments keeps the flags. -/
theorem scanUnsetOpts_nil (o : UnsetOpts) :
    scanUnsetOpts o [] = some (o, []) := rfl

/-- `--` ends the option scan; every later argument is a name. -/
theorem scanUnsetOpts_ddash (o : UnsetOpts) (rest : List String) :
    scanUnsetOpts o ("--" :: rest) = some (o, rest) := rfl

/-- A valid cluster sets its flags and continues scanning. -/
theorem scanUnsetOpts_cluster {o : UnsetOpts} {a : String} {rest : List String}
    (hd : a ≠ "--") (h : isUnsetOption a = true)
    (hvalid : (a.toList.drop 1).all unsetOptChar = true) :
    scanUnsetOpts o (a :: rest) =
      scanUnsetOpts (unsetApplyOpts o (a.toList.drop 1)) rest := by
  simp only [scanUnsetOpts, hd, h, hvalid, ite_false, ite_true]

/-- An invalid cluster is a usage error: no flags, no names. -/
theorem scanUnsetOpts_badCluster {o : UnsetOpts} {a : String} {rest : List String}
    (hd : a ≠ "--") (h : isUnsetOption a = true)
    (hbad : (a.toList.drop 1).all unsetOptChar = false) :
    scanUnsetOpts o (a :: rest) = none := by
  simp only [scanUnsetOpts, hd, h, hbad, ite_false, ite_true, Bool.false_eq_true,
    ite_eq_right, if_neg]

/-- A non-option argument stops the scan: it and the rest are names. -/
theorem scanUnsetOpts_firstName {o : UnsetOpts} {a : String} {rest : List String}
    (hd : a ≠ "--") (h : isUnsetOption a = false) :
    scanUnsetOpts o (a :: rest) = some (o, a :: rest) := by
  simp [scanUnsetOpts, hd, h]

/-- A lone `-` is a name, not an option. -/
theorem isUnsetOption_dash : isUnsetOption "-" = false := by decide

/-- A two-letter cluster is an option. -/
theorem isUnsetOption_cluster : isUnsetOption "-vn" = true := by decide

/-- An invalid `-x` cluster rejects at the top level. -/
theorem evalUnset_badCluster (env : Env) :
    evalUnset env ["-x", "X"] = (2, env) := by
  simp [evalUnset, scanUnsetOpts, isUnsetOption, unsetOptChar]

/-- `-v` and `-f` together report `1` and process no name. -/
theorem evalUnset_varFun (env : Env) :
    evalUnset env ["-vf", "X"] = (1, env) := by
  simp [evalUnset, scanUnsetOpts, isUnsetOption, unsetOptChar,
    unsetApplyOpts, unsetOptChar]

/-- A variable name is deleted by default, in any position. -/
theorem evalUnset_var (env : Env) (name : String) (h : isVarName name = true) :
    evalUnset env [name] = (0, Env.delete env name) := by
  simp [evalUnset, scanUnsetOpts, isUnsetOption_of_isVarName h,
    ne_ddash_of_isVarName h, unsetNames, unsetOne, h]

/-- `-n` suppresses deletion of a variable. -/
theorem evalUnset_nameOnly (env : Env) (name : String)
    (h : isVarName name = true) :
    evalUnset env ["-n", name] = (0, env) := by
  have hn : isUnsetOption "-n" = true := by decide
  have hn' : (("-n").toList.drop 1).all unsetOptChar = true := by decide
  simp [evalUnset, scanUnsetOpts, hn, hn', isUnsetOption_of_isVarName h,
    ne_ddash_of_isVarName h, unsetOptChar, unsetApplyOpts, unsetNames, unsetOne, h]

/-- `-f` leaves variables untouched. -/
theorem evalUnset_fun (env : Env) (name : String)
    (ho : isUnsetOption name = false) (hd : name ≠ "--") :
    evalUnset env ["-f", name] = (0, env) := by
  have hf : isUnsetOption "-f" = true := by decide
  have hf' : (("-f").toList.drop 1).all unsetOptChar = true := by decide
  simp [evalUnset, scanUnsetOpts, hf, hf', ho, hd, unsetOptChar,
    unsetApplyOpts, unsetNames, unsetOne]

/-- Without `-v`, an invalid name is ignored. -/
theorem evalUnset_invalid_ignored (env : Env) (name : String)
    (h : isVarName name = false) (ho : isUnsetOption name = false)
    (hd : name ≠ "--") :
    evalUnset env [name] = (0, env) := by
  simp [evalUnset, scanUnsetOpts, ho, hd, unsetNames, unsetOne, h]

/-- With `-v`, an invalid name reports `1` and keeps the environment. -/
theorem evalUnset_invalid_var (env : Env) (name : String)
    (h : isVarName name = false) (ho : isUnsetOption name = false)
    (hd : name ≠ "--") :
    evalUnset env ["-v", name] = (1, env) := by
  have hv : isUnsetOption "-v" = true := by decide
  have hv' : (("-v").toList.drop 1).all unsetOptChar = true := by decide
  simp [evalUnset, scanUnsetOpts, hv, hv', ho, hd, unsetOptChar,
    unsetApplyOpts, unsetNames, unsetOne, h]

/-- Every name is processed: a valid name after an invalid one is
still deleted, and the status stays `1`. -/
theorem unsetNames_var_mixed (env : Env) (bad good : String)
    (hb : isVarName bad = false) (hg : isVarName good = true) :
    unsetNames { var := true } env [bad, good] = (true, Env.delete env good) := by
  simp [unsetNames, unsetOne, hb, hg]

/-- A deleted name is absent from the resulting environment. -/
theorem evalUnset_var_lookup (env : Env) (name : String)
    (h : isVarName name = true) :
    (evalUnset env [name]).2.lookup name = none := by
  rw [evalUnset_var env name h]
  exact Env.lookup_delete_self _ _

/-- Deleting one name leaves the lookup of every other name
unchanged. -/
theorem evalUnset_var_lookup_other (env : Env) (name other : String)
    (h : isVarName name = true) (hne : other ≠ name) :
    (evalUnset env [name]).2.lookup other = Env.lookup env other := by
  rw [evalUnset_var env name h]
  exact Env.lookup_delete_other hne

end BashLean.Semantics
