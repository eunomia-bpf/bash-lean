import BashLean.Semantics.Unset

/-! # Proofs for the `unset` builtin

Unbounded laws for `evalUnset` and its helpers: scanning a name
leaves the flags alone, scanning a cluster only adds flags, a
usage error and the `-v`/`-f` conflict leave the environment
untouched, and processing names deletes exactly the valid
identifiers while threading the status.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- Dropping one character is taking the tail. -/
theorem drop1_tail (l : List Char) : List.drop 1 l = l.tail := by
  cases l <;> rfl

/-- A name that is not `--` and not an option cluster is returned
unchanged by the scan. -/
theorem unsetOpts_name (opts : UnsetOpts) (a : String) (rest : List String)
    (h : a ≠ "--") (h2 : unsetIsCluster a = false) :
    unsetOpts opts (a :: rest) = some (opts, a :: rest) := by
  rw [unsetOpts.eq_3 opts a rest h]
  rw [ite_eq_right (by simp [h2])]

/-- A well-formed option cluster folds its flags into the scan and
continues with the remaining arguments. -/
theorem unsetOpts_cluster (opts : UnsetOpts) (a : String) (rest : List String)
    (h : a ≠ "--") (hc : unsetIsCluster a = true)
    (hok : unsetClusterOk (List.drop 1 a.toList) = true) :
    unsetOpts opts (a :: rest) =
      unsetOpts (unsetOptsCluster opts (List.drop 1 a.toList)) rest := by
  rw [unsetOpts.eq_3 opts a rest h, ite_eq_left (by simp [hc]),
    drop1_tail, ite_eq_left (by rw [← drop1_tail]; exact hok)]

/-- Folding a cluster never clears the `-v` flag. -/
theorem unsetOptsCluster_varMode_mono (opts : UnsetOpts) (cs : List Char)
    (h : opts.varMode = true) :
    (unsetOptsCluster opts cs).varMode = true := by
  induction cs generalizing opts with
  | nil => exact h
  | cons c cs ih =>
    show (unsetOptsCluster ({ opts with
        varMode := opts.varMode || c == 'v',
        funcMode := opts.funcMode || c == 'f',
        noUnset := opts.noUnset || c == 'n' } : UnsetOpts) cs).varMode = true
    apply ih
    show (opts.varMode || c == 'v') = true
    simp [h]

/-- Folding a cluster never clears the `-f` flag. -/
theorem unsetOptsCluster_funcMode_mono (opts : UnsetOpts) (cs : List Char)
    (h : opts.funcMode = true) :
    (unsetOptsCluster opts cs).funcMode = true := by
  induction cs generalizing opts with
  | nil => exact h
  | cons c cs ih =>
    show (unsetOptsCluster ({ opts with
        varMode := opts.varMode || c == 'v',
        funcMode := opts.funcMode || c == 'f',
        noUnset := opts.noUnset || c == 'n' } : UnsetOpts) cs).funcMode = true
    apply ih
    show (opts.funcMode || c == 'f') = true
    simp [h]

/-- Folding a cluster never clears the `-n` flag. -/
theorem unsetOptsCluster_noUnset_mono (opts : UnsetOpts) (cs : List Char)
    (h : opts.noUnset = true) :
    (unsetOptsCluster opts cs).noUnset = true := by
  induction cs generalizing opts with
  | nil => exact h
  | cons c cs ih =>
    show (unsetOptsCluster ({ opts with
        varMode := opts.varMode || c == 'v',
        funcMode := opts.funcMode || c == 'f',
        noUnset := opts.noUnset || c == 'n' } : UnsetOpts) cs).noUnset = true
    apply ih
    show (opts.noUnset || c == 'n') = true
    simp [h]

/-- Scanning never clears a flag: a successful scan starting from
flags that are set ends with those flags still set. -/
theorem unsetOpts_flags_mono (opts : UnsetOpts) (names : List String) :
    ∀ opts' rest, unsetOpts opts names = some (opts', rest) →
      (opts.varMode = true → opts'.varMode = true) ∧
      (opts.funcMode = true → opts'.funcMode = true) ∧
      (opts.noUnset = true → opts'.noUnset = true) := by
  induction names generalizing opts with
  | nil =>
    intro opts' rest h
    rw [unsetOpts.eq_1] at h
    cases h
    exact ⟨fun hv => hv, fun hf => hf, fun hn => hn⟩
  | cons a rest ih =>
    intro opts' rest' h
    by_cases hdd : a = "--"
    · subst hdd
      rw [unsetOpts.eq_2] at h
      cases h
      exact ⟨fun hv => hv, fun hf => hf, fun hn => hn⟩
    · rw [unsetOpts.eq_3 opts a rest hdd] at h
      by_cases hc : unsetIsCluster a = true
      · rw [ite_eq_left (by simp [hc])] at h
        have htail : List.drop 1 a.toList = a.toList.tail := by
          unfold unsetIsCluster at hc
          cases ha : a.toList with
          | nil =>
            have hh : a.toList.head? = none := by rw [ha]; rfl
            rw [ha] at hc
            simp at hc
          | cons _ _ => rfl
        rw [htail] at h
        by_cases hok : unsetClusterOk (List.drop 1 a.toList) = true
        · rw [ite_eq_left (by rw [← htail]; exact hok)] at h
          obtain ⟨h1, h2, h3⟩ := ih (unsetOptsCluster opts a.toList.tail) opts' rest' h
          exact ⟨fun hv => h1 (unsetOptsCluster_varMode_mono opts _ hv),
            fun hf => h2 (unsetOptsCluster_funcMode_mono opts _ hf),
            fun hn => h3 (unsetOptsCluster_noUnset_mono opts _ hn)⟩
        · rw [ite_eq_right (by rw [← htail]; exact hok)] at h
          cases h
      · rw [ite_eq_right (by simp [hc])] at h
        cases h
        exact ⟨fun hv => hv, fun hf => hf, fun hn => hn⟩

/-- In `-f` mode without `-v`, one name is a no-op, for every
environment and status. -/
theorem unsetName_funcMode (opts : UnsetOpts) (h : opts.funcMode = true)
    (hv : opts.varMode = false) (env : Env) (st : UInt8) (name : String) :
    unsetName opts env st name = (env, st) := by
  unfold unsetName
  by_cases hvn : isVarName name = true
  · rw [hvn, ite_eq_left rfl, ite_eq_left (by simp [h])]
  · rw [ite_eq_right (by simp [hvn]), ite_eq_right (by simp [hv])]

/-- In `-n` mode without `-v`, one name is a no-op, for every
environment and status. -/
theorem unsetName_noUnset (opts : UnsetOpts) (h : opts.noUnset = true)
    (hv : opts.varMode = false) (env : Env) (st : UInt8) (name : String) :
    unsetName opts env st name = (env, st) := by
  unfold unsetName
  by_cases hvn : isVarName name = true
  · rw [hvn, ite_eq_left rfl, ite_eq_left (by simp [h])]
  · rw [ite_eq_right (by simp [hvn]), ite_eq_right (by simp [hv])]

/-- In `-f` mode without `-v`, every name is a no-op. -/
theorem unsetNames_funcMode (opts : UnsetOpts) (h : opts.funcMode = true)
    (hv : opts.varMode = false) (env : Env) (st : UInt8) (names : List String) :
    unsetNames opts env st names = (env, st) := by
  induction names generalizing env st with
  | nil => rfl
  | cons name rest ih =>
    show unsetNames opts (unsetName opts env st name).1
        (unsetName opts env st name).2 rest = (env, st)
    rw [unsetName_funcMode opts h hv env st name]
    exact ih env st

/-- In `-n` mode without `-v`, every name is a no-op. -/
theorem unsetNames_noUnset (opts : UnsetOpts) (h : opts.noUnset = true)
    (hv : opts.varMode = false) (env : Env) (st : UInt8) (names : List String) :
    unsetNames opts env st names = (env, st) := by
  induction names generalizing env st with
  | nil => rfl
  | cons name rest ih =>
    show unsetNames opts (unsetName opts env st name).1
        (unsetName opts env st name).2 rest = (env, st)
    rw [unsetName_noUnset opts h hv env st name]
    exact ih env st

/-- A usage error reports `2` and leaves the environment untouched,
for every environment. -/
theorem evalUnset_badOption (env : Env) (args : List String)
    (h : unsetOpts {} args = none) : evalUnset env args = (2, env) := by
  simp [evalUnset, h]

/-- `-v` and `-f` together report `1` and process no name, for
every environment, whenever the option scan itself succeeds. -/
theorem evalUnset_varFuncConflict (env : Env) (names : List String)
    (h : unsetOpts {} ("-v" :: "-f" :: names) ≠ none) :
    evalUnset env ("-v" :: "-f" :: names) = (1, env) := by
  have hscan : unsetOpts {} ("-v" :: "-f" :: names) =
      unsetOpts (UnsetOpts.mk true true false) names := by
    rw [unsetOpts_cluster _ _ _ (by simp) rfl (by decide),
      unsetOpts_cluster _ _ _ (by simp) rfl (by decide)]
    rfl
  unfold evalUnset
  rw [hscan]
  cases htail : unsetOpts (UnsetOpts.mk true true false) names with
  | none =>
    exact absurd (hscan.trans htail) h
  | some pr =>
    obtain ⟨opts', rest⟩ := pr
    have hmono := unsetOpts_flags_mono (UnsetOpts.mk true true false) names opts' rest htail
    have hcond : (opts'.varMode && opts'.funcMode) = true := by
      simp [hmono.1 rfl, hmono.2.1 rfl]
    simp only [hcond, ite_true]

/-- No arguments reports `0` and leaves the environment untouched. -/
theorem evalUnset_nil (env : Env) : evalUnset env [] = (0, env) := by
  simp [evalUnset, unsetOpts, unsetNames]

/-- A single valid name in the default mode is deleted and the
status is `0`. -/
theorem evalUnset_oneValid (env : Env) (name : String)
    (h : name ≠ "--") (h2 : unsetIsCluster name = false)
    (hv : isVarName name = true) :
    evalUnset env [name] = (0, Env.delete env name) := by
  simp [evalUnset, unsetOpts_name _ _ _ h h2, unsetNames, unsetName, hv]

/-- A single invalid name in the default mode is ignored: status
`0` and the environment untouched. -/
theorem evalUnset_oneInvalid_default (env : Env) (name : String)
    (h : name ≠ "--") (h2 : unsetIsCluster name = false)
    (hv : isVarName name = false) :
    evalUnset env [name] = (0, env) := by
  simp [evalUnset, unsetOpts_name _ _ _ h h2, unsetNames, unsetName, hv]

/-- A single invalid name in `-v` mode reports `1` and leaves the
environment untouched. -/
theorem evalUnset_oneInvalid_var (env : Env) (name : String)
    (h : name ≠ "--") (h2 : unsetIsCluster name = false)
    (hv : isVarName name = false) :
    evalUnset env ["-v", name] = (1, env) := by
  have hscan : unsetOpts {} ("-v" :: [name]) =
      unsetOpts (UnsetOpts.mk true false false) [name] := by
    rw [unsetOpts_cluster _ _ _ (by simp) rfl (by decide)]
    rfl
  simp [evalUnset, hscan, unsetOpts_name _ _ _ h h2, unsetNames, unsetName, hv]

/-- Deleting `name` removes only `name`: a lookup of a different
name is unchanged by the deletion, for every environment. -/
theorem Env.lookup_delete_ne (env : Env) (name other : String)
    (h : name ≠ other) :
    ∀ v, Env.lookup (Env.delete env name) other = some v → Env.lookup env other = some v := by
  induction env with
  | nil => intro v hv; simp [Env.lookup, Env.delete] at hv
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro val hv
    have hdel : Env.delete ((k, v) :: rest) name =
        if k = name then Env.delete rest name else (k, v) :: Env.delete rest name := rfl
    have hlook : Env.lookup ((k, v) :: rest) other =
        if k = other then some v else Env.lookup rest other := rfl
    have hlook' : Env.lookup ((k, v) :: Env.delete rest name) other =
        if k = other then some v else Env.lookup (Env.delete rest name) other := rfl
    rw [hdel] at hv
    rw [hlook]
    by_cases hk : k = name
    · subst hk
      rw [ite_eq_left rfl] at hv
      rw [ite_eq_right h]
      exact ih val hv
    · rw [ite_eq_right hk, hlook'] at hv
      by_cases hk2 : k = other
      · subst hk2
        rw [ite_eq_left rfl] at hv
        rw [ite_eq_left rfl]
        exact hv
      · rw [ite_eq_right hk2] at hv
        rw [ite_eq_right hk2]
        exact ih val hv

end BashLean.Semantics
