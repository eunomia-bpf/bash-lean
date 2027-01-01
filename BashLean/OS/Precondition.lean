import BashLean.OS.Env

/-!
# Init-time environment precondition

`LiveEnvSnapshot` captures the process `environ` and the writable `PATH` dirs
at initialization.  `checkEnvPrecondition s p` is decidable; `Ready p s w` is
an independent semantic predicate over the world.  `evalOS p s` emits concrete
hijack events for dirty startup hooks (`LD_PRELOAD`, `BASH_ENV`, ...) and for
untrusted writable `PATH` directories.  The refinement theorem proves that a
passing precondition yields no hijack events; paired counterexamples show the
`LD_PRELOAD` and `BASH_ENV` hijacks when the precondition fails.
-/

namespace BashLean.OS

/-- Structural string prefix test, reducing by recursion on characters. -/
def prefix? : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => a == b && prefix? as bs

/-- `p` is a prefix of `s`. -/
def strStartsWith (s p : String) : Bool := prefix? s.toList p.toList

theorem strStartsWith_self (s : String) : strStartsWith s s = true := by
  unfold strStartsWith
  have h : ∀ (cs : List Char), prefix? cs cs = true := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c rest ih => simp [prefix?, ih]
  exact h s.toList

/-- Is `d` under a trusted root of the policy? -/
def trustedDir (p : Policy) (d : String) : Bool :=
  p.trustedRoots.any fun r => strStartsWith d r

/-- Snapshot of the live environment at shell initialization. -/
structure LiveEnvSnapshot where
  environ : Env
  writableDirs : List String
deriving DecidableEq, Repr

/-- Snapshot fidelity: the snapshot matches the world's environment and its
recorded writable dirs are exactly the writable `PATH` dirs of the world. -/
def Captures (s : LiveEnvSnapshot) (w : World) : Prop :=
  s.environ = w.environ ∧
    ∀ d, d ∈ s.writableDirs ↔
      w.writable ((d.splitOn "/").filter (fun x => x ≠ "")) = true

/-- Independent semantic readiness predicate over the world. -/
def Ready (p : Policy) (s : LiveEnvSnapshot) (w : World) : Prop :=
  (∀ kv ∈ s.environ, hookDirty p kv.1 kv.2 = false) ∧
    (∀ d ∈ s.writableDirs, trustedDir p d = true) ∧
    s.environ = w.environ

/-- Decidable init-time precondition. -/
def checkEnvPrecondition (s : LiveEnvSnapshot) (p : Policy) : Bool :=
  (dirtyVars p s.environ).isEmpty && s.writableDirs.all (fun d => trustedDir p d)

/-- Soundness: a passing decidable precondition witnesses semantic readiness. -/
theorem snapshot_sound (p : Policy) (s : LiveEnvSnapshot) (w : World)
    (hcap : Captures s w) (hcheck : checkEnvPrecondition s p = true) :
    Ready p s w := by
  unfold checkEnvPrecondition at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨hdirty, hdirs⟩ := hcheck
  have hnil : dirtyVars p s.environ = [] := by
    cases h : dirtyVars p s.environ with
    | nil => rfl
    | cons _ _ => simp [h] at hdirty
  have hHooks := (dirtyVars_nil_iff p s.environ).mp hnil
  have hDirs : ∀ d ∈ s.writableDirs, trustedDir p d = true := by
    intro d hd
    exact (List.all_eq_true).mp hdirs d hd
  exact ⟨hHooks, hDirs, hcap.1⟩

/-- Startup-hook events emitted by `evalOS`. -/
def hookEvents (p : Policy) : Env → List Event
  | [] => []
  | kv :: rest =>
    if hookDirty p kv.1 kv.2 then .hookEvent kv.1 :: hookEvents p rest
    else hookEvents p rest

theorem hookEvents_nil (p : Policy) : ∀ (env : Env),
    dirtyVars p env = [] → hookEvents p env = [] := by
  intro env
  induction env with
  | nil => intro _; rfl
  | cons head rest ih =>
    intro hd
    have hhead : hookDirty p head.1 head.2 = false := by
      cases hb : hookDirty p head.1 head.2
      · rfl
      · simp [dirtyVars, hb] at hd
    have hrest : dirtyVars p rest = [] := by
      simpa [dirtyVars, hhead] using hd
    simp [hookEvents, hhead, ih hrest]

/-- Hijack events for untrusted writable `PATH` dirs. -/
def pathEvents (p : Policy) : List String → List Event
  | [] => []
  | d :: rest =>
    if trustedDir p d then pathEvents p rest
    else .execEvent d :: pathEvents p rest

theorem pathEvents_nil (p : Policy) : ∀ (dirs : List String),
    dirs.all (fun d => trustedDir p d) = true → pathEvents p dirs = [] := by
  intro dirs
  induction dirs with
  | nil => intro _; rfl
  | cons head rest ih =>
    intro hall
    have hhead : trustedDir p head = true := by
      have := (List.all_eq_true).mp hall head (List.mem_cons.mpr (Or.inl rfl))
      exact this
    have hrest : rest.all (fun d => trustedDir p d) = true := by
      apply List.all_eq_true.mpr
      intro d hd
      exact (List.all_eq_true).mp hall d (List.mem_cons.mpr (Or.inr hd))
    simp [pathEvents, hhead, ih hrest]

/-- Explicit OS operational semantics: the events observed when the shell
starts in snapshot `s` under policy `p`. -/
def evalOS (p : Policy) (s : LiveEnvSnapshot) : List Event :=
  hookEvents p s.environ ++ pathEvents p s.writableDirs

/-- Is an event a hijack event (startup hook or untrusted executable)? -/
def isHijack : Event → Bool
  | .hookEvent _ => true
  | .execEvent _ => true
  | .openEvent _ => false
  | .writeEvent _ _ => false

/-- Refinement: with a passing precondition, `evalOS` emits no hijack event. -/
theorem evalOS_no_hijack (p : Policy) (s : LiveEnvSnapshot)
    (hcheck : checkEnvPrecondition s p = true) :
    ∀ e ∈ evalOS p s, isHijack e = false := by
  unfold checkEnvPrecondition at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨hdirty, hdirs⟩ := hcheck
  have hnil : dirtyVars p s.environ = [] := by
    cases h : dirtyVars p s.environ with
    | nil => rfl
    | cons _ _ => simp [h] at hdirty
  have hh := hookEvents_nil p s.environ hnil
  have hp := pathEvents_nil p s.writableDirs hdirs
  intro e he
  simp only [evalOS, List.mem_append, hh, hp] at he
  simp at he

/-! ### Witnesses and paired counterexamples -/

/-- Clean snapshot: no hooks and only a trusted directory. -/
def snapClean : LiveEnvSnapshot :=
  { environ := [], writableDirs := ["/usr/local/bin"] }

def policyUsr : Policy := { trustedRoots := ["/usr"] }

theorem clean_accepted : checkEnvPrecondition snapClean policyUsr = true := by
  simp [checkEnvPrecondition, snapClean, policyUsr, dirtyVars, trustedDir]
  decide

theorem clean_evalOS : evalOS policyUsr snapClean = [] := by
  simp [evalOS, snapClean, policyUsr, hookEvents, pathEvents, trustedDir]
  decide

/-- Dirty `LD_PRELOAD` snapshot. -/
def snapLD : LiveEnvSnapshot :=
  { environ := [("PATH", "/usr/bin"), ("LD_PRELOAD", "/tmp/evil.so")],
    writableDirs := [] }

/-- Dirty `BASH_ENV` snapshot. -/
def snapBashEnv : LiveEnvSnapshot :=
  { environ := [("PATH", "/usr/bin"), ("BASH_ENV", "/tmp/evil.sh")],
    writableDirs := [] }

theorem ldPreload_dirty :
    hookDirty policyUsr "LD_PRELOAD" "/tmp/evil.so" = true := by
  unfold hookDirty
  simp [hookVars, underRoot, policyUsr]

theorem ldPreload_dirtyVars :
    dirtyVars policyUsr snapLD.environ = ["LD_PRELOAD"] := by
  have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
    unfold hookDirty
    simp [hookVars, underRoot, policyUsr, strStartsWith, prefix?]
  simp [snapLD, dirtyVars, hpath, ldPreload_dirty]

theorem ldPreload_rejected : checkEnvPrecondition snapLD policyUsr = false := by
  simp [checkEnvPrecondition, ldPreload_dirtyVars]

theorem ldPreload_hijack :
    Event.hookEvent "LD_PRELOAD" ∈ evalOS policyUsr snapLD := by
  simp [evalOS, hookEvents, snapLD]
  have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
    unfold hookDirty
    simp [hookVars, underRoot, policyUsr]
  simp [hpath, ldPreload_dirty]

theorem bashEnv_dirty :
    hookDirty policyUsr "BASH_ENV" "/tmp/evil.sh" = true := by
  unfold hookDirty
  simp [hookVars, underRoot, policyUsr]

theorem bashEnv_dirtyVars :
    dirtyVars policyUsr snapBashEnv.environ = ["BASH_ENV"] := by
  have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
    unfold hookDirty
    simp [hookVars, underRoot, policyUsr, strStartsWith, prefix?]
  simp [snapBashEnv, dirtyVars, hpath, bashEnv_dirty]

theorem bashEnv_rejected : checkEnvPrecondition snapBashEnv policyUsr = false := by
  simp [checkEnvPrecondition, bashEnv_dirtyVars]

theorem bashEnv_hijack :
    Event.hookEvent "BASH_ENV" ∈ evalOS policyUsr snapBashEnv := by
  simp [evalOS, hookEvents, snapBashEnv]
  have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
    unfold hookDirty
    simp [hookVars, underRoot, policyUsr]
  simp [hpath, bashEnv_dirty]

end BashLean.OS
