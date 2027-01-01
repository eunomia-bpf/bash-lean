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

/-- The `PATH` directories of an environment, split on `:`. -/
def envPathDirs (env : Env) : List String := pathDirs env

/-- The writable `PATH` directories of a world, computed directly from the
world's environment and filesystem. -/
def World.writablePathDirs (w : World) : List String :=
  (envPathDirs w.environ).filter fun d => w.writable (pathSegs d)

/-- Snapshot fidelity: the snapshot matches the world's environment and its
recorded writable dirs are exactly the writable `PATH` dirs of the world. -/
def Captures (s : LiveEnvSnapshot) (w : World) : Prop :=
  s.environ = w.environ ∧
    ∀ d, d ∈ s.writableDirs ↔ d ∈ w.writablePathDirs

/-- Independent semantic readiness predicate over the world computed directly
from `w`: no dirty startup hook in `w.environ` and every writable `PATH` dir
of `w` is under a trusted root. -/
def Ready (p : Policy) (w : World) : Prop :=
  (∀ kv ∈ w.environ, hookDirty p kv.1 kv.2 = false) ∧
    (∀ d ∈ w.writablePathDirs, trustedDir p d = true)

/-- Decidable init-time precondition. -/
def checkEnvPrecondition (s : LiveEnvSnapshot) (p : Policy) : Bool :=
  (dirtyVars p s.environ).isEmpty && s.writableDirs.all (fun d => trustedDir p d)

/-- Soundness: a passing decidable precondition on the captured snapshot
witnesses semantic readiness of the world.  Both components of `hcap` are
consumed: `hcap.1` transports the clean environment, `hcap.2` transports the
trusted writable dirs to the world's actual writable `PATH` dirs. -/
theorem snapshot_sound (p : Policy) (s : LiveEnvSnapshot) (w : World)
    (hcap : Captures s w) (hcheck : checkEnvPrecondition s p = true) :
    Ready p w := by
  unfold checkEnvPrecondition at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨hdirty, hdirs⟩ := hcheck
  have hnil : dirtyVars p s.environ = [] := by
    cases h : dirtyVars p s.environ with
    | nil => rfl
    | cons _ _ => simp [h] at hdirty
  have hHooksSnap := (dirtyVars_nil_iff p s.environ).mp hnil
  have hHooks : ∀ kv ∈ w.environ, hookDirty p kv.1 kv.2 = false := by
    rw [← hcap.1]
    exact hHooksSnap
  have hDirsSnap : ∀ d ∈ s.writableDirs, trustedDir p d = true := by
    intro d hd
    exact (List.all_eq_true).mp hdirs d hd
  have hDirs : ∀ d ∈ w.writablePathDirs, trustedDir p d = true := by
    intro d hd
    have hd' : d ∈ s.writableDirs := (hcap.2 d).mpr hd
    exact hDirsSnap d hd'
  exact ⟨hHooks, hDirs⟩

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

/-- Explicit OS operational semantics: the startup events observed when the
shell starts in snapshot `s` under policy `p`.  Kept as a derived view of
the snapshot capture. -/
def evalOS (p : Policy) (s : LiveEnvSnapshot) : List Event :=
  hookEvents p s.environ ++ pathEvents p s.writableDirs

/-- Explicit OS operational semantics directly on the world `w`: startup hook
events from `w.environ` and executable hijack events for each writable `PATH`
dir of `w` that is not trusted. -/
def evalWorldOS (p : Policy) (w : World) : List Event :=
  hookEvents p w.environ ++ pathEvents p w.writablePathDirs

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

/-- Refinement on worlds: a captured snapshot passing the precondition implies
that executing the world's startup sequence (`evalWorldOS`) emits no hijack
event.  Both `hcap.1` and `hcap.2` are used, via `snapshot_sound`. -/
theorem evalWorldOS_no_hijack (p : Policy) (s : LiveEnvSnapshot) (w : World)
    (hcap : Captures s w) (hcheck : checkEnvPrecondition s p = true) :
    ∀ e ∈ evalWorldOS p w, isHijack e = false := by
  have hready : Ready p w := snapshot_sound p s w hcap hcheck
  obtain ⟨hHooks, hDirs⟩ := hready
  have hnil : dirtyVars p w.environ = [] :=
    (dirtyVars_nil_iff p w.environ).mpr hHooks
  have hh := hookEvents_nil p w.environ hnil
  have hdall : w.writablePathDirs.all (fun d => trustedDir p d) = true :=
    (List.all_eq_true).mpr hDirs
  have hp := pathEvents_nil p w.writablePathDirs hdall
  intro e he
  simp only [evalWorldOS, List.mem_append, hh, hp] at he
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
    simp [hookVars, underRoot, policyUsr]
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
    simp [hookVars, underRoot, policyUsr]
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

/-! ### Worlds: clean witness and dirty counterexamples -/

/-- Inode mode with owner-write set (writable). -/
def writeMode : Mode :=
  { ownerRead := true, ownerWrite := true, ownerExec := true,
    groupRead := true, groupWrite := false, groupExec := true,
    otherRead := true, otherWrite := false, otherExec := true }

/-- Inode mode without owner-write (read-only). -/
def roMode : Mode :=
  { ownerRead := true, ownerWrite := false, ownerExec := true,
    groupRead := true, groupWrite := false, groupExec := true,
    otherRead := true, otherWrite := false, otherExec := true }

/-- Clean world: a trusted `PATH` not present as writable, no hooks. -/
def worldClean : World :=
  { environ := [("PATH", "/usr/bin")], fs := [],
    cwd := [], fd := [], nextFd := 0, uid := 0 }

/-- World whose `PATH` points at a writable `/tmp` directory. -/
def worldWritablePath : World :=
  { environ := [("PATH", "/tmp")],
    fs := [(["tmp"],
            { inode := { id := 2, kind := .dir, mode := writeMode },
              content := [] })],
    cwd := [], fd := [], nextFd := 0, uid := 0 }

/-- World with a dirty `LD_PRELOAD` hook. -/
def worldLD : World :=
  { environ := [("PATH", "/usr/bin"), ("LD_PRELOAD", "/tmp/evil.so")],
    fs := [], cwd := [], fd := [], nextFd := 0, uid := 0 }

/-- World with a dirty `BASH_ENV` hook. -/
def worldBashEnv : World :=
  { environ := [("PATH", "/usr/bin"), ("BASH_ENV", "/tmp/evil.sh")],
    fs := [], cwd := [], fd := [], nextFd := 0, uid := 0 }

/-- Snapshot capturing `worldClean`. -/
def snapWorldClean : LiveEnvSnapshot :=
  { environ := worldClean.environ, writableDirs := [] }

theorem worldClean_dirs : worldClean.writablePathDirs = [] := by
  simp [World.writablePathDirs, envPathDirs, pathDirs, worldClean,
    Env.lookup, World.writable, World.find?]

theorem worldLD_dirs : worldLD.writablePathDirs = [] := by
  simp [World.writablePathDirs, envPathDirs, pathDirs, worldLD,
    Env.lookup, World.writable, World.find?]

theorem worldBashEnv_dirs : worldBashEnv.writablePathDirs = [] := by
  simp [World.writablePathDirs, envPathDirs, pathDirs, worldBashEnv,
    Env.lookup, World.writable, World.find?]

theorem splitChar_path : splitChar ':' "/tmp" = ["/tmp"] := by decide

theorem worldWritablePath_dirs :
    worldWritablePath.writablePathDirs = ["/tmp"] := by
  unfold World.writablePathDirs envPathDirs pathDirs
  simp only [worldWritablePath, Env.lookup, ↓reduceIte, splitChar_path]
  decide

theorem snapWorldClean_captures : Captures snapWorldClean worldClean := by
  constructor
  · simp [snapWorldClean]
  · intro d
    rw [worldClean_dirs]
    simp [snapWorldClean]

theorem snapWorldClean_accepted :
    checkEnvPrecondition snapWorldClean policyUsr = true := by
  simp [checkEnvPrecondition, snapWorldClean, worldClean, policyUsr, dirtyVars,
    hookDirty, hookVars, underRoot]

/-- `snapshot_sound` applied to the clean world. -/
theorem worldClean_ready : Ready policyUsr worldClean :=
  snapshot_sound policyUsr snapWorldClean worldClean snapWorldClean_captures
    snapWorldClean_accepted

theorem worldClean_evalWorldOS : evalWorldOS policyUsr worldClean = [] := by
  rw [evalWorldOS, worldClean_dirs]
  simp [hookEvents, pathEvents, worldClean, policyUsr,
    hookDirty, hookVars, underRoot]

/-- A snapshot capturing `worldWritablePath` must have `"/tmp"` in its
writable dirs, so the trusted-root check fails. -/
theorem worldWritablePath_rejects :
    ∀ s, Captures s worldWritablePath →
      checkEnvPrecondition s policyUsr = false := by
  intro s hcap
  have hmem : "/tmp" ∈ s.writableDirs := by
    rw [hcap.2 "/tmp", worldWritablePath_dirs]; simp
  have huntrusted : trustedDir policyUsr "/tmp" = false := by
    unfold trustedDir strStartsWith
    simp [prefix?, policyUsr]
  have hall : s.writableDirs.all (fun d => trustedDir policyUsr d) = false := by
    cases h : s.writableDirs.all (fun d => trustedDir policyUsr d) with
    | false => rfl
    | true =>
      have ht := (List.all_eq_true.mp h) "/tmp" hmem
      rw [huntrusted] at ht
      simp at ht
  simp [checkEnvPrecondition, hall]

theorem worldWritablePath_not_ready : ¬ Ready policyUsr worldWritablePath := by
  intro hr
  have hmem : "/tmp" ∈ worldWritablePath.writablePathDirs := by
    rw [worldWritablePath_dirs]; simp
  have ht := hr.2 "/tmp" hmem
  have h0 : trustedDir policyUsr "/tmp" = false := by
    unfold trustedDir strStartsWith
    simp [prefix?, policyUsr]
  rw [h0] at ht
  simp at ht

/-- A capturing snapshot of the writable-PATH world never passes. -/
theorem worldWritablePath_snap_mismatch (s : LiveEnvSnapshot)
    (hs : s.writableDirs = []) : ¬ Captures s worldWritablePath := by
  intro hcap
  have hmem : "/tmp" ∈ s.writableDirs := by
    rw [hcap.2 "/tmp", worldWritablePath_dirs]; simp
  rw [hs] at hmem
  simp at hmem

/-- World counterexamples: dirty `LD_PRELOAD` and `BASH_ENV` are not ready,
every capturing snapshot fails the precondition, and `evalWorldOS` emits the
concrete hook hijack event. -/
theorem worldLD_hijack_rejected :
    ¬ Ready policyUsr worldLD ∧
      Event.hookEvent "LD_PRELOAD" ∈ evalWorldOS policyUsr worldLD ∧
      (∀ s, Captures s worldLD →
        checkEnvPrecondition s policyUsr = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    have hmem : ("LD_PRELOAD", "/tmp/evil.so") ∈ worldLD.environ := by
      simp [worldLD]
    have hfalse := hr.1 ("LD_PRELOAD", "/tmp/evil.so") hmem
    rw [ldPreload_dirty] at hfalse
    simp at hfalse
  · have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
      unfold hookDirty
      simp [hookVars, underRoot, policyUsr]
    rw [evalWorldOS, worldLD_dirs]
    simp [hookEvents, pathEvents, worldLD, hpath, ldPreload_dirty]
  · intro s hcap
    have hdirty : dirtyVars policyUsr s.environ = ["LD_PRELOAD"] := by
      rw [hcap.1]
      have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
        unfold hookDirty
        simp [hookVars, underRoot, policyUsr]
      simp [worldLD, dirtyVars, hpath, ldPreload_dirty]
    simp [checkEnvPrecondition, hdirty]

theorem worldBashEnv_hijack_rejected :
    ¬ Ready policyUsr worldBashEnv ∧
      Event.hookEvent "BASH_ENV" ∈ evalWorldOS policyUsr worldBashEnv ∧
      (∀ s, Captures s worldBashEnv →
        checkEnvPrecondition s policyUsr = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    have hmem : ("BASH_ENV", "/tmp/evil.sh") ∈ worldBashEnv.environ := by
      simp [worldBashEnv]
    have hfalse := hr.1 ("BASH_ENV", "/tmp/evil.sh") hmem
    rw [bashEnv_dirty] at hfalse
    simp at hfalse
  · have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
      unfold hookDirty
      simp [hookVars, underRoot, policyUsr]
    rw [evalWorldOS, worldBashEnv_dirs]
    simp [hookEvents, pathEvents, worldBashEnv, hpath, bashEnv_dirty]
  · intro s hcap
    have hdirty : dirtyVars policyUsr s.environ = ["BASH_ENV"] := by
      rw [hcap.1]
      have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
        unfold hookDirty
        simp [hookVars, underRoot, policyUsr]
      simp [worldBashEnv, dirtyVars, hpath, bashEnv_dirty]
    simp [checkEnvPrecondition, hdirty]

end BashLean.OS
