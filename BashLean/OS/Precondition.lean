import BashLean.OS.Env

/-!
# Init-time environment precondition

`LiveEnvSnapshot` captures the process `environ` and the writable `PATH` dirs
at initialization.  `checkEnvPrecondition s p` is decidable; `Ready p w` is
an independent semantic predicate over the world.  `evalOS p s` emits concrete
hijack events for dirty startup hooks (`LD_PRELOAD`, `BASH_ENV`, ...) and for
untrusted writable `PATH` directories.  The refinement theorem proves that a
passing precondition yields no hijack events; paired counterexamples show the
`LD_PRELOAD` and `BASH_ENV` hijacks when the precondition fails.
-/

namespace BashLean.OS

/-- Is `d` at or below a trusted root of the policy? -/
def trustedDir (p : Policy) (d : String) : Bool := underRoot p.trustedRoots d

/-- Snapshot of the live environment at shell initialization. -/
structure LiveEnvSnapshot where
  environ : Env
  writableDirs : List String
deriving DecidableEq, Repr

/-- The directories searched by a shell started in this world. Bash uses its
built-in path only when `PATH` is absent. An empty `PATH` is kept. -/
def World.startupPathDirs (w : World) : List String :=
  match Env.lookup w.environ "PATH" with
  | some _ => pathDirs w.environ
  | none => splitChar ':' w.defaultPath

/-- Environment for searching at Bash startup. A missing PATH gets the
build default for lookup only. Keep using the actual export list for execve. -/
def World.startupSearchEnv (w : World) : Env :=
  match Env.lookup w.environ "PATH" with
  | some _ => w.environ
  | none => ("PATH", w.defaultPath) :: w.environ

/-- Lookup and the startup policy agree on the entire ordered list,
including duplicates and empty components. -/
theorem World.pathDirs_startupSearchEnv (w : World) :
    pathDirs w.startupSearchEnv = w.startupPathDirs := by
  unfold startupSearchEnv startupPathDirs
  cases Env.lookup w.environ "PATH" <;> rfl

/-- The writable search directories of a world at shell startup, computed directly from the
world's environment and filesystem. -/
def World.writablePathDirs (w : World) : List String :=
  w.startupPathDirs.filter fun d => w.writable d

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

/-- A successful bare-name lookup splits the search path at its first
hit. With a faithful passing snapshot, each writable entry through that
hit has a trusted spelling. -/
theorem startup_lookup_trusted {s : LiveEnvSnapshot} {w : World} {p : Policy}
    {cmd path : String} {id : ImageIdentity} (capture : Captures s w)
    (check : checkEnvPrecondition s p = true) (bare : cmd.contains '/' = false)
    (hit : w.pathLookup w.startupSearchEnv cmd = some (path, id)) :
    ∃ before dir after, w.startupPathDirs = before ++ dir :: after ∧
      candidate dir cmd = path ∧ w.executable path = .ok id ∧
      (∀ d ∈ before, w.hasExec d cmd = false) ∧
      ∀ d ∈ before ++ [dir], w.writable d = true → trustedDir p d = true := by
  obtain ⟨before, dir, after, dirs, rfl, image, earlier⟩ :=
    (World.pathLookup_eq_some_iff bare).mp hit
  rw [World.pathDirs_startupSearchEnv] at dirs
  refine ⟨before, dir, after, dirs, rfl, image, earlier, ?_⟩
  intro d probed writable
  apply (snapshot_sound p s w capture check).2
  rw [World.writablePathDirs, List.mem_filter, dirs]
  have part : before ++ [dir] <+: before ++ dir :: after := ⟨after, by simp⟩
  exact ⟨part.subset probed, writable⟩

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
  | _ => false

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
  have untrusted : hookTrusted policyUsr "LD_PRELOAD" "/tmp/evil.so" = false := by decide
  simp [hookDirty, hookVars, untrusted]

theorem ldPreload_dirtyVars :
    dirtyVars policyUsr snapLD.environ = ["LD_PRELOAD"] := by
  have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
    unfold hookDirty
    simp [hookVars, policyUsr]
  simp [snapLD, dirtyVars, hpath, ldPreload_dirty]

theorem ldPreload_rejected : checkEnvPrecondition snapLD policyUsr = false := by
  simp [checkEnvPrecondition, ldPreload_dirtyVars]

theorem ldPreload_hijack :
    Event.hookEvent "LD_PRELOAD" ∈ evalOS policyUsr snapLD := by
  simp [evalOS, hookEvents, snapLD]
  have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
    unfold hookDirty
    simp [hookVars, policyUsr]
  simp [hpath, ldPreload_dirty]

theorem bashEnv_dirty :
    hookDirty policyUsr "BASH_ENV" "/tmp/evil.sh" = true := by
  have untrusted : hookTrusted policyUsr "BASH_ENV" "/tmp/evil.sh" = false := by decide
  simp [hookDirty, hookVars, untrusted]

theorem bashEnv_dirtyVars :
    dirtyVars policyUsr snapBashEnv.environ = ["BASH_ENV"] := by
  have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
    unfold hookDirty
    simp [hookVars, policyUsr]
  simp [snapBashEnv, dirtyVars, hpath, bashEnv_dirty]

theorem bashEnv_rejected : checkEnvPrecondition snapBashEnv policyUsr = false := by
  simp [checkEnvPrecondition, bashEnv_dirtyVars]

theorem bashEnv_hijack :
    Event.hookEvent "BASH_ENV" ∈ evalOS policyUsr snapBashEnv := by
  simp [evalOS, hookEvents, snapBashEnv]
  have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
    unfold hookDirty
    simp [hookVars, policyUsr]
  simp [hpath, bashEnv_dirty]

/-- Spellings that share the text `/usr` with a trusted root but name, search
or execute something outside it. Each was accepted by a plain prefix test. -/
theorem prefix_spellings_untrusted :
    (["/usr-evil/a.so", "/usr/../tmp/a.so", "/usr/lib/a.so:/tmp/b.so",
        "/usr/lib/a.so /tmp/b.so"].all fun v =>
      !hookTrusted policyUsr "LD_PRELOAD" v) = true ∧
    (["/usr/lib:", "/usr/lib;/tmp"].all fun v =>
      !hookTrusted policyUsr "LD_LIBRARY_PATH" v) = true ∧
    (["/usr/$(id)", "/usr/`id`", "/usr/$X"].all fun v =>
      !hookTrusted policyUsr "BASH_ENV" v) = true ∧
    (["/usr-evil/bin", "/usr/../tmp", "usr", ""].all fun d =>
      !trustedDir policyUsr d) = true := by
  decide

/-- Real lists under a trusted root stay usable. -/
theorem trusted_spellings_accepted :
    hookTrusted policyUsr "LD_PRELOAD" ":/usr/lib/a.so /usr//lib/./b.so" = true ∧
    hookTrusted policyUsr "LD_LIBRARY_PATH" "/usr/lib:/usr/local/lib" = true ∧
    hookTrusted policyUsr "BASH_ENV" "/usr/share/my env.sh" = true ∧
    trustedDir policyUsr "/usr" = true ∧ trustedDir policyUsr "/usr/bin/" = true := by
  decide

/-! ### Worlds: clean witness and dirty counterexamples -/

def worldClean : World :=
  { environ := [("PATH", "/usr/bin")] }

def worldWritablePath : World :=
  { environ := [("PATH", "/tmp")]
    fs := (PosixFS.execOp .linux .init 1 (.mkdir "/tmp")).1 }

def worldLD : World :=
  { environ := [("PATH", "/usr/bin"), ("LD_PRELOAD", "/tmp/evil.so")] }

def worldBashEnv : World :=
  { environ := [("PATH", "/usr/bin"), ("BASH_ENV", "/tmp/evil.sh")] }

/-- Snapshot capturing `worldClean`. -/
def snapWorldClean : LiveEnvSnapshot :=
  { environ := worldClean.environ, writableDirs := [] }

open PosixFS

theorem worldClean_dirs : worldClean.writablePathDirs = [] := by
  have hr : resolveAt OsProfile.linux.traits .init ⟨0,0,18,0,[],[]⟩ 0 "/usr/bin" true =
      .error .ENOENT := by
    change Except.map Prod.fst (resolveAux _ _ _ 40 0 ["usr", "bin"] true false) = _
    rw [resolveAux]
    rfl
  have hp : lookupProc FSState.init 1 = .ok ⟨0,0,18,0,[],[]⟩ := rfl
  have hw : worldClean.writable "/usr/bin" = false := by
    simp only [worldClean, World.writable, World.resolve, hp, Bind.bind, Except.bind,
      show "/usr/bin".isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hr]
  change ["/usr/bin"].filter worldClean.writable = []
  simp [hw]

theorem worldLD_dirs : worldLD.writablePathDirs = [] :=
  worldClean_dirs

theorem worldBashEnv_dirs : worldBashEnv.writablePathDirs = [] :=
  worldClean_dirs

theorem splitChar_path : splitChar ':' "/tmp" = ["/tmp"] := by decide

theorem worldWritablePath_dirs :
    worldWritablePath.writablePathDirs = ["/tmp"] := by
  have hr : resolveAt OsProfile.linux.traits worldWritablePath.fs ⟨0,0,18,0,[],[]⟩ 0
      "/tmp" true = .ok 1 := by
    change Except.map Prod.fst (resolveAux _ _ _ 40 0 ["tmp"] true false) = _
    rw [resolveAux]
    change Except.map Prod.fst (resolveAux OsProfile.linux.traits worldWritablePath.fs
      ⟨0,0,18,0,[],[]⟩ 40 1 [] true false) = _
    rw [resolveAux]
    rfl
  have hp : lookupProc worldWritablePath.fs 1 = .ok ⟨0,0,18,0,[],[]⟩ := rfl
  have hw : worldWritablePath.writable "/tmp" = true := by
    simp only [World.writable, World.resolve, show worldWritablePath.pid = 1 from rfl,
      hp, Bind.bind, Except.bind, show "/tmp".isEmpty = false from rfl,
      Bool.false_eq_true, ↓reduceIte, hr]
    rfl
  change ["/tmp"].filter worldWritablePath.writable = ["/tmp"]
  simp [hw]

theorem snapWorldClean_captures : Captures snapWorldClean worldClean := by
  constructor
  · simp [snapWorldClean]
  · intro d
    rw [worldClean_dirs]
    simp [snapWorldClean]

theorem snapWorldClean_accepted :
    checkEnvPrecondition snapWorldClean policyUsr = true := by
  simp [checkEnvPrecondition, snapWorldClean, worldClean, policyUsr, dirtyVars,
    hookDirty, hookVars]

/-- `snapshot_sound` applied to the clean world. -/
theorem worldClean_ready : Ready policyUsr worldClean :=
  snapshot_sound policyUsr snapWorldClean worldClean snapWorldClean_captures
    snapWorldClean_accepted

theorem worldClean_evalWorldOS : evalWorldOS policyUsr worldClean = [] := by
  rw [evalWorldOS, worldClean_dirs]
  simp [hookEvents, pathEvents, worldClean, policyUsr,
    hookDirty, hookVars]

/-- A snapshot capturing `worldWritablePath` must have `"/tmp"` in its
writable dirs, so the trusted-root check fails. -/
theorem worldWritablePath_rejects :
    ∀ s, Captures s worldWritablePath →
      checkEnvPrecondition s policyUsr = false := by
  intro s hcap
  have hmem : "/tmp" ∈ s.writableDirs := by
    rw [hcap.2 "/tmp", worldWritablePath_dirs]; simp
  have huntrusted : trustedDir policyUsr "/tmp" = false := by decide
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
  have h0 : trustedDir policyUsr "/tmp" = false := by decide
  rw [h0] at ht
  simp at ht

/-- Starting without `PATH` is rejected when the built-in path searches a
writable current directory, whatever roots the policy trusts. -/
theorem absent_path_rejected {w : World} {s : LiveEnvSnapshot} (p : Policy)
    (absent : Env.lookup w.environ "PATH" = none)
    (searched : "." ∈ splitChar ':' w.defaultPath) (writable : w.writable "." = true)
    (hcap : Captures s w) : checkEnvPrecondition s p = false := by
  have hmem : "." ∈ s.writableDirs := by
    rw [hcap.2 "."]
    simp [World.writablePathDirs, World.startupPathDirs, absent, searched, writable]
  have untrusted : trustedDir p "." = false := by
    simp [trustedDir, underRoot, show isAbsolute "." = false from by decide]
  cases h : checkEnvPrecondition s p with
  | false => rfl
  | true =>
    simp only [checkEnvPrecondition, Bool.and_eq_true, List.all_eq_true] at h
    rw [h.2 "." hmem] at untrusted
    contradiction

/-- The upstream built-in path searches the current directory. -/
theorem default_path_searches_cwd : "." ∈ splitChar ':' ({} : World).defaultPath := by
  decide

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
      simp [hookVars, policyUsr]
    rw [evalWorldOS, worldLD_dirs]
    simp [hookEvents, pathEvents, worldLD, hpath, ldPreload_dirty]
  · intro s hcap
    have hdirty : dirtyVars policyUsr s.environ = ["LD_PRELOAD"] := by
      rw [hcap.1]
      have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
        unfold hookDirty
        simp [hookVars, policyUsr]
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
      simp [hookVars, policyUsr]
    rw [evalWorldOS, worldBashEnv_dirs]
    simp [hookEvents, pathEvents, worldBashEnv, hpath, bashEnv_dirty]
  · intro s hcap
    have hdirty : dirtyVars policyUsr s.environ = ["BASH_ENV"] := by
      rw [hcap.1]
      have hpath : hookDirty policyUsr "PATH" "/usr/bin" = false := by
        unfold hookDirty
        simp [hookVars, policyUsr]
      simp [worldBashEnv, dirtyVars, hpath, bashEnv_dirty]
    simp [checkEnvPrecondition, hdirty]

end BashLean.OS
