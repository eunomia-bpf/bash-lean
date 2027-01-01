import BashLean.OS.Preservation

/-! # Refinement of shell requests to POSIX filesystem operations -/

namespace BashLean.OS

open PosixFS

/-- Successful calls and errno results both require a POSIX step.
An unspecified outcome keeps the world unchanged. -/
def MatchesPosix (w : World) (op : PosixOp) (r : Result PosixResult) (w' : World) : Prop :=
  match r with
  | .ok v => StepPosix .linux w.fs w.pid op v w'.fs
  | .error e => StepPosix .linux w.fs w.pid op (.err e) w'.fs ∧ w' = w
  | .blocked => False
  | .unsupported _ => w' = w

theorem World.linux_refines (w : World) (op : PosixOp) :
    MatchesPosix w op (w.linux op).1 (w.linux op).2 := by
  unfold linux
  split
  · rename_i s r rest he
    exact StepPosix.okFSM (s' := s) (res := r) (by rw [he]; exact List.Mem.head _)
  · rename_i s e rest he
    have hm : Outcome.err s e ∈ evalOp .linux w.pid op w.fs := by
      rw [he]; exact List.Mem.head _
    have hs := Proofs.evalOp_err_preserves_state hm
    subst s
    exact ⟨StepPosix.errFSM hm, rfl⟩
  all_goals exact rfl

/-- Ordinary syscall steps refine the Linux selection. Pipe-specific I/O
and process management have separate rules. -/
theorem OS.syscall_refines {w w' : World} {op : PosixOp} {r : Result PosixResult}
    {events : List Event} (noPipe : w.pipeOp? op = none)
    (ordinary : requiresProcessRequest op = false)
    (hs : OS.step w (.syscall op) r events w') : MatchesPosix w op r w' := by
  simp only [OS.step, OS.run, observe, World.syscall, ordinary, Bool.false_eq_true,
    ↓reduceIte, noPipe, Prod.mk.injEq] at hs
  rw [← hs.1, ← hs.2.2]
  exact w.linux_refines op

/-- The descriptor entry of the calling process, without dereferencing
its open file description. -/
def World.fdEntry (w : World) (fd : Fd) : Option FdEntry :=
  (w.fs.procs.get w.pid).bind (·.fds.get fd)

/-- A successful copy, including its exact syscall observation. -/
abbrev OS.Dup2Step (w : World) (src dst : Fd) (after : World) : Prop :=
  OS.step w (.syscall (.dup2 src dst)) (.ok (.okFd dst))
    [.syscall w.pid (.dup2 src dst) (.ok (.okFd dst))] after

/-- A missing source descriptor leaves the world unchanged, even when
both descriptor numbers are the same. -/
theorem OS.dup2_bad_source {w : World} {src : Fd} (dst : Fd)
    (missing : w.fdEntry src = none) :
    OS.step w (.syscall (.dup2 src dst)) (.error .EBADF)
      [.syscall w.pid (.dup2 src dst) (.error .EBADF)] w := by
  have plain : w.pipeOp? (.dup2 src dst) = none := rfl
  cases hp : w.fs.procs.get w.pid with
  | none =>
    simp [OS.step, OS.run, observe, World.syscall, requiresProcessRequest, plain,
      World.linux, evalOp, lookupProc, hp]
  | some p =>
    simp [World.fdEntry, hp] at missing
    simp [OS.step, OS.run, observe, World.syscall, requiresProcessRequest, plain,
      World.linux, evalOp, lookupProc, hp, missing]

/-- Self-duplication checks the source but preserves even its CLOEXEC bit. -/
theorem OS.dup2_self {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (source : p.fds.get fd = some entry) :
    OS.Dup2Step w fd fd w := by
  unfold OS.Dup2Step
  have plain : w.pipeOp? (.dup2 fd fd) = none := rfl
  simp [OS.step, OS.run, observe, World.syscall, requiresProcessRequest, plain,
    World.linux, evalOp, lookupProc, hp, source]

private theorem install_after_close (fds : AssocMap Fd FdEntry) (fd : Fd) (entry : FdEntry) :
    (fds.erase fd).set fd entry = fds.set fd entry := by
  simp only [AssocMap.set, AssocMap.erase_erase]

/-- A distinct target acquires the source's open file description and a
clear CLOEXEC bit. Replacing an occupied target can affect locks, but
only the calling process's target entry changes in the descriptor tables. -/
theorem OS.dup2_replace {w : World} {p : ProcState} {src dst : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (source : p.fds.get src = some entry)
    (different : src ≠ dst) :
    ∃ after : World,
      OS.Dup2Step w src dst after ∧
      after.pid = w.pid ∧ after.fs.procs = w.fs.procs.set w.pid
        { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  have plain : w.pipeOp? (.dup2 src dst) = none := rfl
  unfold OS.Dup2Step
  cases target : p.fds.get dst <;>
    simp [OS.step, OS.run, observe, World.syscall, requiresProcessRequest, plain,
      World.linux, evalOp, lookupProc, hp, source, different, closeFdInState, target,
      FSState.setProc, FSState.setLocks, AssocMap.set_set_same, install_after_close]

/-- Copying a to b before copying b to c leaves b and c on a's original
description. Reversing the order leaves c on b's original description.
The original descriptions need not be distinct. -/
theorem OS.dup2_order {w : World} {p : ProcState} {a b c : Fd} {x y : FdEntry}
    (hp : w.fs.procs.get w.pid = some p)
    (ha : p.fds.get a = some x) (hb : p.fds.get b = some y)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    ∃ left first right second,
      OS.Dup2Step w a b left ∧ OS.Dup2Step left b c first ∧
      OS.Dup2Step w b c right ∧ OS.Dup2Step right a b second ∧
      first.fdEntry b = some ⟨x.ofd, false⟩ ∧ first.fdEntry c = some ⟨x.ofd, false⟩ ∧
      second.fdEntry b = some ⟨x.ofd, false⟩ ∧ second.fdEntry c = some ⟨y.ofd, false⟩ := by
  obtain ⟨left, stepL, pidL, tableL, _⟩ := OS.dup2_replace hp ha ab
  have procL : left.fs.procs.get left.pid =
      some { p with fds := p.fds.set b ⟨x.ofd, false⟩ } := by simp [pidL, tableL]
  obtain ⟨first, stepF, pidF, tableF, _⟩ :=
    OS.dup2_replace procL (AssocMap.get_set_eq ..) bc
  obtain ⟨right, stepR, pidR, tableR, _⟩ := OS.dup2_replace hp hb bc
  have procR : right.fs.procs.get right.pid =
      some { p with fds := p.fds.set c ⟨y.ofd, false⟩ } := by simp [pidR, tableR]
  have aStillOpen : (p.fds.set c ⟨y.ofd, false⟩).get a = some x := by
    rw [AssocMap.get_set_ne _ _ ac, ha]
  obtain ⟨second, stepS, pidS, tableS, _⟩ := OS.dup2_replace procR aStillOpen ab
  refine ⟨left, first, right, second, stepL, stepF, stepR, stepS, ?_⟩
  simp [World.fdEntry, pidF, tableF, pidS, tableS, AssocMap.get_set_cases, bc, Ne.symm bc]

/-- Both processes see the same descriptor entries and the same OFD table
immediately after a successful fork. -/
theorem OS.fork_shares {w w' : World} {child : Pid} {events : List Event}
    {p : ProcState} (hp : w.fs.procs.get w.pid = some p)
    (hs : OS.step w .fork (.ok child) events w') :
    w'.fs.procs.get child = some p ∧ w'.fs.procs.get w.pid = some p ∧
    w'.fs.openFiles = w.fs.openFiles ∧ w'.inactive.get child = some w.toProcessImage := by
  simp only [OS.step, OS.run, observe, World.fork, hp, Prod.mk.injEq, Result.ok.injEq] at hs
  rw [← hs.2.2, ← hs.1]
  simp [FSState.setProc, AssocMap.get_set_cases, hp]

theorem OS.execve_failed {w w' : World} {path : String} {argv : List String}
    {env : Env} {e : Errno} {events : List Event}
    (hs : OS.step w (.execve path argv env) (.error e) events w') :
    w' = w ∧ events = [.execve w.pid path argv env (.error e)] := by
  cases he : w.executable path <;>
    simp [OS.step, OS.run, observe, World.execve, he] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  exact ⟨rfl, rfl⟩

/-- In the same world, lookup supplies a successful load of this exact
image. The environment installed by execve may differ from the search environment. -/
theorem OS.execve_of_pathLookup {w : World} {searchEnv : Env} {cmd path : String}
    {id : ImageIdentity} (hit : w.pathLookup searchEnv cmd = some (path, id))
    (argv : List String) (env : Env) :
    ∃ w', OS.step w (.execve path argv env) (.ok id)
      [.execve w.pid path argv env (.ok id)] w' := by
  simp [OS.step, OS.run, observe, World.execve, World.executable_of_pathLookup hit]

theorem OS.execve_loaded {w w' : World} {path : String} {argv : List String}
    {env : Env} {id : ImageIdentity} {events : List Event}
    (hs : OS.step w (.execve path argv env) (.ok id) events w') :
    w.executable path = .ok id ∧ w'.image = some id ∧ w'.argv = argv ∧
    w'.environ = env ∧ w'.pid = w.pid ∧ w'.fs = closeCloexecFds w.fs w.pid := by
  cases he : w.executable path <;>
    simp [OS.step, OS.run, observe, World.execve, he] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lift the upstream descriptor theorem through an actual executable load. -/
theorem OS.execve_cloexec {w w' : World} {path : String} {argv : List String}
    {env : Env} {id : ImageIdentity} {events : List Event}
    {p : ProcState} {fd : Fd} {fe : FdEntry} (hp : w.fs.procs.get w.pid = some p)
    (hn : p.fds.keys.Nodup) (hf : p.fds.get fd = some fe)
    (hs : OS.step w (.execve path argv env) (.ok id) events w') :
    ∃ q, w'.fs.procs.get w'.pid = some q ∧
      (fe.cloexec = true → q.fds.get fd = none) ∧
      (fe.cloexec = false → q.fds.get fd = some fe) := by
  obtain ⟨_, _, _, _, hpid, hfs⟩ := OS.execve_loaded hs
  rw [hpid, hfs]
  apply Proofs.execve_closes_cloexec (prof := .linux) hp hn hf
  simp [evalOp, lookupProc, hp]

/-- The startup policy applies to the loaded world, including partial traces.
No restriction on subsequent external effects follows from readiness alone. -/
theorem OS.startup_no_hijack {w w' : World} {path : String} {argv : List String}
    {env : Env} {id : ImageIdentity} {events observed : List Event}
    {p : Policy} {s : LiveEnvSnapshot}
    (load : OS.step w (.execve path argv env) (.ok id) events w')
    (part : observed <+: evalWorldOS p w')
    (capture : Captures s w') (check : checkEnvPrecondition s p = true) :
    ∀ e ∈ events ++ observed, isHijack e = false := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · have trace : events = [.execve w.pid path argv env (.ok id)] := by
      simp only [OS.step, OS.run, observe, Prod.mk.injEq] at load
      rw [← load.2.1, load.1]
    rw [trace, List.mem_singleton] at h
    rw [h]
    rfl
  · exact evalWorldOS_no_hijack p s w' capture check e (part.subset h)

end BashLean.OS
