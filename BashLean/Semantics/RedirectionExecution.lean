import BashLean.Semantics.Redirection

/-!
# Execution-level facts for `close` and single-target `open` steps

The `dup2` step of a redirection plan has execution-level facts
(`planDup2_replace`, `planDup2_self`, `planDup2_bad_source` in
`BashLean.Semantics.Redirection`). This module supplies the same kind
of bridge for the other two step forms, using only the generic
`BashLean/OS` and `PosixFS` semantics.

Closing a descriptor that is already closed succeeds and leaves the
world unchanged, matching Bash. Closing an open descriptor removes
exactly that entry from the calling process's descriptor table; the
process table, open-file table and inodes are otherwise unchanged.

An `open` step on a single target is either the self case, where the
kernel returns the target itself and nothing is duplicated, or the
other case, where the fresh descriptor is duplicated onto the target
and then closed. In the other case the duplication is an
`OS.dup2_replace` step over the fresh descriptor, so the target
acquires the opened description with a cleared CLOEXEC bit.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- The `close` step of a plan on an absent descriptor is a no-op.
The raw syscall would return `EBADF`; the plan's step succeeds on an
already-closed descriptor, as Bash does, and leaves the world
unchanged. -/
theorem runStep_close_closed {w : World} {fd : Fd} (h : w.fdEntry fd = none) :
    runStep w (.close fd) = (.ok (), w) := by
  simp [runStep, h]

/-- Closing an open descriptor succeeds. The calling process's
descriptor table loses exactly that entry; the process table is
updated in place and the open-file table and inodes are unchanged. -/
theorem runOp_close_open {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (hf : p.fds.get fd = some entry) :
    ∃ after : World, runOp w (.close fd) = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid { p with fds := p.fds.erase fd } ∧
      after.fdEntry fd = none ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  have plain : w.pipeOp? (.close fd) = none := rfl
  have hclose : ∃ s' : FSState, closeFdInState w.fs w.pid p fd = some s' := by
    refine ⟨(w.fs.setProc w.pid { p with fds := p.fds.erase fd }).setLocks
      (if ((w.fs.setProc w.pid { p with fds := p.fds.erase fd }).ofdRefCount entry.ofd == 0) = true then
        releaseOfdLocks
          (match w.fs.openFiles.get entry.ofd with
           | some ofd => releasePidLocks (w.fs.setProc w.pid { p with fds := p.fds.erase fd }).locks ofd.ino w.pid
           | none => (w.fs.setProc w.pid { p with fds := p.fds.erase fd }).locks)
        entry.ofd
      else
        match w.fs.openFiles.get entry.ofd with
        | some ofd => releasePidLocks (w.fs.setProc w.pid { p with fds := p.fds.erase fd }).locks ofd.ino w.pid
        | none => (w.fs.setProc w.pid { p with fds := p.fds.erase fd }).locks), ?_⟩
    unfold closeFdInState
    rw [hf]
    rfl
  obtain ⟨s', hclose⟩ := hclose
  have hproc : s'.procs = w.fs.procs.set w.pid { p with fds := p.fds.erase fd } := by
    simp only [closeFdInState, hf] at hclose
    cases hclose
    rfl
  refine ⟨{ w with fs := s' }, ?_, rfl, hproc, ?_, ?_, ?_⟩
  · simp [runOp, World.syscall, requiresProcessRequest, plain, World.linux, evalOp,
      lookupProc, hp, hclose]
  · simp [World.fdEntry, hproc, AssocMap.get_set_eq, AssocMap.get_erase_eq]
  · have : s'.openFiles = w.fs.openFiles := by
      simp only [closeFdInState, hf] at hclose
      cases hclose
      rfl
    exact this
  · have : s'.inodes = w.fs.inodes := by
      simp only [closeFdInState, hf] at hclose
      cases hclose
      rfl
    exact this

/-- The `close` step of a plan on an open descriptor succeeds and
removes exactly that entry from the calling process's descriptor
table. -/
theorem runStep_close_open {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (hf : p.fds.get fd = some entry) :
    ∃ after : World, runStep w (.close fd) = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid { p with fds := p.fds.erase fd } ∧
      after.fdEntry fd = none ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  have hne : w.fdEntry fd ≠ none := by simp [World.fdEntry, hp, hf]
  obtain ⟨after, h, hpid, hprocs, hfd, hof, hin⟩ := runOp_close_open hp hf
  exact ⟨after, by simp [runStep, hne, h], hpid, hprocs, hfd, hof, hin⟩

/-- An `open` step on a single target that is the freshly returned
descriptor leaves the world the open produced. -/
theorem runStep_open_self {w after : World} {path : String} {flags : OpenFlags} {fd : Fd}
    (h : w.syscall (.open path flags 0o666) = (.ok (.okFd fd), after)) :
    runStep w (.open path flags [fd]) = (.ok (), after) := by
  simp [runStep, h, installFd_self]

/-- An `open` step on a single target distinct from the freshly
returned descriptor duplicates the fresh descriptor onto the target
and then closes the temporary descriptor. -/
theorem runStep_open_other {w after : World} {path : String} {flags : OpenFlags}
    {fd dst : Fd} (h : w.syscall (.open path flags 0o666) = (.ok (.okFd fd), after))
    (hne : fd ≠ dst) :
    runStep w (.open path flags [dst]) =
      andThen (runOp after (.dup2 fd dst)) (runOp · (.close fd)) := by
  simp only [runStep, h]
  exact installFd_other after hne

/-- In the other case, the duplication part of an `open` step is an
`OS.dup2_replace` step over the fresh descriptor: the target acquires
the opened description with a cleared CLOEXEC bit, and the process
table, open-file table and inodes are updated exactly as
`OS.dup2_replace` states. -/
theorem runStep_open_dup2 {w after : World} {path : String} {flags : OpenFlags}
    {fd dst : Fd} {p : ProcState} {entry : FdEntry}
    (_h : w.syscall (.open path flags 0o666) = (.ok (.okFd fd), after))
    (hp : after.fs.procs.get after.pid = some p)
    (hentry : p.fds.get fd = some entry) (hne : fd ≠ dst) :
    ∃ after' : World, OS.Dup2Step after fd dst after' ∧
      after'.pid = after.pid ∧
      after'.fs.procs = after.fs.procs.set after.pid { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } ∧
      after'.fs.openFiles = after.fs.openFiles ∧ after'.fs.inodes = after.fs.inodes :=
  OS.dup2_replace hp hentry hne

end BashLean.Semantics
