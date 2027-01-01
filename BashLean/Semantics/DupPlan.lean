import BashLean.Semantics.StageWire

/-!
# Execution-level facts for duplication plans

`planDup` (in `BashLean.Semantics.Redirection`) plans a descriptor copy or
move. These theorems run the steps it returns, `(planDup ..).map (runSteps w)`.

A copy to another descriptor installs the source's open file description
there with a cleared CLOEXEC bit and leaves the source open. A move also
closes the source. Copying or moving a descriptor onto itself leaves the world
unchanged, even when it is closed. With another target, a closed source fails
with `EBADF` and leaves the world unchanged.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

variable {env : Env} {dir : Direction} {source : FdSource}

/-- Running a copy plan with a distinct target succeeds: the target
holds the source's open file description with a cleared CLOEXEC bit,
the source stays open, and the pid, open-file table and inodes are
unchanged. The descriptor table differs only by the install. -/
theorem runSteps_planDup_copy {w : World} {p : ProcState} {src dst : Fd}
    {entry : FdEntry} (hp : w.fs.procs.get w.pid = some p)
    (hf : p.fds.get src = some entry)
    (ht : targetFd? dir source = some dst) (hne : src ≠ dst) :
    ∃ after : World,
      (planDup env dir source (.copy src)).map (runSteps w) = some (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } ∧
      after.fdEntry dst = some ⟨entry.ofd, false⟩ ∧
      after.fdEntry src = some entry ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  obtain ⟨after, hrun, hfd, hpid, hprocs, hof, hin⟩ :=
    runOp_dup2_replace hp hf hne
  refine ⟨after, ?_, hpid, hprocs, hfd, ?_, hof, hin⟩
  · have hs : runStep w (.dup2 src dst) = (.ok (), after) := hrun
    rw [planDup_copy ht hne, Option.map_some, runSteps_ok_cons hs]; rfl
  · have hproc : after.fs.procs.get after.pid =
        some { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } := by
      rw [hpid, hprocs]; exact AssocMap.get_set_eq _ _ _
    simp only [World.fdEntry, hproc, Option.bind_some]
    rw [AssocMap.get_set_ne _ _ hne, hf]

/-- Running a move plan with a distinct target succeeds: the target
holds the source's open file description with a cleared CLOEXEC bit,
the source is closed, and the pid, open-file table and inodes are
unchanged. The descriptor table differs only by the install and the
erasure, in the plan's order. -/
theorem runSteps_planDup_move {w : World} {p : ProcState} {src dst : Fd}
    {entry : FdEntry} (hp : w.fs.procs.get w.pid = some p)
    (hf : p.fds.get src = some entry)
    (ht : targetFd? dir source = some dst) (hne : src ≠ dst) :
    ∃ after : World,
      (planDup env dir source (.move src)).map (runSteps w) = some (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid
        { p with fds := (p.fds.set dst ⟨entry.ofd, false⟩).erase src } ∧
      after.fdEntry dst = some ⟨entry.ofd, false⟩ ∧
      after.fdEntry src = none ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  obtain ⟨w1, h1, _hfd1, hpid1, hprocs1, hof1, hin1⟩ :=
    runOp_dup2_replace hp hf hne
  have hproc1 : w1.fs.procs.get w1.pid =
      some { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } := by
    rw [hpid1, hprocs1]; exact AssocMap.get_set_eq _ _ _
  have hsrc1 : (p.fds.set dst ⟨entry.ofd, false⟩).get src = some entry := by
    rw [AssocMap.get_set_ne _ _ hne, hf]
  obtain ⟨w2, h2, hpid2, hprocs2, hfd2, hof2, hin2⟩ :=
    runOp_close_open hproc1 hsrc1
  have hpid2' : w2.pid = w.pid := hpid2.trans hpid1
  have hprocs2' : w2.fs.procs = w.fs.procs.set w.pid
      { p with fds := (p.fds.set dst ⟨entry.ofd, false⟩).erase src } := by
    rw [hpid1, hprocs1, AssocMap.set_set_same] at hprocs2; exact hprocs2
  have hof2' : w2.fs.openFiles = w.fs.openFiles := hof2.trans hof1
  have hin2' : w2.fs.inodes = w.fs.inodes := hin2.trans hin1
  have hstep1 : runStep w (.dup2 src dst) = (.ok (), w1) := h1
  have hstep2 : runStep w1 (.close src) = (.ok (), w2) := by
    have hne1 : w1.fdEntry src ≠ none := by simp [World.fdEntry, hproc1, hsrc1]
    simp [runStep, hne1, h2]
  have hexec : (planDup env dir source (.move src)).map (runSteps w) = some (.ok (), w2) := by
    rw [planDup_move ht hne, Option.map_some, runSteps_ok_cons hstep1, runSteps_ok_cons hstep2]
    rfl
  refine ⟨w2, hexec, hpid2', hprocs2', ?_, hfd2, hof2', hin2'⟩
  have hproc2 : w2.fs.procs.get w2.pid =
      some { p with fds := (p.fds.set dst ⟨entry.ofd, false⟩).erase src } := by
    rw [hpid2', hprocs2']; exact AssocMap.get_set_eq _ _ _
  simp only [World.fdEntry, hproc2, Option.bind_some]
  rw [AssocMap.get_erase_ne _ (Ne.symm hne), AssocMap.get_set_eq]

/-- Copying a descriptor onto itself leaves the world unchanged, even when it
is closed. -/
theorem runSteps_planDup_copy_self {w : World} {fd : Fd}
    (ht : targetFd? dir source = some fd) :
    (planDup env dir source (.copy fd)).map (runSteps w) = some (.ok (), w) := by
  simp [planDup, ht, runSteps]

/-- Moving a descriptor onto itself leaves the world unchanged and does not
close it. -/
theorem runSteps_planDup_move_self {w : World} {fd : Fd}
    (ht : targetFd? dir source = some fd) :
    (planDup env dir source (.move fd)).map (runSteps w) = some (.ok (), w) := by
  simp [planDup, ht, runSteps]

/-- A copy from a closed descriptor to another one fails with `EBADF` and
leaves the world unchanged. -/
theorem runSteps_planDup_copy_bad_source {w : World} {src dst : Fd}
    (ht : targetFd? dir source = some dst) (hne : src ≠ dst)
    (missing : w.fdEntry src = none) :
    (planDup env dir source (.copy src)).map (runSteps w) = some (.error .EBADF, w) := by
  rw [planDup_copy ht hne, Option.map_some, runSteps_cons,
    show runStep w (.dup2 src dst) = (.error .EBADF, w) from runOp_dup2_bad_source missing]
  simp [andThen]

/-- A move from a closed descriptor to another one fails at the `dup2`, before
the close, and leaves the world unchanged. -/
theorem runSteps_planDup_move_bad_source {w : World} {src dst : Fd}
    (ht : targetFd? dir source = some dst) (hne : src ≠ dst)
    (missing : w.fdEntry src = none) :
    (planDup env dir source (.move src)).map (runSteps w) = some (.error .EBADF, w) := by
  rw [planDup_move ht hne, Option.map_some, runSteps_cons,
    show runStep w (.dup2 src dst) = (.error .EBADF, w) from runOp_dup2_bad_source missing]
  simp [andThen]

end BashLean.Semantics
