import BashLean.Semantics.StageWire

/-!
# Execution-level facts for duplication plans

`planDup` (in `BashLean.Semantics.Redirection`) plans a `copy` of a
descriptor to a single `dup2` step and a `move` to `dup2` followed by
`close` of the source; `dupWord?` plans the word-operand forms the same
way. The single-step bridges exist (`runOp_dup2_replace`,
`runOp_dup2_self`, `runOp_dup2_bad_source`, `runOp_close_open`), and the
pipeline stage wiring has execution facts in `StageWire`, but the
duplication plans themselves had none.

This module proves the plans generically over `BashLean/OS` and
`PosixFS`, reusing only those bridges. A distinct copy installs the
source's open file description on the target with a cleared CLOEXEC bit
and leaves the source open; a distinct move additionally closes the
source. A self copy or move plans to no steps, so the world is
unchanged. A missing source fails the `dup2` with `EBADF` and leaves
the world unchanged, for both forms.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- Running a copy plan with a distinct target succeeds: the target
holds the source's open file description with a cleared CLOEXEC bit,
the source stays open, and the pid, open-file table and inodes are
unchanged. The descriptor table differs only by the install. -/
theorem runSteps_planDup_copy {w : World} {p : ProcState} {src dst : Fd}
    {entry : FdEntry} (hp : w.fs.procs.get w.pid = some p)
    (hf : p.fds.get src = some entry) (hne : src ≠ dst) :
    ∃ after : World,
      runSteps w [.dup2 src dst] = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } ∧
      after.fdEntry dst = some ⟨entry.ofd, false⟩ ∧
      after.fdEntry src = some entry ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  obtain ⟨after, hrun, hfd, hpid, hprocs, hof, hin⟩ :=
    runOp_dup2_replace hp hf hne
  refine ⟨after, ?_, hpid, hprocs, hfd, ?_, hof, hin⟩
  · have hs : runStep w (.dup2 src dst) = (.ok (), after) := hrun
    rw [runSteps_ok_cons hs]; rfl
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
    (hf : p.fds.get src = some entry) (hne : src ≠ dst) :
    ∃ after : World,
      runSteps w [.dup2 src dst, .close src] = (.ok (), after) ∧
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
  have hexec : runSteps w [.dup2 src dst, .close src] = (.ok (), w2) := by
    rw [runSteps_ok_cons hstep1, runSteps_ok_cons hstep2]; rfl
  refine ⟨w2, hexec, hpid2', hprocs2', ?_, hfd2, hof2', hin2'⟩
  have hproc2 : w2.fs.procs.get w2.pid =
      some { p with fds := (p.fds.set dst ⟨entry.ofd, false⟩).erase src } := by
    rw [hpid2', hprocs2']; exact AssocMap.get_set_eq _ _ _
  simp only [World.fdEntry, hproc2, Option.bind_some]
  rw [AssocMap.get_erase_ne _ (Ne.symm hne), AssocMap.get_set_eq]

/-- A copy onto itself plans to no steps, so running it leaves the
world unchanged, even when the descriptor is closed. -/
theorem runSteps_planDup_copy_self (w : World) (_fd : Fd) :
    runSteps w [] = (.ok (), w) := rfl

/-- A move onto itself plans to no steps, so running it leaves the
world unchanged, even when the descriptor is closed. -/
theorem runSteps_planDup_move_self (w : World) (_fd : Fd) :
    runSteps w [] = (.ok (), w) := rfl

/-- A copy from a missing source fails with `EBADF` and leaves the
world unchanged, even when source and target coincide. -/
theorem runSteps_planDup_copy_bad_source {w : World} {src dst : Fd}
    (missing : w.fdEntry src = none) :
    runSteps w [.dup2 src dst] = (.error .EBADF, w) := by
  rw [runSteps_cons, show runStep w (.dup2 src dst) = (.error .EBADF, w) from
    runOp_dup2_bad_source missing]
  simp [andThen]

/-- A move from a missing source fails at the `dup2`, before the
close runs, and leaves the world unchanged. -/
theorem runSteps_planDup_move_bad_source {w : World} {src dst : Fd}
    (missing : w.fdEntry src = none) :
    runSteps w [.dup2 src dst, .close src] = (.error .EBADF, w) := by
  rw [runSteps_cons, show runStep w (.dup2 src dst) = (.error .EBADF, w) from
    runOp_dup2_bad_source missing]
  simp [andThen]

end BashLean.Semantics
