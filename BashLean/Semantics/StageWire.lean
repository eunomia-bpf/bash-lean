import BashLean.Semantics.RedirectionExecution

/-!
# Execution-level facts for pipeline stage wiring

`planStageWire` (in `BashLean.Semantics.Redirection`) installs a fresh
pipe's read end on descriptor `0` and its write end on descriptor `1`,
closing each original end. The plan has a shape lemma, but the steps it
produces had no execution-level fact: that the two installations and
the two closes happen in this order, and that the order is exactly what
preserves the second pipe end while the first is being installed.

This module proves the distinct case generically over `BashLean/OS` and
`PosixFS`, reusing `runOp_dup2_replace` and `runOp_close_open`. Both
pipe ends must be distinct from each other and from both targets: the
read end may not be `0` or `1` (the write-end install would overwrite
it before it is duplicated), and the write end may not be `0` or `1`
(the read-end install would overwrite it first). The self cases, where
an end already is its target, are the empty plans of
`planStageWire_self` and need no theorem. The mixed cases, where
exactly one end already is its target, are covered by
`runSteps_planStageWire_read_self` and
`runSteps_planStageWire_write_self`: the self end keeps its original
entry, CLOEXEC bit included, and only the other end is installed and
closed.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- The mixed plan where the read end already is `0`: only the write
end is installed on `1` and closed. -/
theorem planStageWire_read_self (readFd writeFd : Fd)
    (hr : readFd = 0) (hw : writeFd ≠ 1) :
    planStageWire readFd writeFd = [.dup2 writeFd 1, .close writeFd] := by
  simp [planStageWire, hr, hw]

/-- The mixed plan where the write end already is `1`: only the read
end is installed on `0` and closed. -/
theorem planStageWire_write_self (readFd writeFd : Fd)
    (hr : readFd ≠ 0) (hw : writeFd = 1) :
    planStageWire readFd writeFd = [.dup2 readFd 0, .close readFd] := by
  simp [planStageWire, hr, hw]

/-- A failed plan keeps its world through every remaining step. -/
theorem runSteps_foldl_nonok (rest : List RedirStep) (r : Result Unit)
    (w : World) (hr : r ≠ .ok ()) :
    rest.foldl (fun acc step => andThen acc (runStep · step)) (r, w) = (r, w) := by
  induction rest with
  | nil => rfl
  | cons _ rest ih => simp only [List.foldl_cons]; cases r <;> simp_all [andThen]

/-- Running a plan runs its first step and threads the world it
produces into the rest. -/
theorem runSteps_cons (w : World) (s : RedirStep) (rest : List RedirStep) :
    runSteps w (s :: rest) = andThen (runStep w s) (runSteps · rest) := by
  show rest.foldl (fun acc step => andThen acc (runStep · step)) (runStep w s) =
    andThen (runStep w s)
      (fun x => rest.foldl (fun acc step => andThen acc (runStep · step)) (.ok (), x))
  cases h : runStep w s with
  | mk r w' =>
    cases r with
    | ok _ => rfl
    | error e => rw [runSteps_foldl_nonok rest _ _ (by simp)]; rfl
    | blocked => rw [runSteps_foldl_nonok rest _ _ (by simp)]; rfl
    | unsupported why => rw [runSteps_foldl_nonok rest _ _ (by simp)]; rfl

/-- A successful first step hands its world to the rest of the plan. -/
theorem runSteps_ok_cons {w w' : World} {s : RedirStep} {rest : List RedirStep}
    (h : runStep w s = (.ok (), w')) :
    runSteps w (s :: rest) = runSteps w' rest := by
  rw [runSteps_cons, h]
  rfl

/-- Running a pipeline stage's wiring plan, with both pipe ends
distinct from each other and from `0` and `1`, succeeds. Descriptor
`0` holds the read end's open file description and descriptor `1` the
write end's, both with a cleared CLOEXEC bit; both original pipe ends
are closed. The process id, open-file table and inodes are unchanged
and the descriptor table differs only by the two installs and the two
erasures, in the plan's order. -/
theorem runSteps_planStageWire_distinct {w : World} {p : ProcState}
    {readFd writeFd : Fd} {rEntry wEntry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p)
    (hr : p.fds.get readFd = some rEntry) (hw : p.fds.get writeFd = some wEntry)
    (hr0 : readFd ≠ 0) (hr1 : readFd ≠ 1) (hw0 : writeFd ≠ 0) (hw1 : writeFd ≠ 1)
    (hrw : readFd ≠ writeFd) :
    ∃ after : World,
      runSteps w (planStageWire readFd writeFd) = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid
        { p with fds :=
            (AssocMap.erase
              (AssocMap.set (AssocMap.erase (AssocMap.set p.fds 0 ⟨rEntry.ofd, false⟩) readFd)
                1 ⟨wEntry.ofd, false⟩) writeFd) } ∧
      after.fdEntry 0 = some ⟨rEntry.ofd, false⟩ ∧
      after.fdEntry 1 = some ⟨wEntry.ofd, false⟩ ∧
      after.fdEntry readFd = none ∧
      after.fdEntry writeFd = none ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  have hr0' : (0 : Fd) ≠ readFd := Ne.symm hr0
  have hr1' : (1 : Fd) ≠ readFd := Ne.symm hr1
  have hw0' : (0 : Fd) ≠ writeFd := Ne.symm hw0
  have hw1' : (1 : Fd) ≠ writeFd := Ne.symm hw1
  have hrw' : writeFd ≠ readFd := Ne.symm hrw
  have h01 : (0 : Fd) ≠ 1 := by decide
  have h10 : (1 : Fd) ≠ 0 := by decide
  have hplan : planStageWire readFd writeFd =
      [.dup2 readFd 0, .close readFd, .dup2 writeFd 1, .close writeFd] :=
    planStageWire_distinct readFd writeFd hr0 hw1
  -- Install the read end on `0`.
  obtain ⟨w1, h1, _hfd1, hpid1, hprocs1, hof1, hin1⟩ :=
    runOp_dup2_replace hp hr hr0
  have hread_in_w1 : (p.fds.set 0 ⟨rEntry.ofd, false⟩).get readFd = some rEntry := by
    rw [AssocMap.get_set_ne _ _ hr0]; exact hr
  have hproc1 : w1.fs.procs.get w1.pid =
      some { p with fds := p.fds.set 0 ⟨rEntry.ofd, false⟩ } := by
    rw [hpid1, hprocs1]; exact AssocMap.get_set_eq _ _ _
  -- Close the original read end. The write end is still there: the
  -- install touched only `0`, and the write end is neither `0` nor `1`.
  have hne1 : w1.fdEntry readFd ≠ none := by simp [World.fdEntry, hproc1, hread_in_w1]
  obtain ⟨w2, h2, hpid2, hprocs2, _hfd2, hof2, hin2⟩ :=
    runOp_close_open hproc1 hread_in_w1
  have hpid2' : w2.pid = w.pid := hpid2.trans hpid1
  have hprocs2' : w2.fs.procs = w.fs.procs.set w.pid
      { p with fds := (AssocMap.erase (AssocMap.set p.fds 0 ⟨rEntry.ofd, false⟩) readFd) } := by
    rw [hpid1, hprocs1, AssocMap.set_set_same] at hprocs2; exact hprocs2
  have hof2' : w2.fs.openFiles = w.fs.openFiles := hof2.trans hof1
  have hin2' : w2.fs.inodes = w.fs.inodes := hin2.trans hin1
  have hwrite_in_w2 :
      (AssocMap.erase (AssocMap.set p.fds 0 ⟨rEntry.ofd, false⟩) readFd).get writeFd =
        some wEntry := by
    rw [AssocMap.get_erase_ne _ hrw', AssocMap.get_set_ne _ _ hw0]; exact hw
  have hproc2 : w2.fs.procs.get w2.pid =
      some { p with fds := (AssocMap.erase (AssocMap.set p.fds 0 ⟨rEntry.ofd, false⟩) readFd) } := by
    rw [hpid2', hprocs2']; exact AssocMap.get_set_eq _ _ _
  -- Install the write end on `1`.
  obtain ⟨w3, h3, _hfd3, hpid3, hprocs3, hof3, hin3⟩ :=
    runOp_dup2_replace hproc2 hwrite_in_w2 hw1
  have hpid3' : w3.pid = w.pid := hpid3.trans hpid2'
  have hprocs3' : w3.fs.procs = w.fs.procs.set w.pid
      { p with fds := (AssocMap.set
          (AssocMap.erase (AssocMap.set p.fds 0 ⟨rEntry.ofd, false⟩) readFd)
          1 ⟨wEntry.ofd, false⟩) } := by
    rw [hpid2', hprocs2', AssocMap.set_set_same] at hprocs3; exact hprocs3
  have hof3' : w3.fs.openFiles = w.fs.openFiles := hof3.trans hof2'
  have hin3' : w3.fs.inodes = w.fs.inodes := hin3.trans hin2'
  have hwrite_in_w3 :
      (AssocMap.set (AssocMap.erase (AssocMap.set p.fds 0 ⟨rEntry.ofd, false⟩) readFd)
        1 ⟨wEntry.ofd, false⟩).get writeFd = some wEntry := by
    rw [AssocMap.get_set_ne _ _ hw1]; exact hwrite_in_w2
  have hproc3 : w3.fs.procs.get w3.pid =
      some { p with fds := (AssocMap.set
          (AssocMap.erase (AssocMap.set p.fds 0 ⟨rEntry.ofd, false⟩) readFd)
          1 ⟨wEntry.ofd, false⟩) } := by
    rw [hpid3', hprocs3']; exact AssocMap.get_set_eq _ _ _
  -- Close the original write end.
  have hne3 : w3.fdEntry writeFd ≠ none := by simp [World.fdEntry, hproc3, hwrite_in_w3]
  obtain ⟨w4, h4, hpid4, hprocs4, _hfd4, hof4, hin4⟩ :=
    runOp_close_open hproc3 hwrite_in_w3
  have hpid4' : w4.pid = w.pid := hpid4.trans hpid3'
  have hprocs4' : w4.fs.procs = w.fs.procs.set w.pid
      { p with fds := (AssocMap.erase
          (AssocMap.set (AssocMap.erase (AssocMap.set p.fds 0 ⟨rEntry.ofd, false⟩) readFd)
            1 ⟨wEntry.ofd, false⟩) writeFd) } := by
    rw [hpid3', hprocs3', AssocMap.set_set_same] at hprocs4; exact hprocs4
  have hof4' : w4.fs.openFiles = w.fs.openFiles := hof4.trans hof3'
  have hin4' : w4.fs.inodes = w.fs.inodes := hin4.trans hin3'
  have hproc4 : w4.fs.procs.get w4.pid =
      some { p with fds := (AssocMap.erase
          (AssocMap.set (AssocMap.erase (AssocMap.set p.fds 0 ⟨rEntry.ofd, false⟩) readFd)
            1 ⟨wEntry.ofd, false⟩) writeFd) } := by
    rw [hpid4', hprocs4']; exact AssocMap.get_set_eq _ _ _
  have hstep1 : runStep w (.dup2 readFd 0) = (.ok (), w1) := h1
  have hstep2 : runStep w1 (.close readFd) = (.ok (), w2) := by
    simp [runStep, hne1, h2]
  have hstep3 : runStep w2 (.dup2 writeFd 1) = (.ok (), w3) := h3
  have hstep4 : runStep w3 (.close writeFd) = (.ok (), w4) := by
    simp [runStep, hne3, h4]
  have hexec : runSteps w (planStageWire readFd writeFd) = (.ok (), w4) := by
    rw [hplan, runSteps_ok_cons hstep1, runSteps_ok_cons hstep2,
      runSteps_ok_cons hstep3, runSteps_ok_cons hstep4]
    rfl
  refine ⟨w4, hexec, hpid4', hprocs4', ?_, ?_, ?_, ?_, hof4', hin4'⟩
  all_goals simp only [World.fdEntry, hproc4, Option.bind_some]
  · rw [AssocMap.get_erase_cases, ite_eq_right hw0', AssocMap.get_set_cases,
      ite_eq_right h01, AssocMap.get_erase_cases, ite_eq_right hr0',
      AssocMap.get_set_cases, ite_eq_left rfl]
  · rw [AssocMap.get_erase_cases, ite_eq_right hw1', AssocMap.get_set_cases,
      ite_eq_left rfl]
  · rw [AssocMap.get_erase_cases, ite_eq_right hrw, AssocMap.get_set_cases,
      ite_eq_right hr1, AssocMap.get_erase_cases, ite_eq_left rfl]
  · rw [AssocMap.get_erase_cases, ite_eq_left rfl]

/-- Running a pipeline stage's wiring plan when the read end already
is `0` and the write end is distinct from `1` succeeds. Descriptor
`1` holds the write end's open file description with a cleared
CLOEXEC bit and the original write end is closed; descriptor `0`
keeps the read end's original entry, CLOEXEC bit included. The
process id, open-file table and inodes are unchanged and the
descriptor table differs only by the one install and the one erasure. -/
theorem runSteps_planStageWire_read_self {w : World} {p : ProcState}
    {readFd writeFd : Fd} {rEntry wEntry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p)
    (hr : p.fds.get readFd = some rEntry) (hw : p.fds.get writeFd = some wEntry)
    (hr0 : readFd = 0) (hw1 : writeFd ≠ 1) (hrw : readFd ≠ writeFd) :
    ∃ after : World,
      runSteps w (planStageWire readFd writeFd) = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid
        { p with fds := AssocMap.erase (p.fds.set 1 ⟨wEntry.ofd, false⟩) writeFd } ∧
      after.fdEntry 0 = some rEntry ∧
      after.fdEntry 1 = some ⟨wEntry.ofd, false⟩ ∧
      after.fdEntry writeFd = none ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  have hw1' : (1 : Fd) ≠ writeFd := Ne.symm hw1
  have h01 : (0 : Fd) ≠ 1 := by decide
  have h10 : (1 : Fd) ≠ 0 := by decide
  have hplan : planStageWire readFd writeFd =
      [.dup2 writeFd 1, .close writeFd] :=
    planStageWire_read_self readFd writeFd hr0 hw1
  -- Install the write end on `1`. Descriptor `0` is untouched: it is
  -- not the write end's target, and the install touches only `1`.
  obtain ⟨w1, h1, _hfd1, hpid1, hprocs1, hof1, hin1⟩ :=
    runOp_dup2_replace hp hw hw1
  have hproc1 : w1.fs.procs.get w1.pid =
      some { p with fds := p.fds.set 1 ⟨wEntry.ofd, false⟩ } := by
    rw [hpid1, hprocs1]; exact AssocMap.get_set_eq _ _ _
  have hread_in_w1 : (p.fds.set 1 ⟨wEntry.ofd, false⟩).get 0 = some rEntry := by
    rw [hr0] at hr
    rw [AssocMap.get_set_ne _ _ h01]; exact hr
  have hwrite_in_w1 :
      (p.fds.set 1 ⟨wEntry.ofd, false⟩).get writeFd = some wEntry := by
    rw [AssocMap.get_set_ne _ _ hw1]; exact hw
  -- Close the original write end. The read end still sits on `0`:
  -- the install touched only `1`, and the write end is not `1`.
  have hne1 : w1.fdEntry writeFd ≠ none := by simp [World.fdEntry, hproc1, hwrite_in_w1]
  obtain ⟨w2, h2, hpid2, hprocs2, _hfd2, hof2, hin2⟩ :=
    runOp_close_open hproc1 hwrite_in_w1
  have hpid2' : w2.pid = w.pid := hpid2.trans hpid1
  have hprocs2' : w2.fs.procs = w.fs.procs.set w.pid
      { p with fds := AssocMap.erase (p.fds.set 1 ⟨wEntry.ofd, false⟩) writeFd } := by
    rw [hpid1, hprocs1, AssocMap.set_set_same] at hprocs2; exact hprocs2
  have hof2' : w2.fs.openFiles = w.fs.openFiles := hof2.trans hof1
  have hin2' : w2.fs.inodes = w.fs.inodes := hin2.trans hin1
  have hproc2 : w2.fs.procs.get w2.pid =
      some { p with fds := AssocMap.erase (p.fds.set 1 ⟨wEntry.ofd, false⟩) writeFd } := by
    rw [hpid2', hprocs2']; exact AssocMap.get_set_eq _ _ _
  have hstep1 : runStep w (.dup2 writeFd 1) = (.ok (), w1) := h1
  have hstep2 : runStep w1 (.close writeFd) = (.ok (), w2) := by
    simp [runStep, hne1, h2]
  have hexec : runSteps w (planStageWire readFd writeFd) = (.ok (), w2) := by
    rw [hplan, runSteps_ok_cons hstep1, runSteps_ok_cons hstep2]
    rfl
  refine ⟨w2, hexec, hpid2', hprocs2', ?_, ?_, ?_, hof2', hin2'⟩
  all_goals simp only [World.fdEntry, hproc2, Option.bind_some]
  · rw [hr0] at hr hrw
    rw [AssocMap.get_erase_ne _ hrw, AssocMap.get_set_ne _ _ h01]
    exact hr
  · rw [AssocMap.get_erase_ne _ hw1', AssocMap.get_set_cases, ite_eq_left rfl]
  · rw [AssocMap.get_erase_eq]

/-- Running a pipeline stage's wiring plan when the write end already
is `1` and the read end is distinct from `0` succeeds. Descriptor `0`
holds the read end's open file description with a cleared CLOEXEC
bit and the original read end is closed; descriptor `1` keeps the
write end's original entry, CLOEXEC bit included. The process id,
open-file table and inodes are unchanged and the descriptor table
differs only by the one install and the one erasure. -/
theorem runSteps_planStageWire_write_self {w : World} {p : ProcState}
    {readFd writeFd : Fd} {rEntry wEntry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p)
    (hr : p.fds.get readFd = some rEntry) (hw : p.fds.get writeFd = some wEntry)
    (hr0 : readFd ≠ 0) (hw1 : writeFd = 1) (hrw : readFd ≠ writeFd) :
    ∃ after : World,
      runSteps w (planStageWire readFd writeFd) = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid
        { p with fds := AssocMap.erase (p.fds.set 0 ⟨rEntry.ofd, false⟩) readFd } ∧
      after.fdEntry 0 = some ⟨rEntry.ofd, false⟩ ∧
      after.fdEntry 1 = some wEntry ∧
      after.fdEntry readFd = none ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  have hr0' : (0 : Fd) ≠ readFd := Ne.symm hr0
  have h01 : (0 : Fd) ≠ 1 := by decide
  have h10 : (1 : Fd) ≠ 0 := by decide
  have hplan : planStageWire readFd writeFd =
      [.dup2 readFd 0, .close readFd] :=
    planStageWire_write_self readFd writeFd hr0 hw1
  -- Install the read end on `0`. Descriptor `1` is untouched: it is
  -- not the read end's target, and the install touches only `0`.
  obtain ⟨w1, h1, _hfd1, hpid1, hprocs1, hof1, hin1⟩ :=
    runOp_dup2_replace hp hr hr0
  have hproc1 : w1.fs.procs.get w1.pid =
      some { p with fds := p.fds.set 0 ⟨rEntry.ofd, false⟩ } := by
    rw [hpid1, hprocs1]; exact AssocMap.get_set_eq _ _ _
  have hwrite_in_w1 : (p.fds.set 0 ⟨rEntry.ofd, false⟩).get 1 = some wEntry := by
    rw [hw1] at hw
    rw [AssocMap.get_set_ne _ _ h10]; exact hw
  have hread_in_w1 :
      (p.fds.set 0 ⟨rEntry.ofd, false⟩).get readFd = some rEntry := by
    rw [AssocMap.get_set_ne _ _ hr0]; exact hr
  -- Close the original read end. The write end still sits on `1`:
  -- the install touched only `0`, and the read end is not `0`.
  have hne1 : w1.fdEntry readFd ≠ none := by simp [World.fdEntry, hproc1, hread_in_w1]
  obtain ⟨w2, h2, hpid2, hprocs2, _hfd2, hof2, hin2⟩ :=
    runOp_close_open hproc1 hread_in_w1
  have hpid2' : w2.pid = w.pid := hpid2.trans hpid1
  have hprocs2' : w2.fs.procs = w.fs.procs.set w.pid
      { p with fds := AssocMap.erase (p.fds.set 0 ⟨rEntry.ofd, false⟩) readFd } := by
    rw [hpid1, hprocs1, AssocMap.set_set_same] at hprocs2; exact hprocs2
  have hof2' : w2.fs.openFiles = w.fs.openFiles := hof2.trans hof1
  have hin2' : w2.fs.inodes = w.fs.inodes := hin2.trans hin1
  have hproc2 : w2.fs.procs.get w2.pid =
      some { p with fds := AssocMap.erase (p.fds.set 0 ⟨rEntry.ofd, false⟩) readFd } := by
    rw [hpid2', hprocs2']; exact AssocMap.get_set_eq _ _ _
  have hstep1 : runStep w (.dup2 readFd 0) = (.ok (), w1) := h1
  have hstep2 : runStep w1 (.close readFd) = (.ok (), w2) := by
    simp [runStep, hne1, h2]
  have hexec : runSteps w (planStageWire readFd writeFd) = (.ok (), w2) := by
    rw [hplan, runSteps_ok_cons hstep1, runSteps_ok_cons hstep2]
    rfl
  refine ⟨w2, hexec, hpid2', hprocs2', ?_, ?_, ?_, hof2', hin2'⟩
  all_goals simp only [World.fdEntry, hproc2, Option.bind_some]
  · rw [AssocMap.get_erase_ne _ hr0', AssocMap.get_set_cases, ite_eq_left rfl]
  · rw [hw1] at hw hrw
    rw [AssocMap.get_erase_ne _ (Ne.symm hrw), AssocMap.get_set_ne _ _ h10]
    exact hw
  · rw [AssocMap.get_erase_eq]

end BashLean.Semantics
