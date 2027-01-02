import BashLean.Semantics.RedirectionExecution
import BashLean.OS.PipeInstall

/-!
# Execution-level facts for pipeline stage wiring

`runSteps_planStageWire` covers every pair of distinct open sources
where the write source is different from 0. A read source on 1 is
safe because it is moved first. A write source on 0
would be overwritten. `wire_two_pipes` derives the required ordering
from the allocation policy and identifies the resulting endpoints of
a middle stage.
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

-- A read end on 1 is copied to 0 and closed before the write end
-- takes its place. Only the final absence of that number needs r ≠ 1.
private theorem runSteps_planStageWire_move_both {w : World} {p : ProcState}
    {readFd writeFd : Fd} {rEntry wEntry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p)
    (hr : p.fds.get readFd = some rEntry) (hw : p.fds.get writeFd = some wEntry)
    (hr0 : readFd ≠ 0) (hw0 : writeFd ≠ 0) (hw1 : writeFd ≠ 1)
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
      (readFd ≠ 1 → after.fdEntry readFd = none) ∧
      after.fdEntry writeFd = none ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  have hr0' : (0 : Fd) ≠ readFd := Ne.symm hr0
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
  · intro hr1
    rw [AssocMap.get_erase_cases, ite_eq_right hrw, AssocMap.get_set_cases,
      ite_eq_right hr1, AssocMap.get_erase_cases, ite_eq_left rfl]
  · rw [AssocMap.get_erase_cases, ite_eq_left rfl]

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
  obtain ⟨after, h, pid, procs, input, output, closeR, closeW, files, inodes⟩ :=
    runSteps_planStageWire_move_both hp hr hw hr0 hw0 hw1 hrw
  exact ⟨after, h, pid, procs, input, output, closeR hr1, closeW, files, inodes⟩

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

private theorem runOp_pipes (w : World) (op : PosixOp) (h : w.pipeOp? op = none) :
    (runOp w op).2.pipes = w.pipes := by
  change (w.syscall op).2.pipes = w.pipes
  simp only [World.syscall, h]
  split
  · rfl
  · unfold World.linux
    split <;> rfl

private theorem runSteps_pipes (w : World) (steps : List RedirStep)
    (h : ∀ s ∈ steps, ∀ v : World, (runStep v s).2.pipes = v.pipes) :
    (runSteps w steps).2.pipes = w.pipes := by
  induction steps generalizing w with
  | nil => rfl
  | cons s ss ih =>
    rw [runSteps_cons]
    have eq := h s (by simp) w
    cases e : runStep w s with
    | mk r v =>
      rw [e] at eq
      cases r with
      | ok => exact (ih v (fun t ht => h t (List.mem_cons_of_mem _ ht))).trans eq
      | _ => exact eq

/-- Wiring never consumes bytes from either pipe, even if a step fails. -/
theorem planStageWire_pipes (w : World) (r f : Fd) :
    (runSteps w (planStageWire r f)).2.pipes = w.pipes := by
  apply runSteps_pipes
  intro s hs v
  cases s with
  | «open» =>
    unfold planStageWire at hs
    split at hs <;> split at hs <;> simp at hs
  | dup2 src dst => exact runOp_pipes v (.dup2 src dst) rfl
  | close fd =>
    simp only [runStep]
    split
    · rfl
    · exact runOp_pipes v (.close fd) rfl

/-- State after a stage installs its input and output. Moving an end
clears CLOEXEC. An end already at its target retains its own flags. -/
structure StageWired (w after : World) (r f : Fd) (input output : FdEntry) : Prop where
  run : runSteps w (planStageWire r f) = (.ok (), after)
  pid : after.pid = w.pid
  stdin : after.fdEntry 0 = some (if r = 0 then input else ⟨input.ofd, false⟩)
  stdout : after.fdEntry 1 = some (if f = 1 then output else ⟨output.ofd, false⟩)
  higher : ∀ k : Fd, 1 < k →
    after.fdEntry k = if k = r ∨ k = f then none else w.fdEntry k
  files : after.fs.openFiles = w.fs.openFiles
  inodes : after.fs.inodes = w.fs.inodes
  pipes : after.pipes = w.pipes

/-- The read end can be on 1 because it is moved first. A write
source on 0 could be overwritten before its turn. -/
theorem runSteps_planStageWire {w : World} {r f : Fd} {input output : FdEntry}
    (hr : w.fdEntry r = some input) (hf : w.fdEntry f = some output)
    (ne : r ≠ f) (safe : f ≠ 0) :
    ∃ after, StageWired w after r f input output := by
  have pipes (after : World) (h : runSteps w (planStageWire r f) = (.ok (), after)) :
      after.pipes = w.pipes := by
    have h' := planStageWire_pipes w r f
    rw [h] at h'
    exact h'
  cases hp : w.fs.procs.get w.pid with
  | none => simp [World.fdEntry, hp] at hr
  | some p =>
    simp only [World.fdEntry, hp, Option.bind_some] at hr hf
    by_cases r0 : r = 0 <;> by_cases f1 : f = 1
    · subst r f
      refine ⟨w, by rw [planStageWire_self 0 1 rfl rfl]; rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · simp [World.fdEntry, hp, hr]
      · simp [World.fdEntry, hp, hf]
      · intro k hk
        simp [Nat.ne_of_gt hk, Nat.ne_of_gt (Nat.zero_lt_of_lt hk)]
    · obtain ⟨v, run, pid, table, a, b, _, files, ino⟩ :=
        runSteps_planStageWire_read_self hp hr hf r0 f1 ne
      refine ⟨v, run, pid, by simpa [r0] using a, by simpa [f1] using b, ?_,
        files, ino, pipes v run⟩
      intro k hk
      simp [World.fdEntry, pid, table, hp, AssocMap.get_erase_cases, AssocMap.get_set_cases,
        r0, Nat.ne_of_gt hk, Nat.ne_of_gt (Nat.zero_lt_of_lt hk)]
    · obtain ⟨v, run, pid, table, a, b, _, files, ino⟩ :=
        runSteps_planStageWire_write_self hp hr hf r0 f1 ne
      refine ⟨v, run, pid, by simpa [r0] using a, by simpa [f1] using b, ?_,
        files, ino, pipes v run⟩
      intro k hk
      simp [World.fdEntry, pid, table, hp, AssocMap.get_erase_cases, AssocMap.get_set_cases,
        f1, Nat.ne_of_gt hk, Nat.ne_of_gt (Nat.zero_lt_of_lt hk)]
    · obtain ⟨v, run, pid, table, a, b, _, _, files, ino⟩ :=
        runSteps_planStageWire_move_both hp hr hf r0 safe f1 ne
      refine ⟨v, run, pid, by simpa [r0] using a, by simpa [f1] using b, ?_,
        files, ino, pipes v run⟩
      intro k hk
      simp only [World.fdEntry, pid, table, hp, AssocMap.get_set_eq, Option.bind_some,
        AssocMap.get_erase_cases, AssocMap.get_set_cases, ite_eq_right (Nat.ne_of_gt hk),
        ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))]
      by_cases eq : k = f <;> simp [eq]

/-- Supply a middle stage from two consecutive pipe requests. The first
pipe feeds stdin and the second receives stdout. The other two ends
still need to be managed by the caller. -/
theorem wire_two_pipes {w a b : World} {r u v f : Fd} {c₁ n₁ c₂ n₂ : Bool}
    {e₁ e₂ : List Event}
    (h₁ : OS.step w (.pipe c₁ n₁) (.ok (r, u)) e₁ a)
    (h₂ : OS.step a (.pipe c₂ n₂) (.ok (v, f)) e₂ b) :
    r < u ∧ u < v ∧ v < f ∧
    ∃ after, StageWired b after r f ⟨w.fs.nextOfd, c₁⟩ ⟨w.fs.nextOfd + 3, c₂⟩ ∧
      after.pipes.get w.fs.nextIno = some ⟨w.fs.nextOfd, w.fs.nextOfd + 1, []⟩ ∧
      after.pipes.get (w.fs.nextIno + 1) =
        some ⟨w.fs.nextOfd + 2, w.fs.nextOfd + 3, []⟩ ∧
      after.fs.openFiles.get w.fs.nextOfd =
        some { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false,
               append := false, nonblock := n₁ } ∧
      after.fs.openFiles.get (w.fs.nextOfd + 3) =
        some { ino := w.fs.nextIno + 1, offset := 0, canRead := false, canWrite := true,
               append := false, nonblock := n₂ } := by
  obtain ⟨_, x⟩ := OS.pipe_allocation h₁
  obtain ⟨_, y⟩ := OS.pipe_allocation h₂
  have uv := x.before_next y
  have rf := Nat.lt_trans x.ordered (Nat.lt_trans uv y.ordered)
  have read : a.fdEntry r = some ⟨w.fs.nextOfd, c₁⟩ := by
    rw [x.fdEntry, ite_eq_right (Nat.ne_of_lt x.ordered), ite_eq_left rfl]
  have write : b.fdEntry f = some ⟨w.fs.nextOfd + 3, c₂⟩ := by
    rw [y.fdEntry, ite_eq_left rfl, x.ofd]
  obtain ⟨after, wired⟩ := runSteps_planStageWire (y.keep_fd read) write
    (Nat.ne_of_lt rf) (Nat.ne_of_gt (Nat.zero_lt_of_lt rf))
  refine ⟨x.ordered, uv, y.ordered, after, wired, ?_, ?_, ?_, ?_⟩
  · have ne : w.fs.nextIno ≠ a.fs.nextIno := by
      rw [x.ino]
      exact Nat.ne_of_lt (Nat.lt_succ_self _)
    rw [wired.pipes, y.keep_pipe ne, x.pipes, AssocMap.get_set_eq]
  · rw [wired.pipes, y.pipes, x.ino, x.ofd, AssocMap.get_set_eq]
  · rw [wired.files, y.files, x.files, x.ofd]
    have ne₁ : w.fs.nextOfd ≠ w.fs.nextOfd + 1 := by omega
    have ne₂ : w.fs.nextOfd ≠ w.fs.nextOfd + 2 := by omega
    have ne₃ : w.fs.nextOfd ≠ w.fs.nextOfd + 3 := by omega
    rw [AssocMap.get_set_ne _ _ ne₃, AssocMap.get_set_ne _ _ ne₂,
      AssocMap.get_set_ne _ _ ne₁, AssocMap.get_set_eq]
  · rw [wired.files, y.files, x.ofd, x.ino, AssocMap.get_set_eq]

end BashLean.Semantics
