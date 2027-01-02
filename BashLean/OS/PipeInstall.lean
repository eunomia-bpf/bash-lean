import BashLean.OS.Refinement

/-! # Execution-level facts for `World.makePipe`

`World.makePipe_allocation` gives exact table updates and describes
the two lowest free slots in the calling process. The first allocation
reserves the read descriptor before the second search. The OS step
and the existing `World.makePipe_eq` interface both use these facts.
A missing caller fails with EBADF and leaves the world unchanged. -/

namespace BashLean.OS

open PosixFS

/-- The state and descriptor that `attachEnd` returns, unfolded once. -/
theorem attachEnd_eq {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    attachEnd s pid p ofd clo =
      (({ ({ s with openFiles := s.openFiles.set s.nextOfd ofd, nextOfd := s.nextOfd + 1 }.setProc pid { p with fds := p.fds.set (lowestFreeFdFrom p.fds 0 (p.fds.length + 1)) ⟨s.nextOfd, clo⟩ }) with nextFd := max s.nextFd (lowestFreeFdFrom p.fds 0 (p.fds.length + 1) + 1) }), lowestFreeFdFrom p.fds 0 (p.fds.length + 1)) := rfl

/-- The open-file table that `attachEnd` returns. -/
theorem attachEnd_openFiles_eq {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    (attachEnd s pid p ofd clo).1.openFiles = s.openFiles.set s.nextOfd ofd := by
  rw [attachEnd_eq]
  rfl

/-- The fresh open-file description is present in the state that
`attachEnd` returns, at the id that was `nextOfd` before the call. -/
theorem attachEnd_openFiles {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    (attachEnd s pid p ofd clo).1.openFiles.get s.nextOfd = some ofd := by
  rw [attachEnd_openFiles_eq]
  exact AssocMap.get_set_eq _ _ _

/-- The descriptor `attachEnd` returns names the fresh description in
the calling process's table of the returned state. -/
theorem attachEnd_fdEntry {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    (attachEnd s pid p ofd clo).1.procs.get pid =
      some { p with fds := p.fds.set (attachEnd s pid p ofd clo).2 ⟨s.nextOfd, clo⟩ } := by
  rw [attachEnd_eq]
  simp [FSState.setProc]

/-- The descriptor `attachEnd` returns was free in the process's table
before the call. -/
theorem attachEnd_fd_free {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    p.fds.get (attachEnd s pid p ofd clo).2 = none := by
  rw [attachEnd_eq]
  have h := lowestFreeFdFrom_none p.fds 0 (p.fds.length + 1)
    (by have hle : (p.fds.filter (fun q : Fd × FdEntry => decide (0 ≤ q.1))).length
          ≤ p.fds.length := List.length_filter_le _ _
        omega)
  simpa using h

/-- `attachEnd` leaves the inode table, locks and clock untouched. -/
theorem attachEnd_inodes {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    (attachEnd s pid p ofd clo).1.inodes = s.inodes := by
  rw [attachEnd_eq]; rfl

theorem attachEnd_locks {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    (attachEnd s pid p ofd clo).1.locks = s.locks := by
  rw [attachEnd_eq]; rfl

theorem attachEnd_clock {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    (attachEnd s pid p ofd clo).1.clock = s.clock := by
  rw [attachEnd_eq]; rfl

theorem attachEnd_nextIno {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    (attachEnd s pid p ofd clo).1.nextIno = s.nextIno := by
  rw [attachEnd_eq]; rfl

theorem attachEnd_nextOfd {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    (attachEnd s pid p ofd clo).1.nextOfd = s.nextOfd + 1 := by
  rw [attachEnd_eq]; rfl

theorem attachEnd_nextFd {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} :
    (attachEnd s pid p ofd clo).1.nextFd =
      max s.nextFd ((attachEnd s pid p ofd clo).2 + 1) := by
  rw [attachEnd_eq]

/-- `attachEnd` rewrites only the calling process's entry in the
process table. -/
theorem attachEnd_procs_ne {s : FSState} {pid : Pid} {p : ProcState}
    {ofd : OpenFileDesc} {clo : Bool} {pid' : Pid} (hne : pid' ≠ pid) :
    (attachEnd s pid p ofd clo).1.procs.get pid' = s.procs.get pid' := by
  rw [attachEnd_eq]
  show ((s.setProc pid _).procs.get pid') = s.procs.get pid'
  unfold FSState.setProc
  exact AssocMap.get_set_ne _ _ hne

/-- A missing calling process fails with `.error .EBADF` and leaves
the world unchanged. -/
theorem World.makePipe_missing {w : World} (clo nb : Bool)
    (h : w.fs.procs.get w.pid = none) :
    w.makePipe clo nb = (.error .EBADF, w) := by
  unfold World.makePipe
  rw [h]

/-- The `some`-process branch of `makePipe`, with the two `attachEnd`
calls exposed. -/
theorem World.makePipe_some {w : World} {p : ProcState} (clo nb : Bool)
    (hp : w.fs.procs.get w.pid = some p) :
    w.makePipe clo nb =
      match attachEnd (anonymousInode w.fs p) w.pid p
          { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb } clo with
      | (s, r) => match s.procs.get w.pid with
        | none => (.error .EBADF, w)
        | some q =>
          let (t, f) := attachEnd s w.pid q
              { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb } clo
          (.ok (r, f), { w with fs := t, pipes := w.pipes.set w.fs.nextIno { reader := w.fs.nextOfd, writer := s.nextOfd, buffer := [] } }) := by
  unfold World.makePipe
  rw [hp]
  rfl

/-- The search cannot pass an available descriptor, even with a short fuel bound. -/
theorem lowestFreeFdFrom_le_free {fds : AssocMap Fd FdEntry} {start k : Fd}
    (fuel : Nat) (lo : start ≤ k) (free : fds.get k = none) :
    lowestFreeFdFrom fds start fuel ≤ k := by
  induction fuel generalizing start with
  | zero => exact lo
  | succ n ih =>
    rw [lowestFreeFdFrom]
    split
    · exact lo
    · rename_i used
      have h : start ≠ k := by
        intro e
        simp [e, free] at used
      exact ih (Nat.lt_of_le_of_ne lo h)

/-- Exact changes to the caller and the pipe table. Both slots were
free in the original table and are the two least such descriptors.
The key at `nextIno` is overwritten even in a world with stale counters. -/
structure PipeAllocation (w after : World) (p : ProcState) (r f : Fd) (clo nb : Bool) : Prop where
  caller : w.fs.procs.get w.pid = some p
  pid : after.pid = w.pid
  procs : after.fs.procs = w.fs.procs.set w.pid
    { p with fds := (p.fds.set r ⟨w.fs.nextOfd, clo⟩).set f ⟨w.fs.nextOfd + 1, clo⟩ }
  pipes : after.pipes = w.pipes.set w.fs.nextIno ⟨w.fs.nextOfd, w.fs.nextOfd + 1, []⟩
  files : after.fs.openFiles =
    AssocMap.set (w.fs.openFiles.set w.fs.nextOfd
      { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false,
        append := false, nonblock := nb }) (w.fs.nextOfd + 1)
      { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true,
        append := false, nonblock := nb }
  ino : after.fs.nextIno = w.fs.nextIno + 1
  ofd : after.fs.nextOfd = w.fs.nextOfd + 2
  readFree : p.fds.get r = none
  writeFree : p.fds.get f = none
  readMin : ∀ k, p.fds.get k = none → r ≤ k
  writeMin : ∀ k, p.fds.get k = none → k ≠ r → f ≤ k
  ordered : r < f

private theorem second_slot (fds : AssocMap Fd FdEntry) (e : FdEntry) :
    let r := lowestFreeFdFrom fds 0 (fds.length + 1)
    let d := fds.set r e
    let f := lowestFreeFdFrom d 0 (d.length + 1)
    fds.get f = none ∧ r < f := by
  intro r d f
  have free : d.get f = none := by
    have len := List.length_filter_le (fun q : Fd × FdEntry => decide (0 ≤ q.1)) d
    simpa using lowestFreeFdFrom_none d 0 (d.length + 1) (by omega)
  have ne : f ≠ r := by
    intro h
    simp [h, d] at free
  unfold d at free
  rw [AssocMap.get_set_ne _ _ ne] at free
  exact ⟨free, Nat.lt_of_le_of_ne (lowestFreeFdFrom_le_free _ (Nat.zero_le _) free) ne.symm⟩

/-- Recover both lowest free slots and the exact updates from a successful call. -/
theorem World.makePipe_allocation {w after : World} {p : ProcState} {r f : Fd} {clo nb : Bool}
    (hp : w.fs.procs.get w.pid = some p)
    (h : w.makePipe clo nb = (.ok (r, f), after)) :
    PipeAllocation w after p r f clo nb := by
  simp only [World.makePipe, hp, attachEnd_fdEntry] at h
  cases h
  refine ⟨hp, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact AssocMap.set_set_same _ _ _ _
  · exact attachEnd_fd_free
  · exact (second_slot p.fds ⟨w.fs.nextOfd, clo⟩).1
  · intro k free
    exact lowestFreeFdFrom_le_free _ (Nat.zero_le _) free
  · intro k free ne
    apply lowestFreeFdFrom_le_free _ (Nat.zero_le _)
    rw [AssocMap.get_set_ne _ _ ne]
    exact free
  · exact (second_slot p.fds ⟨w.fs.nextOfd, clo⟩).2

/-- A successful pipe step supplies the caller and the allocation facts
directly. No assumption about the initial standard descriptors is needed. -/
theorem OS.pipe_allocation {w after : World} {r f : Fd} {clo nb : Bool} {events : List Event}
    (h : OS.step w (.pipe clo nb) (.ok (r, f)) events after) :
    ∃ p, PipeAllocation w after p r f clo nb := by
  have ha : w.makePipe clo nb = (.ok (r, f), after) :=
    congrArg (fun t : Result (Fd × Fd) × List Event × World => (t.1, t.2.2)) h
  cases hp : w.fs.procs.get w.pid with
  | none => rw [World.makePipe_missing clo nb hp] at ha; cases ha
  | some p => exact ⟨p, World.makePipe_allocation hp ha⟩

namespace PipeAllocation

variable {w after : World} {p : ProcState} {r f : Fd} {clo nb : Bool}

/-- Pointwise view of the caller's new table. -/
theorem fdEntry (a : PipeAllocation w after p r f clo nb) (k : Fd) :
    after.fdEntry k =
      if k = f then some ⟨w.fs.nextOfd + 1, clo⟩
      else if k = r then some ⟨w.fs.nextOfd, clo⟩
      else w.fdEntry k := by
  simp only [World.fdEntry, a.pid, a.procs, AssocMap.get_set_eq, a.caller, Option.bind_some,
    AssocMap.get_set_cases]

theorem keep_fd (a : PipeAllocation w after p r f clo nb) {k : Fd} {e : FdEntry}
    (h : w.fdEntry k = some e) : after.fdEntry k = some e := by
  have used : p.fds.get k = some e := by simpa [World.fdEntry, a.caller] using h
  have hr : k ≠ r := by rintro rfl; rw [a.readFree] at used; contradiction
  have hf : k ≠ f := by rintro rfl; rw [a.writeFree] at used; contradiction
  rw [a.fdEntry, ite_eq_right hf, ite_eq_right hr, h]

theorem keep_pipe (a : PipeAllocation w after p r f clo nb) {i : InodeId}
    (h : i ≠ w.fs.nextIno) : after.pipes.get i = w.pipes.get i := by
  rw [a.pipes, AssocMap.get_set_ne _ _ h]

/-- Two consecutive allocations have their
four descriptor numbers in strictly increasing order. -/
theorem before_next {next : World} {q : ProcState} {s t : Fd} {clo' nb' : Bool}
    (a : PipeAllocation w after p r f clo nb) (b : PipeAllocation after next q s t clo' nb') :
    f < s := by
  have free : after.fdEntry s = none := by
    simp [World.fdEntry, b.caller, b.readFree]
  rw [a.fdEntry] at free
  split at free
  · contradiction
  · rename_i nf
    split at free
    · contradiction
    · rename_i nr
      have h : p.fds.get s = none := by simpa [World.fdEntry, a.caller] using free
      exact Nat.lt_of_le_of_ne (a.writeMin s h nr) (Ne.symm nf)

end PipeAllocation

/-- The original projections for a successful `makePipe`. For the full
process and pipe tables and the two lowest free descriptor numbers,
use `World.makePipe_allocation`. The updates use the current counters
even if the corresponding keys are already occupied. -/
theorem World.makePipe_eq {w : World} {p : ProcState} (clo nb : Bool)
    (hp : w.fs.procs.get w.pid = some p) :
    ∃ (after : World) (readFd writeFd : Fd),
      w.makePipe clo nb = (.ok (readFd, writeFd), after) ∧
      readFd ≠ writeFd ∧
      after.pid = w.pid ∧ after.inactive = w.inactive ∧
      after.toProcessImage = w.toProcessImage ∧
      after.defaultPath = w.defaultPath ∧
      after.pipes.get w.fs.nextIno =
        some { reader := w.fs.nextOfd, writer := w.fs.nextOfd + 1, buffer := [] } ∧
      after.fs.nextIno = w.fs.nextIno + 1 ∧
      after.fs.nextOfd = w.fs.nextOfd + 2 ∧
      after.fs.inodes = w.fs.inodes.set w.fs.nextIno
        { kind := .file, mode := 0o600, uid := p.uid, gid := p.gid, data := .file [] } ∧
      after.fs.openFiles =
        AssocMap.set (AssocMap.set w.fs.openFiles w.fs.nextOfd
          { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb })
          (w.fs.nextOfd + 1)
          { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb } ∧
      after.fdEntry readFd = some ⟨w.fs.nextOfd, clo⟩ ∧
      after.fdEntry writeFd = some ⟨w.fs.nextOfd + 1, clo⟩ ∧
      after.fs.locks = w.fs.locks ∧ after.fs.clock = w.fs.clock ∧
      after.fs.nextFd =
        max (max w.fs.nextFd (readFd + 1)) (writeFd + 1) ∧
      ∀ pid' : Pid, pid' ≠ w.pid →
        after.fs.procs.get pid' = w.fs.procs.get pid' := by
  have ok : ∃ a r f, w.makePipe clo nb = (.ok (r, f), a) := by
    simp only [World.makePipe, hp, attachEnd_fdEntry]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨a, r, f, h⟩ := ok
  have layout := World.makePipe_allocation hp h
  have ne := Nat.ne_of_lt layout.ordered
  refine ⟨a, r, f, h, ne, layout.pid, ?_, ?_, ?_, by rw [layout.pipes, AssocMap.get_set_eq],
    layout.ino, layout.ofd, ?_, layout.files,
    by rw [layout.fdEntry, ite_eq_right ne, ite_eq_left rfl],
    by rw [layout.fdEntry, ite_eq_left rfl], ?_, ?_, ?_,
    fun pid' hne => by rw [layout.procs, AssocMap.get_set_ne _ _ hne]⟩
  all_goals
    simp only [World.makePipe, hp, attachEnd_fdEntry] at h
    cases h
    rfl

end BashLean.OS
