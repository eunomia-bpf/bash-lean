import BashLean.OS.Refinement

/-! # Execution-level facts for `World.makePipe`

`World.makePipe` was consumed as a black box: `deliverBody` and the
pipeline stage wiring take its returned descriptors on trust. This
module states what a successful `makePipe` leaves behind, generically
over worlds and flags, from the single premise that the calling
process is present. The two returned descriptors are distinct; each
names the new inode with the requested `cloexec` bit; the open-file
table holds the read-only description at the pipe's `reader` id and
the write-only description at its `writer` id, both at offset 0 on
the new inode with the requested `nonblock` flag; the pipe entry is
empty and its two ids are distinct; and the world is unchanged apart
from the `fs` fields that the two fresh entries and the two
allocations touch. A missing calling process fails with
`.error .EBADF` and leaves the world unchanged.

The proof is a direct unfolding of `makePipe` and `attachEnd`. The
second `attachEnd` looks the process up again in the state left by
the first: the first allocation installs a descriptor entry, so the
second lookup returns the updated process, and the fresh write
descriptor is the lowest free descriptor of that updated table. The
distinctness of the two descriptors follows from that: the read
descriptor was free in the original table, hence is occupied in the
updated table, so the lowest-free search for the write end cannot
return it. -/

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

/-- A successful `makePipe`, unpacked. The two returned descriptors
are distinct; the new pipe entry is empty with distinct ids; the new
inode, the two descriptions and the two descriptor bindings are as
specified; the `fs` table fields other than the two fresh entries and
the two allocations are untouched, and the rest of the world is
unchanged. -/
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
  rw [World.makePipe_some clo nb hp]
  obtain ⟨s₁, readFd, hs₁⟩ : ∃ s₁ readFd,
      attachEnd (anonymousInode w.fs p) w.pid p
        { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false,
          append := false, nonblock := nb } clo = (s₁, readFd) :=
    ⟨_, _, rfl⟩
  have e1 : (attachEnd (anonymousInode w.fs p) w.pid p
        { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false,
          append := false, nonblock := nb } clo).1 = s₁ :=
    congrArg Prod.fst hs₁
  have e2 : (attachEnd (anonymousInode w.fs p) w.pid p
        { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false,
          append := false, nonblock := nb } clo).2 = readFd :=
    congrArg Prod.snd hs₁
  rw [hs₁]
  have hq0 := attachEnd_fdEntry (s := anonymousInode w.fs p) (pid := w.pid)
    (p := p)
    (ofd := { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }) (clo := clo)
  rw [e1, e2] at hq0
  simp only [hq0]
  obtain ⟨t, writeFd, ht⟩ : ∃ t writeFd,
      attachEnd s₁ w.pid
        { p with fds := p.fds.set readFd ⟨w.fs.nextOfd, clo⟩ }
        { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true,
          append := false, nonblock := nb } clo
        = (t, writeFd) := ⟨_, _, rfl⟩
  have f1 : (attachEnd s₁ w.pid
      { p with fds := p.fds.set readFd ⟨w.fs.nextOfd, clo⟩ }
      { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true,
        append := false, nonblock := nb } clo).1 = t :=
    congrArg Prod.fst ht
  have f2 : (attachEnd s₁ w.pid
      { p with fds := p.fds.set readFd ⟨w.fs.nextOfd, clo⟩ }
      { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true,
        append := false, nonblock := nb } clo).2
      = writeFd := congrArg Prod.snd ht
  have hanon : (anonymousInode w.fs p).nextOfd = w.fs.nextOfd := rfl
  rw [← hanon] at ht f1 f2
  rw [ht]
  have hs₁ofd : s₁.nextOfd = w.fs.nextOfd + 1 := by
    rw [← e1, attachEnd_nextOfd]
    rfl
  have hs₁ino : s₁.nextIno = w.fs.nextIno + 1 := by
    rw [← e1, attachEnd_nextIno]
    rfl
  have ht_ofd : t.nextOfd = w.fs.nextOfd + 2 := by
    rw [← f1, attachEnd_nextOfd, hs₁ofd]
  have ht_ino : t.nextIno = w.fs.nextIno + 1 := by
    rw [← f1, attachEnd_nextIno, hs₁ino]
  have ht_nextFd : t.nextFd = max (max w.fs.nextFd (readFd + 1)) (writeFd + 1) := by
    rw [← f1, attachEnd_nextFd, ← f2]
    rw [← e1, attachEnd_nextFd, ← e2]
    show max (max (anonymousInode w.fs p).nextFd
        ((attachEnd (anonymousInode w.fs p) w.pid p
          { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }
          clo).snd + 1))
        ((attachEnd (attachEnd (anonymousInode w.fs p) w.pid p
          { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }
          clo).fst w.pid
          { uid := p.uid, gid := p.gid, umask := p.umask, cwd := p.cwd,
            fds := p.fds.set
              (attachEnd (anonymousInode w.fs p) w.pid p
                { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }
                clo).snd { ofd := (anonymousInode w.fs p).nextOfd, cloexec := clo },
            groups := p.groups }
          { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb }
          clo).snd + 1) =
      max (max w.fs.nextFd
        ((attachEnd (anonymousInode w.fs p) w.pid p
          { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }
          clo).snd + 1))
        ((attachEnd (attachEnd (anonymousInode w.fs p) w.pid p
          { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }
          clo).fst w.pid
          { uid := p.uid, gid := p.gid, umask := p.umask, cwd := p.cwd,
            fds := p.fds.set
              (attachEnd (anonymousInode w.fs p) w.pid p
                { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }
                clo).snd { ofd := (anonymousInode w.fs p).nextOfd, cloexec := clo },
            groups := p.groups }
          { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb }
          clo).snd + 1)
    rfl
  -- The read descriptor was free in `p`'s table, so it is occupied in
  -- the table the second `attachEnd` searches; the write descriptor,
  -- free in that table, cannot be the read descriptor.
  have hfree : p.fds.get readFd = none := by
    have h := attachEnd_fd_free (s := anonymousInode w.fs p) (pid := w.pid)
      (p := p) (ofd := { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }) (clo := clo)
    rwa [e2] at h
  have hocc : (p.fds.set readFd ⟨w.fs.nextOfd, clo⟩).get readFd =
      some ⟨w.fs.nextOfd, clo⟩ := AssocMap.get_set_eq _ _ _
  have hdistinct : readFd ≠ writeFd := by
    intro heq
    subst heq
    have h2 := attachEnd_fd_free (s := s₁) (pid := w.pid)
      (p := { p with fds := p.fds.set readFd ⟨w.fs.nextOfd, clo⟩ })
      (ofd := { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb }) (clo := clo)
    rw [← hanon] at h2
    rw [f2] at h2
    rw [← hanon] at hocc
    rw [hocc] at h2
    cases h2
  refine ⟨{ w with fs := t, pipes := w.pipes.set w.fs.nextIno { reader := w.fs.nextOfd, writer := s₁.nextOfd, buffer := [] } },
    readFd, writeFd, rfl, hdistinct, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AssocMap.get_set_eq, hs₁ofd]
  · exact ht_ino
  · exact ht_ofd
  · rw [← f1, attachEnd_inodes, ← e1, attachEnd_inodes]
    rfl
  · rw [← f1, attachEnd_openFiles_eq, hs₁ofd, ← e1,
      attachEnd_openFiles_eq]
    rfl
  · have h2 := attachEnd_fdEntry (s := s₁) (pid := w.pid)
      (p := { p with fds := p.fds.set readFd ⟨w.fs.nextOfd, clo⟩ })
      (ofd := { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb }) (clo := clo)
    rw [← hanon] at h2
    rw [f1, f2, hs₁ofd] at h2
    show (t.procs.get w.pid).bind (·.fds.get readFd) = some ⟨w.fs.nextOfd, clo⟩
    rw [h2, hanon]
    simp only [Option.bind_some, AssocMap.get_set_ne _ _ hdistinct]
    exact AssocMap.get_set_eq _ _ _
  · have h1 := attachEnd_fdEntry (s := s₁) (pid := w.pid)
      (p := { p with fds := p.fds.set readFd ⟨w.fs.nextOfd, clo⟩ })
      (ofd := { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb }) (clo := clo)
    rw [← hanon] at h1
    rw [f1, f2, hs₁ofd] at h1
    show (t.procs.get w.pid).bind (·.fds.get writeFd) =
      some ⟨w.fs.nextOfd + 1, clo⟩
    rw [h1, hanon]
    exact AssocMap.get_set_eq _ _ _
  · have h1 := attachEnd_locks (s := s₁) (pid := w.pid)
      (p := { p with fds := p.fds.set readFd ⟨w.fs.nextOfd, clo⟩ })
      (ofd := { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb }) (clo := clo)
    rw [← hanon] at h1
    rw [← f1, h1]
    have h2 := attachEnd_locks (s := anonymousInode w.fs p) (pid := w.pid)
      (p := p)
      (ofd := { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }) (clo := clo)
    rw [← e1, h2]
    rfl
  · have h1 := attachEnd_clock (s := s₁) (pid := w.pid)
      (p := { p with fds := p.fds.set readFd ⟨w.fs.nextOfd, clo⟩ })
      (ofd := { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb }) (clo := clo)
    rw [← hanon] at h1
    rw [← f1, h1]
    have h2 := attachEnd_clock (s := anonymousInode w.fs p) (pid := w.pid)
      (p := p)
      (ofd := { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }) (clo := clo)
    rw [← e1, h2]
    rfl
  · exact ht_nextFd
  · intro pid' hne
    have h1 := attachEnd_procs_ne (s := s₁) (pid := w.pid)
      (p := { p with fds := p.fds.set readFd ⟨w.fs.nextOfd, clo⟩ })
      (ofd := { ino := w.fs.nextIno, offset := 0, canRead := false, canWrite := true, append := false, nonblock := nb }) (clo := clo) hne
    rw [← hanon] at h1
    rw [← f1, h1]
    have h2 := attachEnd_procs_ne (s := anonymousInode w.fs p) (pid := w.pid)
      (p := p)
      (ofd := { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := false, append := false, nonblock := nb }) (clo := clo) hne
    rw [← e1, h2]
    rfl

end BashLean.OS
