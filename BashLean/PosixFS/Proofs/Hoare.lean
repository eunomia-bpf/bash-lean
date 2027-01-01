-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Proofs.Errors

namespace BashLean.PosixFS.Proofs

/-! ## Read-Only Purity Theorems (all 15 read-only syscalls) -/

theorem pread_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd len : Nat} {off : Int} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.pread fd len off) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem fgetfd_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd : Fd} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.fgetfd fd) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem fgetfl_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd : Fd} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.fgetfl fd) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem pread_negative_offset_einval {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd len : Nat} {off : Int} (hneg : off < 0) :
    evalOp prof pid (.pread fd len off) s = [.err s .EINVAL] := by
  simp [evalOp, hneg]

theorem pwrite_negative_offset_einval {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd : Fd} {off : Int} {data : List UInt8} (hneg : off < 0) :
    evalOp prof pid (.pwrite fd off data) s = [.err s .EINVAL] := by
  simp [evalOp, hneg]

theorem fsetfd_does_not_change_ofd {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd : Fd} {cloexec : Bool}
    (h : Outcome.ok s' .okUnit ∈ evalOp prof pid (.fsetfd fd cloexec) s) :
    s'.openFiles = s.openFiles := by
  dsimp only [evalOp] at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    cases hf : proc.fds.get fd with
    | none => simp [hf] at h
    | some fe =>
      simp only [hf, List.mem_singleton, Outcome.ok.injEq] at h
      rcases h with ⟨hs', _⟩; subst hs'; rfl

theorem fsetfl_shared_across_dup {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd1 fd2 : Fd} {append nonblock : Bool}
    {proc : ProcState} {fe1 fe2 : FdEntry} {ofd : OpenFileDesc} {node : Inode}
    (hproc : s.procs.get pid = some proc)
    (hf1 : proc.fds.get fd1 = some fe1)
    (_hf2 : proc.fds.get fd2 = some fe2)
    (hshare : fe1.ofd = fe2.ofd)
    (hofd : s.openFiles.get fe1.ofd = some ofd)
    (hino : s.inodes.get ofd.ino = some node)
    (h : Outcome.ok s' .okUnit ∈ evalOp prof pid (.fsetfl fd1 append nonblock) s) :
    ∃ ofd', s'.openFiles.get fe2.ofd = some ofd' ∧
      ofd'.append = append ∧ ofd'.nonblock = nonblock ∧
      ofd'.canRead = ofd.canRead ∧ ofd'.canWrite = ofd.canWrite ∧ ofd'.sync = ofd.sync := by
  have hlp : lookupProc s pid = .ok proc := by simp [lookupProc, hproc]
  have hlf : lookupFd s proc fd1 = .ok (fe1.ofd, ofd, node) := by
    simp [lookupFd, hf1, hofd, hino, Bind.bind, Except.bind]
  dsimp only [evalOp] at h
  simp only [hlp, hlf, List.mem_singleton, Outcome.ok.injEq] at h
  rcases h with ⟨hs', _⟩; subst hs'
  refine ⟨{ ofd with append := append, nonblock := nonblock }, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [FSState.setOfd, ← hshare, AssocMap.get_set_eq]

theorem fdupfd_min_bound_and_shares_ofd {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd minFd newFd : Fd} {cloexec : Bool} {proc : ProcState} {fe : FdEntry}
    (hproc : s.procs.get pid = some proc)
    (hf : proc.fds.get fd = some fe)
    (h : Outcome.ok s' (.okFd newFd) ∈ evalOp prof pid (.fdupfd fd minFd cloexec) s) :
    minFd ≤ newFd ∧
    ∃ proc' fe', s'.procs.get pid = some proc' ∧
      proc'.fds.get newFd = some fe' ∧ fe'.ofd = fe.ofd ∧ fe'.cloexec = cloexec := by
  have hlp : lookupProc s pid = .ok proc := by simp [lookupProc, hproc]
  dsimp only [evalOp] at h
  simp only [hlp, hf, List.mem_singleton, Outcome.ok.injEq, PosixResult.okFd.injEq] at h
  rcases h with ⟨hs', hfd'⟩
  unfold allocFdFrom at hs' hfd'
  subst hs'; subst hfd'
  refine ⟨lowestFreeFdFrom_ge proc.fds minFd (proc.fds.length + 1), ?_⟩
  exact ⟨{ proc with fds := proc.fds.set (lowestFreeFdFrom proc.fds minFd (proc.fds.length + 1)) ⟨fe.ofd, cloexec⟩ },
         ⟨fe.ofd, cloexec⟩,
         by simp [FSState.setProc, AssocMap.get_set_eq],
         by simp [AssocMap.get_set_eq], rfl, rfl⟩

theorem stat_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {path : String} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.stat path) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem lstat_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {path : String} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.lstat path) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem fstat_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd : Fd} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.fstat fd) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem fstatat_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {flags : AtFlags} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.fstatat dirfd path flags) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem readlink_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {path : String} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.readlink path) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem readlinkat_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.readlinkat dirfd path) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem fsync_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd : Fd} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.fsync fd) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem fdatasync_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd : Fd} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.fdatasync fd) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem getLock_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd : Fd} {lt : LockType} {rng : LockRange} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.getLock fd lt rng) s) : OutcomePreservesState s o := by
  dsimp only [evalOp, evalGetLock] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem getOfdLock_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {fd : Fd} {lt : LockType} {rng : LockRange} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.getOfdLock fd lt rng) s) : OutcomePreservesState s o := by
  dsimp only [evalOp, evalGetLock] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem access_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {path : String} {mask : AccessMask} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.access path mask) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem faccessat_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {mask : AccessMask} {flags : AtFlags}
    {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.faccessat dirfd path mask flags) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem getxattr_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {path name : String} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.getxattr path name) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

theorem listxattr_preserves_state {prof : OsProfile} {s : FSState} {pid : Pid}
    {path : String} {o : Outcome FSState PosixResult}
    (h : o ∈ evalOp prof pid (.listxattr path) s) : OutcomePreservesState s o := by
  dsimp only [evalOp] at h
  repeat (first | (simp at h; subst h; rfl) | split at h)

/-! ## Behavioral Laws & Round-Trip Theorems -/

/-- `pwrite` never modifies any open file description or shared seek offset. -/
theorem pwrite_preserves_openFiles {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd : Fd} {off : Int} {data : List UInt8} {res : PosixResult}
    (h : Outcome.ok s' res ∈ evalOp prof pid (.pwrite fd off data) s) :
    s'.openFiles = s.openFiles := by
  dsimp only [evalOp] at h
  by_cases hneg : off < 0
  · simp [hneg] at h
  · simp only [hneg, ↓reduceIte] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      cases hf : lookupFd s proc fd with
      | error _ => simp [hf] at h
      | ok q =>
        rcases q with ⟨_, ofd, node⟩
        simp only [hf] at h
        split at h
        · simp at h
        · cases hd : node.data <;> simp [hd] at h
          rcases h with ⟨hs', _⟩; subst hs'; rfl

/-- Reading back `data.length` bytes at `off` after `writeAtOffset old off data`
yields exactly `data`. -/
theorem writeAtOffset_readSlice_eq (old : List UInt8) (off : Nat) (data : List UInt8) :
    readSlice (writeAtOffset old off data) off data.length = data := by
  unfold readSlice writeAtOffset
  by_cases hle : off ≤ old.length
  · simp only [hle, ↓reduceIte]
    have hlen : (old.take off).length = off := List.length_take_of_le hle
    rw [List.append_assoc, List.drop_left' hlen, List.take_left' rfl]
  · simp only [hle, ↓reduceIte]
    have hlen : (old ++ List.replicate (off - old.length) 0).length = off := by
      simp [List.length_append, List.length_replicate]; omega
    rw [List.append_assoc, List.drop_left' hlen, List.take_left' rfl]

/-- `pread` right after `pwrite` at the same non-negative offset on a readable/writable file fd
returns the exact bytes written. -/
theorem pread_after_pwrite {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd : Fd} {off : Int} {data : List UInt8} {proc : ProcState} {fe : FdEntry}
    {ofd : OpenFileDesc} {node : Inode} {bs : List UInt8}
    (hnn : 0 ≤ off)
    (hproc : s.procs.get pid = some proc)
    (hfd : proc.fds.get fd = some fe)
    (hofd : s.openFiles.get fe.ofd = some ofd)
    (hino : s.inodes.get ofd.ino = some node)
    (hfile : node.data = .file bs)
    (hr : ofd.canRead = true)
    (hw : ofd.canWrite = true)
    (hpw : Outcome.ok s' (.okNat data.length) ∈ evalOp prof pid (.pwrite fd off data) s) :
    Outcome.ok s' (.okBytes data) ∈ evalOp prof pid (.pread fd data.length off) s' := by
  have hneg : ¬ off < 0 := by omega
  have hlp : lookupProc s pid = .ok proc := by simp [lookupProc, hproc]
  have hlf : lookupFd s proc fd = .ok (fe.ofd, ofd, node) := by
    simp [lookupFd, hfd, hofd, hino, Bind.bind, Except.bind]
  dsimp only [evalOp] at hpw ⊢
  simp only [hneg, ↓reduceIte, hlp, hlf, hfile, hw, Bool.not_true, Bool.false_eq_true,
             List.mem_singleton, Outcome.ok.injEq] at hpw
  rcases hpw with ⟨hs', _⟩
  subst hs'
  have hlp' : lookupProc (s.tickClock.1.setInode ofd.ino { node with mode := clearSetidOnWrite proc node, data := .file (writeAtOffset bs off.toNat data), mtime := s.tickClock.2, ctime := s.tickClock.2 }) pid = .ok proc := by
    simp [lookupProc, FSState.setInode, FSState.tickClock, hproc]
  have hlf' : lookupFd (s.tickClock.1.setInode ofd.ino { node with mode := clearSetidOnWrite proc node, data := .file (writeAtOffset bs off.toNat data), mtime := s.tickClock.2, ctime := s.tickClock.2 }) proc fd =
      .ok (fe.ofd, ofd, { node with mode := clearSetidOnWrite proc node, data := .file (writeAtOffset bs off.toNat data), mtime := s.tickClock.2, ctime := s.tickClock.2 }) := by
    simp [lookupFd, FSState.setInode, FSState.tickClock, hfd, hofd, AssocMap.get_set_eq,
          Bind.bind, Except.bind]
  simp only [hneg, ↓reduceIte, hlp', hlf', hr, Bool.not_true, Bool.false_eq_true,
             writeAtOffset_readSlice_eq, List.mem_singleton]

/-- Universal POSIX.1-2024 creator permission bypass: creating a brand-new regular file
with `O_RDWR | O_CREAT` inside a writable, searchable directory succeeds and returns an
open read+write fd **even when `mode` is `0o000` or `0o444`** and the caller is non-root. -/
theorem open_create_creator_bypass {prof : OsProfile} {s : FSState} {pid : Pid}
    {proc : ProcState} {parent : InodeId} {name : String} {pnode : Inode}
    {pp : Option InodeId} {es : AssocMap String InodeId} {mode : UInt32}
    (hvalid : isValidComponent name = true)
    (hpar : s.inodes.get parent = some pnode)
    (hdir : pnode.data = .dir pp es)
    (hlinked : s.isLinkedDir parent = true)
    (hperm : checkPerm proc pnode false true false = true) :
    let flags : OpenFlags := { access := .rdwr, creat := true }
    ∃ s' fd ofd,
      Outcome.ok s' (.okFd fd) ∈ createAndOpen prof pid proc parent name flags mode s ∧
      ∃ p' fe', s'.procs.get pid = some p' ∧ p'.fds.get fd = some fe' ∧
        s'.openFiles.get fe'.ofd = some ofd ∧ ofd.canRead = true ∧ ofd.canWrite = true := by
  dsimp only
  unfold createAndOpen
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpar, hdir, hlinked, hperm]
  let st := s.tickClock.1
  let ts := s.tickClock.2
  let ng := inheritCreateGidAndMode prof.traits proc pnode false mode
  let newIno := st.nextIno
  let newNode : Inode := ⟨.file, ng.2, proc.uid, ng.1, .file [], ts, ts, ts, []⟩
  let s1 : FSState :=
    { st with
        inodes := (st.inodes.set newIno newNode).set parent
          { pnode with data := .dir pp (es.set name newIno), mtime := ts, ctime := ts }
        nextIno := newIno + 1 }
  let ofd : OpenFileDesc := ⟨newIno, 0, true, true, false, 0, false, false⟩
  let oid := s1.nextOfd
  let s2 : FSState := { s1 with openFiles := s1.openFiles.set oid ofd, nextOfd := oid + 1 }
  let s3 := (allocFd s2 pid proc oid false).1
  let fd := (allocFd s2 pid proc oid false).2
  let fe' : FdEntry := ⟨oid, false⟩
  let p' : ProcState := { proc with fds := proc.fds.set fd fe' }
  refine ⟨s3, fd, ofd, ?_, p', fe', ?_, ?_, ?_, rfl, rfl⟩
  · simp [s3, fd, s2, s1, ofd, oid, newNode, newIno, ng, ts, st, OpenFlags.wantsRead, OpenFlags.wantsWrite]
  · simp [s3, fd, p', fe', allocFd, allocFdFrom, FSState.setProc, AssocMap.get_set_eq]
  · simp [p', fe', AssocMap.get_set_eq]
  · simp [s3, s2, fe', oid, ofd, allocFd, allocFdFrom, FSState.setProc, AssocMap.get_set_eq]

/-- `dup` allocates a new descriptor pointing to the exact same `OpenFileId` as the original fd. -/
theorem dup_shares_ofd {prof : OsProfile} {s s' : FSState} {pid : Pid} {fd newFd : Fd}
    {proc : ProcState} {fe : FdEntry}
    (hproc : s.procs.get pid = some proc)
    (hfd : proc.fds.get fd = some fe)
    (hdup : Outcome.ok s' (.okFd newFd) ∈ evalOp prof pid (.dup fd) s) :
    ∃ p' fe', s'.procs.get pid = some p' ∧ p'.fds.get newFd = some fe' ∧ fe'.ofd = fe.ofd := by
  dsimp only [evalOp, lookupProc] at hdup
  simp only [hproc, hfd, List.mem_singleton, Outcome.ok.injEq] at hdup
  rcases hdup with ⟨hs', hnf⟩
  subst hs'
  have hnf' : newFd = (lowestFreeFdFrom proc.fds 0 (proc.fds.length + 1)) := by
    simp only [allocFd, allocFdFrom] at hnf; exact PosixResult.okFd.inj hnf
  subst hnf'
  exact ⟨{ proc with fds := proc.fds.set (lowestFreeFdFrom proc.fds 0 (proc.fds.length + 1)) ⟨fe.ofd, false⟩ }, ⟨fe.ofd, false⟩,
         by simp [allocFd, allocFdFrom, FSState.setProc, AssocMap.get_set_eq],
         by simp [AssocMap.get_set_eq], rfl⟩

/-- `dup` always clears `O_CLOEXEC` on the newly allocated descriptor. -/
theorem dup_clears_cloexec {prof : OsProfile} {s s' : FSState} {pid : Pid} {fd newFd : Fd}
    {proc : ProcState} {fe : FdEntry}
    (hproc : s.procs.get pid = some proc)
    (hfd : proc.fds.get fd = some fe)
    (hdup : Outcome.ok s' (.okFd newFd) ∈ evalOp prof pid (.dup fd) s) :
    ∃ p' fe', s'.procs.get pid = some p' ∧ p'.fds.get newFd = some fe' ∧ fe'.cloexec = false := by
  dsimp only [evalOp, lookupProc] at hdup
  simp only [hproc, hfd, List.mem_singleton, Outcome.ok.injEq] at hdup
  rcases hdup with ⟨hs', hnf⟩
  subst hs'
  have hnf' : newFd = (lowestFreeFdFrom proc.fds 0 (proc.fds.length + 1)) := by
    simp only [allocFd, allocFdFrom] at hnf; exact PosixResult.okFd.inj hnf
  subst hnf'
  exact ⟨{ proc with fds := proc.fds.set (lowestFreeFdFrom proc.fds 0 (proc.fds.length + 1)) ⟨fe.ofd, false⟩ }, ⟨fe.ofd, false⟩,
         by simp [allocFd, allocFdFrom, FSState.setProc, AssocMap.get_set_eq],
         by simp [AssocMap.get_set_eq], rfl⟩

private def closeFdStep (pid : Pid) (st : FSState) (x : Fd) : FSState :=
  match st.procs.get pid with
  | some p => (closeFdInState st pid p x).getD st
  | none => st

private theorem closeCloexec_fold_preserves_fd (pid : Pid) (fds : List Fd)
    (s : FSState) (fd : Fd) (proc : ProcState) (fe : FdEntry)
    (hp : s.procs.get pid = some proc)
    (hfe : proc.fds.get fd = some fe)
    (hnot : ∀ x ∈ fds, x ≠ fd) :
    ∃ proc', (fds.foldl (closeFdStep pid) s).procs.get pid = some proc' ∧ proc'.fds.get fd = some fe := by
  induction fds generalizing s proc with
  | nil => exact ⟨proc, hp, hfe⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons, closeFdStep, hp]
    have hne : hd ≠ fd := hnot hd (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x ≠ fd := fun x hx => hnot x (List.mem_cons_of_mem _ hx)
    unfold closeFdInState
    cases hhd : proc.fds.get hd with
    | none => exact ih s proc hp hfe htl
    | some _ =>
      dsimp only
      refine ih _ { proc with fds := proc.fds.erase hd } ?_ ?_ htl
      · simp [FSState.setLocks, FSState.setProc]
      · simp [AssocMap.get_erase_ne _ (Ne.symm hne), hfe]

private theorem closeCloexec_fold_preserves_none (pid : Pid) (fds : List Fd)
    (s : FSState) (fd : Fd) (p0 p1 : ProcState)
    (h0 : s.procs.get pid = some p0) (hnone : p0.fds.get fd = none)
    (h1 : (fds.foldl (closeFdStep pid) s).procs.get pid = some p1) :
    p1.fds.get fd = none := by
  induction fds generalizing s p0 with
  | nil =>
    simp only [List.foldl_nil] at h1
    rw [h0] at h1; cases h1; exact hnone
  | cons a rest ih =>
    simp only [List.foldl_cons, closeFdStep, h0] at h1
    unfold closeFdInState at h1
    cases ha : p0.fds.get a with
    | none =>
      simp only [ha, Option.getD_none] at h1
      exact ih s p0 h0 hnone h1
    | some _ =>
      simp only [ha, Option.getD_some] at h1
      have hne : fd ≠ a := by intro heq; subst heq; rw [hnone] at ha; cases ha
      exact ih _ { p0 with fds := p0.fds.erase a }
        (by simp [FSState.setLocks, FSState.setProc, AssocMap.get_set_eq])
        (by simp [AssocMap.get_erase_ne _ hne, hnone]) h1

private theorem closeCloexec_fold_removes_mem (pid : Pid) (fds : List Fd)
    (s : FSState) (fd : Fd) (hmem : fd ∈ fds) :
    ∀ proc', (fds.foldl (closeFdStep pid) s).procs.get pid = some proc' → proc'.fds.get fd = none := by
  induction fds generalizing s with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · intro proc' hres
      simp only [closeFdStep] at hres
      cases hp : s.procs.get pid with
      | none =>
        have hnone_p : ∀ (l : List Fd) (st : FSState), st.procs.get pid = none →
            (l.foldl (closeFdStep pid) st).procs.get pid = none := by
          intro l; induction l with
          | nil => intro st h; exact h
          | cons a rest ihl => intro st h; simp only [List.foldl_cons, closeFdStep, h]; exact ihl st h
        rw [hp] at hres
        rw [hnone_p tl s hp] at hres; cases hres
      | some p0 =>
        simp only [hp] at hres
        unfold closeFdInState at hres
        cases hfd : p0.fds.get fd with
        | none =>
          simp only [hfd, Option.getD_none] at hres
          exact closeCloexec_fold_preserves_none pid tl s fd p0 proc' hp hfd hres
        | some _ =>
          simp only [hfd, Option.getD_some] at hres
          exact closeCloexec_fold_preserves_none pid tl _ fd { p0 with fds := p0.fds.erase fd } proc'
            (by simp [FSState.setLocks, FSState.setProc, AssocMap.get_set_eq])
            (by simp [AssocMap.get_erase_eq]) hres
    · exact ih _ htl

private theorem get_eq_of_mem_nodup {K V : Type} [BEq K] [LawfulBEq K]
    {m : AssocMap K V} {k : K} {v₁ v₂ : V}
    (hnd : (AssocMap.keys m).Nodup) (h1 : m.get k = some v₁) (h2 : (k, v₂) ∈ m) : v₁ = v₂ := by
  induction m with
  | nil => cases h2
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    simp only [AssocMap.keys, List.map_cons, List.nodup_cons] at hnd
    simp only [AssocMap.get] at h1
    rcases List.mem_cons.mp h2 with heq | hmem
    · cases heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h1; exact h1.symm
    · by_cases hpk : pk = k
      · subst hpk
        have hk : pk ∈ AssocMap.keys rest := List.mem_map.mpr ⟨(pk, v₂), hmem, rfl⟩
        exact absurd hk hnd.1
      · rw [beq_false_of_ne hpk] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        exact ih hnd.2 h1 hmem

/-- `execve` closes every `O_CLOEXEC` file descriptor belonging to `pid` and leaves every
non-`O_CLOEXEC` descriptor open. -/
theorem execve_closes_cloexec {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {proc : ProcState} {fd : Fd} {fe : FdEntry}
    (hproc : s.procs.get pid = some proc)
    (hnd : (AssocMap.keys proc.fds).Nodup)
    (hfd : proc.fds.get fd = some fe)
    (hex : Outcome.ok s' .okUnit ∈ evalOp prof pid .execve s) :
    ∃ proc', s'.procs.get pid = some proc' ∧
      (fe.cloexec = true → proc'.fds.get fd = none) ∧
      (fe.cloexec = false → proc'.fds.get fd = some fe) := by
  dsimp only [evalOp, lookupProc] at hex
  simp only [hproc, List.mem_singleton, Outcome.ok.injEq] at hex
  rcases hex with ⟨hs', _⟩
  subst hs'
  unfold closeCloexecFds
  simp only [hproc]
  let cloFds : List Fd := proc.fds.filterMap fun (f, e) => if e.cloexec then some f else none
  by_cases hcl : fe.cloexec = true
  · have hmem : fd ∈ cloFds := by
      simp only [cloFds, List.mem_filterMap]
      exact ⟨(fd, fe), AssocMap.mem_of_get_some hfd, by simp [hcl]⟩
    have hexp : ∃ p', (cloFds.foldl (closeFdStep pid) s).procs.get pid = some p' := by
      have : ∀ (l : List Fd) (st : FSState), (∃ p, st.procs.get pid = some p) →
          ∃ p', (l.foldl (closeFdStep pid) st).procs.get pid = some p' := by
        intro l; induction l with
        | nil => intro st h; exact h
        | cons a rest ihl =>
          intro st ⟨p, hp⟩; simp only [List.foldl_cons, closeFdStep, hp]
          unfold closeFdInState
          cases hga : p.fds.get a with
          | none =>
            simp only [Option.getD_none]
            exact ihl st ⟨p, hp⟩
          | some _ =>
            simp only [Option.getD_some]
            exact ihl _ ⟨{ p with fds := p.fds.erase a },
              by simp [FSState.setLocks, FSState.setProc, AssocMap.get_set_eq]⟩
      exact this cloFds s ⟨proc, hproc⟩
    rcases hexp with ⟨p', hp'⟩
    exact ⟨p', hp', fun _ => closeCloexec_fold_removes_mem pid cloFds s fd hmem p' hp',
           fun hf => by rw [hcl] at hf; cases hf⟩
  · have hfalse : fe.cloexec = false := by cases hb : fe.cloexec <;> simp_all
    have hnot : ∀ x ∈ cloFds, x ≠ fd := by
      intro x hx heq; subst heq
      simp only [cloFds, List.mem_filterMap] at hx
      rcases hx with ⟨⟨k, e⟩, hmem, hif⟩
      split at hif
      · rename_i hc
        simp only [Option.some.injEq] at hif; subst hif
        have heq_e : fe = e := get_eq_of_mem_nodup hnd hfd hmem
        rw [← heq_e, hfalse] at hc; cases hc
      · cases hif
    rcases closeCloexec_fold_preserves_fd pid cloFds s fd proc fe hproc hfd hnot with ⟨p', hp', hkeep⟩
    exact ⟨p', hp', (fun ht => by rw [hfalse] at ht; cases ht), fun _ => hkeep⟩

/-- Closing any file descriptor to `ofd.ino` releases ALL POSIX `.pid pid` locks
held by `pid` on `ofd.ino`. -/
theorem close_releases_all_pid_locks {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd : Fd} {proc : ProcState} {fe : FdEntry} {ofd : OpenFileDesc}
    (hproc : s.procs.get pid = some proc)
    (hfd : proc.fds.get fd = some fe)
    (hofd : s.openFiles.get fe.ofd = some ofd)
    (hclose : Outcome.ok s' .okUnit ∈ evalOp prof pid (.close fd) s) :
    ∀ lk, (ofd.ino, lk) ∈ s'.locks → lk.owner ≠ .pid pid := by
  dsimp only [evalOp, lookupProc] at hclose
  simp only [hproc, closeFdInState, hfd, hofd, List.mem_singleton, Outcome.ok.injEq] at hclose
  rcases hclose with ⟨hs', _⟩
  subst hs'
  intro lk hmem hown
  change (ofd.ino, lk) ∈ (if (s.setProc pid { proc with fds := proc.fds.erase fd }).ofdRefCount fe.ofd == 0
    then releaseOfdLocks (releasePidLocks (s.setProc pid { proc with fds := proc.fds.erase fd }).locks ofd.ino pid) fe.ofd
    else releasePidLocks (s.setProc pid { proc with fds := proc.fds.erase fd }).locks ofd.ino pid) at hmem
  by_cases hzero : ((s.setProc pid { proc with fds := proc.fds.erase fd }).ofdRefCount fe.ofd == 0) = true
  · rw [ite_eq_left hzero] at hmem
    simp only [releaseOfdLocks, releasePidLocks, List.mem_filter] at hmem
    have hpid := hmem.1.2
    simp [hown] at hpid
  · rw [ite_eq_right hzero] at hmem
    simp only [releasePidLocks, List.mem_filter] at hmem
    have hpid := hmem.2
    simp [hown] at hpid

/-- Closing one fd does NOT release `.ofd oid` locks if another fd still references `oid`
(`ofdRefCount > 0` after removing `fd`). -/
theorem close_preserves_ofd_lock_while_referenced {prof : OsProfile} {s s' : FSState}
    {pid : Pid} {fd : Fd} {proc : ProcState} {fe : FdEntry} {ofd : OpenFileDesc}
    {ino : InodeId} {lk : PosixLock}
    (hproc : s.procs.get pid = some proc)
    (hfd : proc.fds.get fd = some fe)
    (hofd : s.openFiles.get fe.ofd = some ofd)
    (hstill : (s.setProc pid { proc with fds := proc.fds.erase fd }).ofdRefCount fe.ofd ≠ 0)
    (hlock : (ino, lk) ∈ s.locks)
    (hown : lk.owner = .ofd fe.ofd)
    (hclose : Outcome.ok s' .okUnit ∈ evalOp prof pid (.close fd) s) :
    (ino, lk) ∈ s'.locks := by
  dsimp only [evalOp, lookupProc] at hclose
  simp only [hproc, closeFdInState, hfd, hofd, List.mem_singleton, Outcome.ok.injEq] at hclose
  rcases hclose with ⟨hs', _⟩
  subst hs'
  have hbz : ¬(((s.setProc pid { proc with fds := proc.fds.erase fd }).ofdRefCount fe.ofd == 0) = true) := by
    intro ht; exact hstill (beq_iff_eq.mp ht)
  change (ino, lk) ∈ (if (s.setProc pid { proc with fds := proc.fds.erase fd }).ofdRefCount fe.ofd == 0
    then releaseOfdLocks (releasePidLocks (s.setProc pid { proc with fds := proc.fds.erase fd }).locks ofd.ino pid) fe.ofd
    else releasePidLocks (s.setProc pid { proc with fds := proc.fds.erase fd }).locks ofd.ino pid)
  rw [ite_eq_right hbz]
  simp only [releasePidLocks, List.mem_filter, FSState.setProc]
  exact ⟨hlock, by simp [hown]⟩

/-- Unlocking `range` via `evalSetLock` splits locks on `(ino, owner)` EXACTLY:
a byte `x` remains locked by `owner` on `ino` iff it was previously locked AND is not in `range`. -/
theorem setLock_unlock_splits_exact {s s' : FSState} {ino : InodeId} {ofd : OpenFileDesc}
    {owner : LockOwner} {range : LockRange}
    (h : Outcome.ok s' .okUnit ∈ evalSetLock s ino ofd owner .unlck range)
    (x : Nat) :
    (∃ lk, (ino, lk) ∈ s'.locks ∧ lk.owner = owner ∧ lk.range.containsByte x = true) ↔
    (∃ lk, (ino, lk) ∈ s.locks ∧ lk.owner = owner ∧ lk.range.containsByte x = true ∧
      range.containsByte x = false) := by
  simp only [evalSetLock, List.mem_singleton, Outcome.ok.injEq] at h
  rcases h with ⟨hs', _⟩
  subst hs'
  simp only [FSState.setLocks, splitLocksOut, List.mem_flatMap]
  constructor
  · rintro ⟨lk', ⟨⟨i, lk⟩, hmem, hflat⟩, hown, hcb⟩
    by_cases hcond : (i == ino && lk.owner == owner) = true
    · simp only [hcond, ↓reduceIte, List.mem_map] at hflat
      rcases hflat with ⟨r', hr', heq⟩
      have hi : i = ino := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1
      have ho : lk.owner = owner := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
      have hlk' : lk' = { lk with range := r' } := (Prod.mk.inj heq).2.symm
      subst hi; subst hlk'
      have hsub := (LockRange.subtract_containsByte_iff lk.range range x).mp ⟨r', hr', hcb⟩
      exact ⟨lk, hmem, ho, hsub.1, hsub.2⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hflat
      have hi : i = ino := (Prod.mk.inj hflat).1.symm
      have hlk' : lk' = lk := (Prod.mk.inj hflat).2
      subst hi; subst hlk'
      exact absurd (by simp [hown]) hcond
  · rintro ⟨lk, hmem, hown, hcb, hnot⟩
    have hr := (LockRange.subtract_containsByte_iff lk.range range x).mpr ⟨hcb, hnot⟩
    rcases hr with ⟨r', hr', hcb'⟩
    refine ⟨{ lk with range := r' }, ⟨(ino, lk), hmem, ?_⟩, hown, hcb'⟩
    simp only [beq_self_eq_true, hown, Bool.and_self, ↓reduceIte, List.mem_map]
    exact ⟨r', hr', rfl⟩

/-- `unlink` removes the directory entry from `parent` without deleting the inode itself
(so open file descriptors continue to observe the inode). -/
theorem unlink_preserves_open_inode {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {path : String} {proc : ProcState} {parent child : InodeId} {name : String}
    {trailingSlash : Bool} {pnode cnode : Inode} {pp : Option InodeId}
    {es : AssocMap String InodeId}
    (hp : lookupProc s pid = .ok proc)
    (hr : resolveParentAt prof.traits s proc proc.cwd path = .ok (parent, name, trailingSlash))
    (hpar : s.inodes.get parent = some pnode)
    (hdir : pnode.data = .dir pp es)
    (hes : es.get name = some child)
    (hch : s.inodes.get child = some cnode)
    (hres : Outcome.ok s' .okUnit ∈ evalOp prof pid (.unlink path) s) :
    ∃ cnode', s'.inodes.get child = some cnode' ∧ cnode'.data = cnode.data := by
  dsimp only [evalOp, evalUnlinkAt, resolveDirfd] at hres
  simp only [Bool.false_eq_true, ↓reduceIte, hp, hr] at hres
  by_cases hdot : (name == "." || name == "..") = true
  · simp only [hdot, ↓reduceIte] at hres
    exact (not_ok_of_mem_map_err hres).elim
  · simp only [hdot, Bool.false_eq_true, ↓reduceIte, hpar, hdir] at hres
    by_cases hpx : (!checkPerm proc pnode false false true) = true
    · simp [hpx] at hres
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte, hes, hch] at hres
      by_cases hkd : (cnode.kind == .dir) = true
      · simp only [hkd, ↓reduceIte] at hres
        exact (not_ok_of_mem_map_err hres).elim
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hts : trailingSlash = true
        · simp [hts] at hres
        · simp only [hts, Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hpw : (!checkPerm proc pnode false true false) = true
          · simp [hpw] at hres
          · simp only [hpw, Bool.false_eq_true, ↓reduceIte] at hres
            by_cases hst : (!checkSticky prof.traits proc pnode cnode) = true
            · simp [hst] at hres
            · simp only [hst, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
                         Outcome.ok.injEq] at hres
              rcases hres with ⟨hs', _⟩
              subst hs'
              refine ⟨{ cnode with ctime := s.tickClock.2 }, ?_, rfl⟩
              simp [FSState.setInode, AssocMap.get_set_eq]

/-- Renaming a path onto a hardlink of the exact same inode is an exact state no-op. -/
theorem rename_same_inode_noop {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {oldP newP : String} {proc : ProcState}
    {srcDir dstDir srcIno : InodeId} {srcName dstName : String} {srcSlash dstSlash : Bool}
    {snode dnode srcNode : Inode} {sp dp : Option InodeId} {ses des : AssocMap String InodeId}
    (hp : lookupProc s pid = .ok proc)
    (h1 : resolveParentAt prof.traits s proc proc.cwd oldP = .ok (srcDir, srcName, srcSlash))
    (h2 : resolveParentAt prof.traits s proc proc.cwd newP = .ok (dstDir, dstName, dstSlash))
    (hdots : (srcName == "." || srcName == ".." || dstName == "." || dstName == "..") = false)
    (hval : (!isValidComponent srcName || !isValidComponent dstName) = false)
    (hsd : s.inodes.get srcDir = some snode)
    (hdd : s.inodes.get dstDir = some dnode)
    (hsdir : snode.data = .dir sp ses)
    (hddir : dnode.data = .dir dp des)
    (hp1 : checkPerm proc snode false true true = true)
    (hp2 : checkPerm proc dnode false true true = true)
    (hse : ses.get srcName = some srcIno)
    (hnr : (srcIno == FSState.rootIno) = false)
    (hsi : s.inodes.get srcIno = some srcNode)
    (hst : checkSticky prof.traits proc snode srcNode = true)
    (hsl1 : (srcSlash && srcNode.kind != .dir) = false)
    (hsl2 : (dstSlash && srcNode.kind != .dir) = false)
    (hde : des.get dstName = some srcIno)
    (hres : Outcome.ok s' .okUnit ∈ evalOp prof pid (.rename oldP newP) s) :
    s' = s := by
  dsimp only [evalOp, evalRenameAt2, resolveDirfd] at hres
  simp only [hp, h1, h2, hdots, hval, hsd, hdd, hsdir, hddir, hp1, hp2, hse, hnr, hsi, hst,
             hsl1, hsl2, hde, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte,
             beq_self_eq_true, Bool.false_and, Bool.and_false, List.mem_singleton,
             Outcome.ok.injEq] at hres
  exact hres.1

/-- `setxattr` followed by `getxattr` on the same `(path, name)` returns the exact bytes written. -/
theorem xattr_set_get_roundtrip {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {path name : String} {val : List UInt8} {flags : XattrFlags}
    {proc : ProcState} {ino : InodeId} {node : Inode}
    (hp : lookupProc s pid = .ok proc)
    (hres : resolveAt prof.traits s proc proc.cwd path true = .ok ino)
    (hino : s.inodes.get ino = some node)
    (hr : checkPerm proc node true false false = true)
    (hset : Outcome.ok s' .okUnit ∈ evalOp prof pid (.setxattr path name val flags) s)
    (hpath_ok : resolveAt prof.traits s' proc proc.cwd path true = .ok ino) :
    Outcome.ok s' (.okBytes val) ∈ evalOp prof pid (.getxattr path name) s' := by
  have hgoal_of : ∀ (s1 : FSState),
      s1 = s.tickClock.1.setInode ino { node with xattrs := node.xattrs.set name val, ctime := s.tickClock.2 } →
      resolveAt prof.traits s1 proc proc.cwd path true = .ok ino →
      Outcome.ok s1 (.okBytes val) ∈ evalOp prof pid (.getxattr path name) s1 := by
    intro s1 hs1 hpo
    have hlp1 : lookupProc s1 pid = .ok proc := by
      rw [hs1]; exact hp
    dsimp only [evalOp]
    rw [hlp1]
    dsimp only
    rw [hpo]
    dsimp only
    rw [hs1]
    simp only [FSState.setInode, FSState.tickClock, AssocMap.get_set_eq]
    have hperm : checkPerm proc
        { node with xattrs := node.xattrs.set name val, ctime := s.clock.tick } true false false = true := hr
    simp only [hperm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
  dsimp only [evalOp] at hset
  simp only [hp] at hset
  split at hset
  · simp at hset
  · simp only [hres, hino] at hset
    split at hset
    · simp at hset
    · cases flags with
      | default =>
        simp only [List.mem_singleton, Outcome.ok.injEq] at hset
        exact hgoal_of s' hset.1 hpath_ok
      | create =>
        dsimp only at hset
        split at hset
        · simp at hset
        · simp only [List.mem_singleton, Outcome.ok.injEq] at hset
          exact hgoal_of s' hset.1 hpath_ok
      | replace =>
        dsimp only at hset
        split at hset
        · simp at hset
        · simp only [List.mem_singleton, Outcome.ok.injEq] at hset
          exact hgoal_of s' hset.1 hpath_ok

/-- `stat` and `lstat` return identical metadata whenever the resolved target is not a symlink. -/
theorem stat_lstat_agree_non_symlink {prof : OsProfile} {s : FSState} {pid : Pid}
    {path : String} {proc : ProcState} {ino : InodeId}
    (hp : lookupProc s pid = .ok proc)
    (hl : resolveAt prof.traits s proc proc.cwd path false = .ok ino)
    (hs : resolveAt prof.traits s proc proc.cwd path true = .ok ino) :
    evalOp prof pid (.stat path) s = evalOp prof pid (.lstat path) s := by
  dsimp only [evalOp]
  simp [hp, hl, hs]

end BashLean.PosixFS.Proofs
