-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Core.Path
import BashLean.PosixFS.Semantics.Monad

/-!
# POSIX.1-2024 and Linux Filesystem Operations and Relational Semantics

Comprehensive clean-room formalization of ~48 POSIX.1-2024 + Linux syscalls built on
the nondeterministic `FSM` monad and parameterized by `OsProfile`/`OsTraits`:
- Process & credentials: `createProc`, `addGroup`, `chdir`, `fchdir`, `umask`, `execve`
- Descriptors: `open`, `openat`, `close`, `dup`, `dup2`, `dup3`
- I/O: `read`, `pread`, `write`, `pwrite`, `lseek` (`set`/`cur`/`end_`/`data`/`hole`),
  `ftruncate`, `truncate`, `fsync`, `fdatasync`
- Metadata & perms: `stat`, `lstat`, `fstat`, `fstatat`, `chmod`, `fchmod`, `chown`, `fchown`,
  `utimensat`, `access`, `faccessat`
- Namespace: `mkdir`, `mkdirat`, `rmdir`, `unlink`, `unlinkat`, `link`, `linkat`,
  `symlink`, `symlinkat`, `readlink`, `readlinkat`, `rename`, `renameat`, `renameat2`,
  `readdir` (incremental `dirPos`), `rewinddir`
- Advisory locks: `setLock`, `getLock` (`F_SETLK`/`F_GETLK`),
  `setOfdLock`, `getOfdLock` (`F_OFD_SETLK`/`F_OFD_GETLK`) with exact `LockRange.subtract`
  splitting and POSIX close-releases-all-pid-locks / OFD refcount-zero release
- Extended attributes: `setxattr`, `getxattr`, `listxattr`, `removexattr`
-/

namespace BashLean.PosixFS

/-! ## Operation Signature and Results -/

inductive PosixOp where
  | createProc  (pid : Pid) (uid : Uid) (gid : Gid) (umask : UInt32 := 0x0012) (groups : List Gid := [])
  | addGroup    (gid : Gid)
  | chdir       (path : String)
  | fchdir      (fd : Fd)
  | umask       (mask : UInt32)
  | execve
  | open        (path : String) (flags : OpenFlags) (mode : UInt32 := 0x01B6)
  | openat      (dirfd : Option Fd) (path : String) (flags : OpenFlags) (mode : UInt32 := 0x01B6)
  | close       (fd : Fd)
  | dup         (fd : Fd)
  | dup2        (oldfd newfd : Fd)
  | dup3        (oldfd newfd : Fd) (cloexec : Bool)
  | read        (fd : Fd) (len : Nat)
  | pread       (fd : Fd) (len : Nat) (off : Int)
  | write       (fd : Fd) (data : List UInt8)
  | pwrite      (fd : Fd) (off : Int) (data : List UInt8)
  | lseek       (fd : Fd) (whence : SeekWhence) (off : Int)
  | ftruncate   (fd : Fd) (size : Nat)
  | truncate    (path : String) (size : Nat)
  | fsync       (fd : Fd)
  | fdatasync   (fd : Fd)
  | fdupfd      (fd : Fd) (minFd : Fd) (cloexec : Bool := false)
  | fgetfd      (fd : Fd)
  | fsetfd      (fd : Fd) (cloexec : Bool)
  | fgetfl      (fd : Fd)
  | fsetfl      (fd : Fd) (append nonblock : Bool)
  | stat        (path : String)
  | lstat       (path : String)
  | fstat       (fd : Fd)
  | fstatat     (dirfd : Option Fd) (path : String) (flags : AtFlags := {})
  | chmod       (path : String) (mode : UInt32)
  | fchmod      (fd : Fd) (mode : UInt32)
  | fchmodat    (dirfd : Option Fd) (path : String) (mode : UInt32) (flags : AtFlags := {})
  | chown       (path : String) (uid : Uid) (gid : Gid)
  | fchown      (fd : Fd) (uid : Uid) (gid : Gid)
  | fchownat    (dirfd : Option Fd) (path : String) (uid : Option Uid) (gid : Option Gid) (flags : AtFlags := {})
  | utimensat   (dirfd : Option Fd) (path : Option String) (at_ mt_ : TimespecArg) (flags : AtFlags := {})
  | access      (path : String) (mask : AccessMask)
  | faccessat   (dirfd : Option Fd) (path : String) (mask : AccessMask) (flags : AtFlags := {})
  | mkdir       (path : String) (mode : UInt32 := 0x01FF)
  | mkdirat     (dirfd : Option Fd) (path : String) (mode : UInt32 := 0x01FF)
  | rmdir       (path : String)
  | unlink      (path : String)
  | unlinkat    (dirfd : Option Fd) (path : String) (flags : AtFlags := {})
  | link        (oldPath newPath : String)
  | linkat      (oldDirfd : Option Fd) (oldPath : String) (newDirfd : Option Fd) (newPath : String) (flags : AtFlags := {})
  | symlink     (target linkPath : String)
  | symlinkat   (target : String) (newDirfd : Option Fd) (linkPath : String)
  | readlink    (path : String)
  | readlinkat  (dirfd : Option Fd) (path : String)
  | rename      (oldPath newPath : String)
  | renameat    (oldDirfd : Option Fd) (oldPath : String) (newDirfd : Option Fd) (newPath : String)
  | renameat2   (oldDirfd : Option Fd) (oldPath : String) (newDirfd : Option Fd) (newPath : String) (flags : RenameFlags := {})
  | readdir     (fd : Fd)
  | rewinddir   (fd : Fd)
  | setLock     (fd : Fd) (ltype : LockType) (range : LockRange)
  | getLock     (fd : Fd) (ltype : LockType) (range : LockRange)
  | setOfdLock  (fd : Fd) (ltype : LockType) (range : LockRange)
  | getOfdLock  (fd : Fd) (ltype : LockType) (range : LockRange)
  | setxattr    (path : String) (name : String) (val : List UInt8) (flags : XattrFlags := .default)
  | getxattr    (path : String) (name : String)
  | listxattr   (path : String)
  | removexattr (path : String) (name : String)
  deriving DecidableEq, Repr

inductive PosixResult where
  | okUnit
  | okBool        (b : Bool)
  | okStatusFlags (access : AccessMode) (append nonblock sync : Bool)
  | okFd          (fd : Fd)
  | okNat         (n : Nat)
  | okBytes       (data : List UInt8)
  | okString      (s : String)
  | okStrings     (ss : List String)
  | okStat        (st : Stat)
  | okEntries     (entries : List DirEntry)
  | okLock        (lk : Option PosixLock)
  | err           (e : Errno)
  deriving DecidableEq, Repr

/-! ## Pure Byte-Buffer & Lock-Table Helpers -/

def writeAtOffset (old : List UInt8) (off : Nat) (data : List UInt8) : List UInt8 :=
  let prefixBytes :=
    if off ≤ old.length then old.take off
    else old ++ List.replicate (off - old.length) 0
  let suffixBytes := old.drop (off + data.length)
  prefixBytes ++ data ++ suffixBytes

def truncateBytes (old : List UInt8) (sz : Nat) : List UInt8 :=
  if sz ≤ old.length then old.take sz
  else old ++ List.replicate (sz - old.length) 0

def readSlice (bs : List UInt8) (off len : Nat) : List UInt8 :=
  (bs.drop off).take len

/-- Subtract `range` from all locks on `ino` owned by `owner`, splitting any partially
overlapping lock into 0, 1, or 2 disjoint intervals. -/
def splitLocksOut (locks : List (InodeId × PosixLock)) (ino : InodeId)
    (owner : LockOwner) (range : LockRange) : List (InodeId × PosixLock) :=
  locks.flatMap fun (i, lk) =>
    if i == ino && lk.owner == owner then
      (lk.range.subtract range).map fun r' => (i, { lk with range := r' })
    else
      [(i, lk)]

/-- Release all POSIX process locks held by `pid` on `ino`. -/
def releasePidLocks (locks : List (InodeId × PosixLock)) (ino : InodeId) (pid : Pid) :
    List (InodeId × PosixLock) :=
  locks.filter fun (i, lk) => !(i == ino && lk.owner == .pid pid)

/-- Release all OFD locks held by `oid`. -/
def releaseOfdLocks (locks : List (InodeId × PosixLock)) (oid : OpenFileId) :
    List (InodeId × PosixLock) :=
  locks.filter fun (_, lk) => !(lk.owner == .ofd oid)

/-- Helper: close a single fd entry inside `s`, releasing POSIX pid locks on its inode
and releasing OFD locks only when the last fd referencing its OFD closes. -/
def closeFdInState (s : FSState) (pid : Pid) (proc : ProcState) (fd : Fd) : Option FSState :=
  match proc.fds.get fd with
  | none => none
  | some fe =>
    let proc' := { proc with fds := proc.fds.erase fd }
    let s1 := s.setProc pid proc'
    let locks1 :=
      match s.openFiles.get fe.ofd with
      | some ofd => releasePidLocks s1.locks ofd.ino pid
      | none => s1.locks
    let locks2 :=
      if s1.ofdRefCount fe.ofd == 0 then releaseOfdLocks locks1 fe.ofd
      else locks1
    some (s1.setLocks locks2)

/-- Close all `O_CLOEXEC` file descriptors belonging to `pid` (used by `execve`). -/
def closeCloexecFds (s : FSState) (pid : Pid) : FSState :=
  match s.procs.get pid with
  | none => s
  | some proc =>
    let cloFds := proc.fds.filterMap fun (fd, fe) => if fe.cloexec then some fd else none
    cloFds.foldl (fun st fd =>
      match st.procs.get pid with
      | some p => (closeFdInState st pid p fd).getD st
      | none => st) s

/-! ## Lookup & Allocation Helpers -/

def lookupProc (s : FSState) (pid : Pid) : Except Errno ProcState :=
  match s.procs.get pid with
  | some p => .ok p
  | none   => .error .EBADF

def lookupFd (s : FSState) (proc : ProcState) (fd : Fd) :
    Except Errno (OpenFileId × OpenFileDesc × Inode) := do
  let fe ← match proc.fds.get fd with
    | some e => .ok e
    | none   => .error .EBADF
  let ofd ← match s.openFiles.get fe.ofd with
    | some d => .ok d
    | none   => .error .EBADF
  let node ← match s.inodes.get ofd.ino with
    | some n => .ok n
    | none   => .error .ENOENT
  .ok (fe.ofd, ofd, node)

def resolveDirfd (s : FSState) (proc : ProcState) (dirfd : Option Fd) : Except Errno InodeId :=
  match dirfd with
  | none => .ok proc.cwd
  | some dfd => do
    let (_, ofd, node) ← lookupFd s proc dfd
    if node.kind == .dir then .ok ofd.ino else .error .ENOTDIR

def allocFd (s : FSState) (pid : Pid) (proc : ProcState) (oid : OpenFileId) (cloexec : Bool) :
    FSState × Fd :=
  let fd := s.nextFd
  let proc' := { proc with fds := proc.fds.set fd ⟨oid, cloexec⟩ }
  ({ s.setProc pid proc' with nextFd := fd + 1 }, fd)

/-- Find the lowest unused descriptor `≥ start` by scanning up to `fuel` candidates. -/
def lowestFreeFdFrom (fds : AssocMap Fd FdEntry) (start : Fd) : Nat → Fd
  | 0 => start
  | fuel + 1 =>
    if (fds.get start).isNone then start
    else lowestFreeFdFrom fds (start + 1) fuel

theorem lowestFreeFdFrom_ge (fds : AssocMap Fd FdEntry) (start : Fd) :
    ∀ fuel, start ≤ lowestFreeFdFrom fds start fuel
  | 0 => Nat.le_refl _
  | fuel + 1 => by
    simp only [lowestFreeFdFrom]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (lowestFreeFdFrom_ge fds (start + 1) fuel)

private theorem filter_ge_succ_lt {fds : AssocMap Fd FdEntry} {start : Fd}
    (h : (fds.get start).isSome = true) :
    (fds.filter (fun p => decide (start + 1 ≤ p.1))).length <
    (fds.filter (fun p => decide (start ≤ p.1))).length := by
  have hmem : ∃ e, (start, e) ∈ fds := by
    cases hg : fds.get start with
    | none => rw [hg] at h; cases h
    | some e => exact ⟨e, AssocMap.mem_of_get_some hg⟩
  have hgo : ∀ (xs : List (Fd × FdEntry)),
      (∃ e, (start, e) ∈ xs) →
      (xs.filter (fun p => decide (start + 1 ≤ p.1))).length <
      (xs.filter (fun p => decide (start ≤ p.1))).length := by
    intro xs hx
    induction xs with
    | nil => rcases hx with ⟨_, hm⟩; cases hm
    | cons hd tl ih =>
      rcases hx with ⟨e, hm⟩
      simp only [List.filter]
      by_cases heq : hd.1 = start
      · have h1 : decide (start + 1 ≤ hd.1) = false := by simp [heq]
        have h2 : decide (start ≤ hd.1) = true := by simp [heq]
        rw [h1, h2]
        have hsub : (tl.filter (fun p => decide (start + 1 ≤ p.1))).length ≤
                    (tl.filter (fun p => decide (start ≤ p.1))).length := by
          clear ih heq h1 h2 hm e hd
          induction tl with
          | nil => exact Nat.le_refl 0
          | cons a as iha =>
            simp only [List.filter]
            by_cases ha1 : start + 1 ≤ a.1
            · have ha2 : start ≤ a.1 := Nat.le_trans (Nat.le_succ _) ha1
              simp [ha1, ha2, iha]
            · by_cases ha2 : start ≤ a.1
              · simp [ha1, ha2]; exact Nat.le_trans iha (Nat.le_succ _)
              · simp [ha1, ha2]; exact iha
        simp only [List.length_cons]
        omega
      · rcases List.mem_cons.mp hm with rfl | htl
        · exact absurd rfl heq
        · have ih' := ih ⟨e, htl⟩
          by_cases ha1 : start + 1 ≤ hd.1
          · have ha2 : start ≤ hd.1 := Nat.le_trans (Nat.le_succ _) ha1
            simp [ha1, ha2]; omega
          · by_cases ha2 : start ≤ hd.1
            · simp [ha1, ha2]; omega
            · simp [ha1, ha2]; exact ih'
  exact hgo fds hmem

theorem lowestFreeFdFrom_none (fds : AssocMap Fd FdEntry) (start : Fd) :
    ∀ fuel, (fds.filter (fun p => decide (start ≤ p.1))).length < fuel →
      (fds.get (lowestFreeFdFrom fds start fuel)).isNone = true
  | 0, h => by omega
  | fuel + 1, h => by
    simp only [lowestFreeFdFrom]
    cases hg : fds.get start with
    | none => simp [hg]
    | some _ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      have hlt := filter_ge_succ_lt (fds := fds) (start := start) (by simp [hg])
      exact lowestFreeFdFrom_none fds (start + 1) fuel (by omega)

def allocFdFrom (s : FSState) (pid : Pid) (proc : ProcState) (minFd : Fd)
    (oid : OpenFileId) (cloexec : Bool) : FSState × Fd :=
  let fd := lowestFreeFdFrom proc.fds minFd (proc.fds.length + 1)
  let proc' := { proc with fds := proc.fds.set fd ⟨oid, cloexec⟩ }
  ({ s.setProc pid proc' with nextFd := max s.nextFd (fd + 1) }, fd)

def buildDirEntries (s : FSState) (es : AssocMap String InodeId) : List DirEntry :=
  es.filterMap fun (name, cid) =>
    match s.inodes.get cid with
    | some node => some { name, ino := cid, kind := node.kind }
    | none      => none

def resolveTimespec (arg : TimespecArg) (old now : Timestamp) : Except Errno Timestamp :=
  match arg with
  | .omit   => .ok old
  | .now    => .ok now
  | .set ts => if ts.nsec < NSEC_PER_SEC then .ok ts else .error .EINVAL

/-- Strip trailing `'/'` characters so Linux can distinguish `mkdir("/file/")` (`EEXIST`). -/
def stripTrailingSlashes (raw : String) : String :=
  let rev := raw.toList.reverse.dropWhile (· == '/')
  if rev.isEmpty then "/" else String.ofList rev.reverse

/-! ## Open Helpers (`FSM`) -/

def openExisting (prof : OsProfile) (pid : Pid) (proc : ProcState)
    (ino : InodeId) (flags : OpenFlags) (skipPerm : Bool) : FSM PosixResult := fun s =>
  match s.inodes.get ino with
  | none => [.err s .ENOENT]
  | some node =>
    let truncOnRdonly := flags.trunc && !flags.wantsWrite
    if truncOnRdonly && !prof.traits.openRdonlyTruncAllowed && node.kind == .file then
      [.unspecified "POSIX: O_TRUNC with O_RDONLY is unspecified"]
    else
      let permW := flags.wantsWrite || flags.trunc
      let needPerm := !skipPerm
      let errs : List (Errno × Bool) :=
        [ (.ENOTDIR, flags.directory && node.kind != .dir)
        , (.EISDIR,  node.kind == .dir && (flags.wantsWrite || flags.trunc))
        , (.EACCES,  needPerm && !checkPerm proc node flags.wantsRead permW false) ]
      (do
        FSM.checkErrors prof errs
        let s0 ← FSM.get
        let s1 :=
          if flags.trunc then
            match node.data with
            | .file _ =>
              let (st, ts) := s0.tickClock
              let m' := clearSetidOnWrite proc node
              st.setInode ino { node with mode := m', data := .file [], mtime := ts, ctime := ts }
            | _ => s0
          else s0
        let ofd : OpenFileDesc :=
          { ino      := ino
            offset   := 0
            canRead  := flags.wantsRead
            canWrite := flags.wantsWrite
            append   := flags.append
            dirPos   := 0
            nonblock := flags.nonblock
            sync     := flags.sync }
        let oid := s1.nextOfd
        let s2 : FSState :=
          { s1 with
              openFiles := s1.openFiles.set oid ofd
              nextOfd   := oid + 1 }
        let (s3, fd) := allocFd s2 pid proc oid flags.cloexec
        FSM.put s3
        FSM.pure (PosixResult.okFd fd)) s

/-- Create a brand-new regular file in `parent` under `name`, then open it directly
(POSIX.1-2024 creator permission bypass: `flags.wantsRead`/`flags.wantsWrite` apply
even if `mode` is `0o444` or `0o000`). -/
def createAndOpen (prof : OsProfile) (pid : Pid) (proc : ProcState)
    (parent : InodeId) (name : String) (flags : OpenFlags) (mode : UInt32) : FSM PosixResult := fun s =>
  if !isValidComponent name then [.err s .EINVAL]
  else if flags.directory then [.err s .ENOTDIR]
  else
    match s.inodes.get parent with
    | some pnode =>
      match pnode.data with
      | .dir pp es =>
        if !s.isLinkedDir parent then [.err s .ENOENT]
        else if !checkPerm proc pnode false true false then [.err s .EACCES]
        else
          let (st, ts) := s.tickClock
          let (newGid, effMode) := inheritCreateGidAndMode prof.traits proc pnode false mode
          let newIno := st.nextIno
          let newNode : Inode := ⟨.file, effMode, proc.uid, newGid, .file [], ts, ts, ts, []⟩
          let s1 : FSState :=
            { st with
                inodes  := (st.inodes.set newIno newNode).set parent
                             { pnode with data := .dir pp (es.set name newIno), mtime := ts, ctime := ts }
                nextIno := newIno + 1 }
          let ofd : OpenFileDesc :=
            { ino      := newIno
              offset   := 0
              canRead  := flags.wantsRead
              canWrite := flags.wantsWrite
              append   := flags.append
              dirPos   := 0
              nonblock := flags.nonblock
              sync     := flags.sync }
          let oid := s1.nextOfd
          let s2 : FSState :=
            { s1 with
                openFiles := s1.openFiles.set oid ofd
                nextOfd   := oid + 1 }
          let (s3, fd) := allocFd s2 pid proc oid flags.cloexec
          [.ok s3 (.okFd fd)]
      | _ => [.err s .ENOTDIR]
    | none => [.err s .ENOTDIR]

/-- Recursive `open` with `O_CREAT` following dangling symlinks with a **single shared**
symlink-expansion fuel budget (`SYMLOOP_MAX = 40`). -/
def openCreatAux (prof : OsProfile) (pid : Pid) (proc : ProcState)
    (baseDir : InodeId) (raw : String) (flags : OpenFlags) (mode : UInt32) :
    Nat → FSM PosixResult
  | 0 => FSM.raise .ELOOP
  | fuel + 1 => fun s =>
    match resolveParentAtFuel prof.traits s proc baseDir raw (fuel + 1) with
    | .error .EBUSY =>
      if flags.excl then [.err s .EEXIST]
      else openExisting prof pid proc FSState.rootIno flags false s
    | .error e => [.err s e]
    | .ok (parent, name, trailingSlash, remFuel) =>
      if trailingSlash then
        if flags.excl then [.err s .EEXIST]
        else
          match resolveAtFuel prof.traits s proc baseDir raw true remFuel with
          | .ok (ino, _) => openExisting prof pid proc ino flags false s
          | .error .ENOENT => prof.traits.openCreatTrailingSlashErrnos.map (.err s)
          | .error e => [.err s e]
      else if name == "." || name == ".." then
        if flags.excl then [.err s .EEXIST]
        else
          match resolveAtFuel prof.traits s proc baseDir raw true remFuel with
          | .error e => [.err s e]
          | .ok (ino, _) => openExisting prof pid proc ino flags false s
      else
        match s.inodes.get parent with
        | some pnode =>
          match pnode.data with
          | .dir _ es =>
            if !checkPerm proc pnode false false true then [.err s .EACCES]
            else
              match es.get name with
              | none =>
                if flags.directory then [.err s .ENOENT]
                else createAndOpen prof pid proc parent name flags mode s
              | some child =>
                if flags.excl then [.err s .EEXIST]
                else
                  match s.inodes.get child with
                  | none => createAndOpen prof pid proc parent name flags mode s
                  | some ⟨.symlink, _, _, _, .symlink target, _, _, _, _⟩ =>
                    if flags.noFollow then [.err s .ELOOP]
                    else
                      match remFuel with
                      | 0 => [.err s .ELOOP]
                      | rf + 1 =>
                        let nextBase := if target.startsWith "/" then FSState.rootIno else parent
                        openCreatAux prof pid proc nextBase target flags mode (min rf fuel) s
                  | some _ =>
                    openExisting prof pid proc child flags false s
          | _ => [.err s .ENOTDIR]
        | none => [.err s .ENOTDIR]


end BashLean.PosixFS
