-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Core.AssocMap
import BashLean.PosixFS.Core.Types

/-!
# POSIX.1-2024 Filesystem State and Structural Invariant

Clean-room specification with three distinct identity spaces:
- `InodeId`: filesystem objects (files, directories, symlinks) with timestamps & extended attributes
- `OpenFileId`: open file descriptions (shared offset, access mode, append flag, directory cursor)
- `Fd`: per-process file descriptors (`FdEntry` pairing `OpenFileId` with `O_CLOEXEC`)

`FSState.WF` enforces:
- Monotonic `clock` is valid (`nsec < 10^9`)
- Root directory `0` exists with `parent = some 0`
- Every inode has matching `kind`/`data`, valid timestamps, and ID `< nextIno`
- Every directory entry has a valid component name and points to an existing inode
- No directory has more than one incoming directory entry (files/symlinks may be hard-linked)
- Every *named* directory's stored `parent` agrees with the directory naming it
  (unlinked/replaced directories retain their stored `parent` so open `cwd`/fds resolve `..`)
- Every stored directory `parent` exists, and the parent graph is acyclic (`dir_acyclic`)
- Open file descriptions reference existing inodes and have ID `< nextOfd`
- Process `cwd` references an existing directory and fds reference existing OFDs with ID `< nextFd`
- Every advisory lock references an existing inode and no two locks on the same inode conflict
  (`locks_consistent`)
-/

namespace BashLean.PosixFS

/-! ## Inode, Open File Description, Process, and Filesystem State -/

inductive InodeData where
  | file    (data : List UInt8)
  | dir     (parent : Option InodeId) (entries : AssocMap String InodeId)
  | symlink (target : String)
  deriving DecidableEq, Repr

structure Inode where
  kind   : ObjKind
  mode   : UInt32
  uid    : Uid
  gid    : Gid
  data   : InodeData
  atime  : Timestamp := ⟨1, 0⟩
  mtime  : Timestamp := ⟨1, 0⟩
  ctime  : Timestamp := ⟨1, 0⟩
  xattrs : AssocMap String (List UInt8) := []
  deriving DecidableEq, Repr

namespace Inode

def kindMatchesData (n : Inode) : Prop :=
  match n.kind, n.data with
  | .file,    .file _    => True
  | .dir,     .dir _ _   => True
  | .symlink, .symlink _ => True
  | _,        _          => False

def timestampsValid (n : Inode) : Prop :=
  n.atime.valid ∧ n.mtime.valid ∧ n.ctime.valid

def size (n : Inode) : Nat :=
  match n.data with
  | .file bs    => bs.length
  | .dir _ _    => 0
  | .symlink t  => t.utf8ByteSize

def isDir (n : Inode) : Bool := n.kind == .dir

end Inode

structure OpenFileDesc where
  ino      : InodeId
  offset   : Nat
  canRead  : Bool
  canWrite : Bool
  append   : Bool
  dirPos   : Nat := 0
  nonblock : Bool := false
  sync     : Bool := false
  deriving DecidableEq, Repr

structure FdEntry where
  ofd     : OpenFileId
  cloexec : Bool := false
  deriving DecidableEq, Repr

structure ProcState where
  uid    : Uid
  gid    : Gid
  umask  : UInt32
  cwd    : InodeId
  fds    : AssocMap Fd FdEntry
  groups : List Gid := []
  deriving DecidableEq, Repr

structure FSState where
  inodes    : AssocMap InodeId Inode
  openFiles : AssocMap OpenFileId OpenFileDesc
  procs     : AssocMap Pid ProcState
  locks     : List (InodeId × PosixLock)
  nextIno   : Nat
  nextOfd   : Nat
  nextFd    : Nat
  clock     : Timestamp := ⟨1, 0⟩
  deriving DecidableEq, Repr

namespace FSState

def rootIno : InodeId := 0

def init : FSState :=
  { inodes    := [(0, ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩)] -- 0o755
    openFiles := []
    procs     := [(1, ⟨0, 0, 0x0012, 0, [], []⟩)] -- pid 1, root, umask 0o022
    locks     := []
    nextIno   := 1
    nextOfd   := 1
    nextFd    := 3
    clock     := ⟨1, 0⟩ }

/-- Predicate: directory `d` currently has an entry `(name, child)` in `s`. -/
def HasDirEntry (s : FSState) (d : InodeId) (name : String) (child : InodeId) : Prop :=
  ∃ m u g p es at_ mt_ ct_ xa,
    s.inodes.get d = some ⟨.dir, m, u, g, .dir p es, at_, mt_, ct_, xa⟩ ∧
    es.get name = some child

/-- Predicate: inode `i` is a directory with stored parent `p`. -/
def IsDirWithParent (s : FSState) (i : InodeId) (p : Option InodeId) : Prop :=
  ∃ m u g es at_ mt_ ct_ xa,
    s.inodes.get i = some ⟨.dir, m, u, g, .dir p es, at_, mt_, ct_, xa⟩

def dirEntries (s : FSState) (ino : InodeId) : Option (AssocMap String InodeId) :=
  match s.inodes.get ino with
  | some ⟨.dir, _, _, _, .dir _ es, _, _, _, _⟩ => some es
  | _ => none

def dirParent (s : FSState) (ino : InodeId) : Option InodeId :=
  match s.inodes.get ino with
  | some ⟨.dir, _, _, _, .dir p _, _, _, _, _⟩ => p
  | _ => none

private def countEntriesIn (es : AssocMap String InodeId) (target : InodeId) : Nat :=
  es.foldl (fun acc (_, cid) => if cid == target then acc + 1 else acc) 0

private def countSubdirsIn (s : FSState) (es : AssocMap String InodeId) : Nat :=
  es.foldl (fun acc (_, cid) =>
    match s.inodes.get cid with
    | some ⟨.dir, _, _, _, .dir _ _, _, _, _, _⟩ => acc + 1
    | _ => acc) 0

def incomingLinks (s : FSState) (target : InodeId) : Nat :=
  s.inodes.foldl (fun acc (_, node) =>
    match node.data with
    | .dir _ des => acc + countEntriesIn des target
    | _ => acc) 0

/-- Returns `true` iff directory `d` is `/` or currently linked from some directory entry.
Linux returns `ENOENT` when creating new entries inside an unlinked (`rmdir`'d) directory. -/
def isLinkedDir (s : FSState) (d : InodeId) : Bool :=
  d == rootIno || s.incomingLinks d > 0

/-- Count how many open file descriptors across all processes currently reference `oid`.
Used by `close`/`dup2`/`execve` to release `F_OFD_SETLK` locks only when the last fd closes. -/
def ofdRefCount (s : FSState) (oid : OpenFileId) : Nat :=
  s.procs.foldl (fun acc (_, p) =>
    acc + p.fds.foldl (fun n (_, fe) => if fe.ofd == oid then n + 1 else n) 0) 0

/-- Observable POSIX `st_nlink` for an inode.
- Files and symlinks: count of directory entries pointing to `target`.
- Directories: `2 + (# child subdirectories)` if root or named; `0` if detached. -/
def linkCount (s : FSState) (target : InodeId) : Nat :=
  match s.inodes.get target with
  | none => 0
  | some ⟨.dir, _, _, _, .dir _ es, _, _, _, _⟩ =>
    if target == rootIno || s.incomingLinks target > 0 then 2 + countSubdirsIn s es else 0
  | some _ =>
    s.incomingLinks target

def statOf (s : FSState) (ino : InodeId) : Option Stat :=
  match s.inodes.get ino with
  | none => none
  | some n =>
    some { ino   := ino
           kind  := n.kind
           mode  := n.mode
           nlink := s.linkCount ino
           uid   := n.uid
           gid   := n.gid
           size  := n.size
           atime := n.atime
           mtime := n.mtime
           ctime := n.ctime }

/-! ## Well-Formedness Invariant -/

structure WF (s : FSState) : Prop where
  clock_valid : s.clock.valid
  root_exists :
    ∃ m u g es at_ mt_ ct_ xa,
      s.inodes.get rootIno = some ⟨.dir, m, u, g, .dir (some rootIno) es, at_, mt_, ct_, xa⟩
  inodes_wf :
    ∀ i node, s.inodes.get i = some node →
      node.kindMatchesData ∧ node.timestampsValid ∧ i < s.nextIno
  entries_wf :
    ∀ d name child, s.HasDirEntry d name child →
      isValidComponent name = true ∧ (s.inodes.get child).isSome = true
  dir_single_parent :
    ∀ d₁ n₁ d₂ n₂ c,
      s.HasDirEntry d₁ n₁ c →
      s.HasDirEntry d₂ n₂ c →
      (∃ p, s.IsDirWithParent c p) →
      d₁ = d₂ ∧ n₁ = n₂
  named_dir_parent_agrees :
    ∀ d name c p,
      s.HasDirEntry d name c →
      s.IsDirWithParent c p →
      p = some d
  dir_parent_exists :
    ∀ c p, s.IsDirWithParent c (some p) → (s.inodes.get p).isSome = true
  dir_acyclic :
    ∃ depth : InodeId → Nat,
      ∀ c p, c ≠ rootIno → s.IsDirWithParent c (some p) → depth p < depth c
  ofds_wf :
    ∀ oid ofd, s.openFiles.get oid = some ofd →
      oid < s.nextOfd ∧ (s.inodes.get ofd.ino).isSome = true
  procs_wf :
    ∀ pid proc, s.procs.get pid = some proc →
      (∃ p, s.IsDirWithParent proc.cwd p) ∧
      (∀ fd fe, proc.fds.get fd = some fe →
        fd < s.nextFd ∧ (s.openFiles.get fe.ofd).isSome = true)
  locks_wf :
    ∀ entry ∈ s.locks, (s.inodes.get entry.1).isSome = true
  locks_consistent :
    ∀ l₁ ∈ s.locks, ∀ l₂ ∈ s.locks, l₁.1 = l₂.1 → locksConflict l₁.2 l₂.2 = false

theorem init_wf : init.WF where
  clock_valid := by unfold init Timestamp.valid NSEC_PER_SEC; decide
  root_exists := ⟨0x01ED, 0, 0, [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, [], rfl⟩
  inodes_wf := by
    intro i node h
    simp only [init, AssocMap.get] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      have hi : i = 0 := by
        rename_i hb; exact (beq_iff_eq.mp hb).symm
      subst hi
      exact ⟨trivial, ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, by decide⟩
    · cases h
  entries_wf := by
    intro d name child ⟨_, _, _, _, es, _, _, _, _, hd, he⟩
    simp only [init, AssocMap.get] at hd
    split at hd
    · simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hd
      rcases hd with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
      cases he
    · cases hd
  dir_single_parent := by
    intro _ _ _ _ _ ⟨_, _, _, _, es, _, _, _, _, hd, he⟩ _ _
    simp only [init, AssocMap.get] at hd
    split at hd
    · simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hd
      rcases hd with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
      cases he
    · cases hd
  named_dir_parent_agrees := by
    intro _ _ _ _ ⟨_, _, _, _, es, _, _, _, _, hd, he⟩ _
    simp only [init, AssocMap.get] at hd
    split at hd
    · simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hd
      rcases hd with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
      cases he
    · cases hd
  dir_parent_exists := by
    intro c p ⟨_, _, _, _, _, _, _, _, hc⟩
    simp only [init, AssocMap.get] at hc
    split at hc
    · simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hc
      rcases hc with ⟨_, _, _, _, ⟨hp, _⟩, _, _, _, _⟩
      subst hp; rfl
    · cases hc
  dir_acyclic := by
    refine ⟨fun _ => 0, ?_⟩
    intro c _ hne ⟨_, _, _, _, _, _, _, _, hc⟩
    simp only [init, AssocMap.get] at hc
    split at hc
    · rename_i hb
      have : c = 0 := (beq_iff_eq.mp hb).symm
      exact absurd this hne
    · cases hc
  ofds_wf := by intro _ _ h; cases h
  procs_wf := by
    intro pid proc h
    simp only [init, AssocMap.get] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨⟨some 0, 0x01ED, 0, 0, [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, [], rfl⟩, fun _ _ hf => by cases hf⟩
    · cases h
  locks_wf := by intro _ h; cases h
  locks_consistent := by intro _ h; cases h

/-! ## Pure State-Update Helpers -/

def setInode (s : FSState) (ino : InodeId) (node : Inode) : FSState :=
  { s with inodes := s.inodes.set ino node }

def setOfd (s : FSState) (oid : OpenFileId) (ofd : OpenFileDesc) : FSState :=
  { s with openFiles := s.openFiles.set oid ofd }

def setProc (s : FSState) (pid : Pid) (proc : ProcState) : FSState :=
  { s with procs := s.procs.set pid proc }

def setLocks (s : FSState) (locks : List (InodeId × PosixLock)) : FSState :=
  { s with locks := locks }

def tickClock (s : FSState) : FSState × Timestamp :=
  let t := s.clock.tick
  ({ s with clock := t }, t)

end FSState

end BashLean.PosixFS
