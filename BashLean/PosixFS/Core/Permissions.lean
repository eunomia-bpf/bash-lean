-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Core.State

/-!
# POSIX.1-2024 Permission, Supplementary Group, Sticky Bit, and Set-ID Semantics

Implements:
- `inGroup`: effective `gid` + supplementary `groups` membership
- `checkPerm`: exact 3-bit triplet selection (owner → group → other, NO fallthrough)
  and root (`uid = 0`) bypass (execute on non-directories still requires at least one `+x` bit)
- `checkSticky`: `OsTraits`-parameterized restricted deletion (`S_ISVTX`, `0o1000`)
- `applyUmask`: masks newly created file/dir mode bits
- `clearSetidOnWrite`: non-root write/truncate clears `S_ISUID` (and `S_ISGID` if `S_IXGRP`)
- `clearSetidOnChown`: `chown` on regular files clears `S_ISUID` (and `S_ISGID` if `S_IXGRP`)
- `effectiveChmodMode`: non-root `chmod` strips `S_ISGID` when caller is not in file's group
- `inheritCreateGidAndMode`: handles parent dir `S_ISGID` gid/mode inheritance and OS traits
-/

namespace BashLean.PosixFS

def inGroup (proc : ProcState) (g : Gid) : Bool :=
  proc.gid == g || proc.groups.contains g

def checkPerm (proc : ProcState) (node : Inode) (wantR wantW wantX : Bool) : Bool :=
  if proc.uid == 0 then
    if wantX && node.kind != .dir then
      (node.mode &&& Mode.ANY_EXEC) != 0
    else
      true
  else
    let shift : UInt32 :=
      if proc.uid == node.uid then 6
      else if inGroup proc node.gid then 3
      else 0
    let bits := (node.mode >>> shift) &&& 7
    let canR := (bits &&& 4) != 0
    let canW := (bits &&& 2) != 0
    let canX := (bits &&& 1) != 0
    (!wantR || canR) && (!wantW || canW) && (!wantX || canX)

def checkSticky (traits : OsTraits) (proc : ProcState) (dirNode targetNode : Inode) : Bool :=
  (dirNode.mode &&& Mode.S_ISVTX) == 0 ||
  proc.uid == 0 ||
  proc.uid == dirNode.uid ||
  proc.uid == targetNode.uid ||
  (traits.stickyAllowsWritable && checkPerm proc targetNode false true false)

def applyUmask (mode umask : UInt32) : UInt32 :=
  (mode &&& Mode.PERM_MASK) &&& (~~~(umask &&& Mode.RWX_MASK))

/-- Clear `S_ISUID` (and `S_ISGID` when `S_IXGRP` is set) on non-root write/truncate of regular files. -/
def clearSetidOnWrite (proc : ProcState) (node : Inode) : UInt32 :=
  if proc.uid == 0 || node.kind != .file then
    node.mode
  else
    let m1 := node.mode &&& (~~~Mode.S_ISUID)
    if (node.mode &&& Mode.S_IXGRP) != 0 then
      m1 &&& (~~~Mode.S_ISGID)
    else
      m1

/-- POSIX.1-2024 / Linux `chown`: on regular files, clear `S_ISUID`, and clear
`S_ISGID` when `S_IXGRP` is set (preserving mandatory-locking non-group-exec `S_ISGID`).
Applied unconditionally on successful `chown`/`fchown`/`fchownat`, matching Linux `chown_common`. -/
def clearSetidOnChown (node : Inode) : UInt32 :=
  if node.kind != .file then
    node.mode
  else
    let m1 := node.mode &&& (~~~Mode.S_ISUID)
    if (node.mode &&& Mode.S_IXGRP) != 0 then
      m1 &&& (~~~Mode.S_ISGID)
    else
      m1

/-- Non-root `chmod` clears `S_ISGID` if the caller is not in the file's owning group. -/
def effectiveChmodMode (proc : ProcState) (node : Inode) (rawMode : UInt32) : UInt32 :=
  let m := rawMode &&& Mode.PERM_MASK
  if proc.uid != 0 && !inGroup proc node.gid then
    m &&& (~~~Mode.S_ISGID)
  else
    m

/-- Determine `(gid, mode)` for a newly created file or directory, accounting for
parent `S_ISGID`, `OsTraits.groupFromParentDir`, and non-member `S_ISGID` stripping. -/
def inheritCreateGidAndMode (traits : OsTraits) (proc : ProcState) (parent : Inode)
    (isDir : Bool) (rawMode : UInt32) : Gid × UInt32 :=
  let parentHasSgid := (parent.mode &&& Mode.S_ISGID) != 0
  let gid :=
    if parentHasSgid || traits.groupFromParentDir then parent.gid
    else proc.gid
  let baseMode := applyUmask rawMode proc.umask
  let mode :=
    if isDir then
      if parentHasSgid then baseMode ||| Mode.S_ISGID else baseMode
    else
      if proc.uid != 0 && !inGroup proc gid then
        baseMode &&& (~~~Mode.S_ISGID)
      else
        baseMode
  (gid, mode)

theorem checkPerm_root_dir (proc : ProcState) (node : Inode) (r w x : Bool)
    (hroot : proc.uid = 0) (hdir : node.kind = .dir) :
    checkPerm proc node r w x = true := by
  simp [checkPerm, hroot, hdir]

theorem checkPerm_owner_no_fallthrough :
    let proc : ProcState := ⟨1000, 1000, 0, 0, [], []⟩
    let node : Inode := ⟨.file, 0x003F, 1000, 1000, .file [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩
    checkPerm proc node true false false = false := by
  decide

theorem checkPerm_supp_group :
    let proc : ProcState := ⟨1000, 2000, 0, 0, [], [3000]⟩
    let node : Inode := ⟨.file, 0x0020, 9999, 3000, .file [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩
    checkPerm proc node true false false = true := by
  decide

theorem checkSticky_root (traits : OsTraits) (proc : ProcState) (d t : Inode)
    (hroot : proc.uid = 0) :
    checkSticky traits proc d t = true := by
  simp [checkSticky, hroot]

theorem checkSticky_owner (traits : OsTraits) (proc : ProcState) (d t : Inode)
    (hown : proc.uid = t.uid) :
    checkSticky traits proc d t = true := by
  simp [checkSticky, hown]

theorem effectiveChmodMode_clears_sgid_nonmember (proc : ProcState) (node : Inode) (rawMode : UInt32)
    (hnonroot : proc.uid ≠ 0) (hnotmem : inGroup proc node.gid = false) :
    (effectiveChmodMode proc node rawMode &&& Mode.S_ISGID) = 0 := by
  unfold effectiveChmodMode Mode.S_ISGID
  have hb : ((proc.uid != 0) && !inGroup proc node.gid) = true := by
    simp [hnonroot, hnotmem]
  simp only [hb, ↓reduceIte]
  rw [UInt32.and_assoc]
  have hzero : (~~~(0x0400 : UInt32) &&& (0x0400 : UInt32)) = 0 := by decide
  rw [hzero, UInt32.and_zero]

theorem clearSetidOnWrite_nonroot_clears_suid (proc : ProcState) (node : Inode)
    (hnonroot : proc.uid ≠ 0) (hfile : node.kind = .file) :
    (clearSetidOnWrite proc node &&& Mode.S_ISUID) = 0 := by
  unfold clearSetidOnWrite Mode.S_ISUID
  have hb : (proc.uid == 0 || node.kind != ObjKind.file) = false := by
    simp [hnonroot, hfile]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  split
  · rw [UInt32.and_assoc]
    have h1 : (~~~Mode.S_ISGID &&& (0x0800 : UInt32)) = (0x0800 : UInt32) := by decide
    rw [h1, UInt32.and_assoc]
    have h2 : (~~~(0x0800 : UInt32) &&& (0x0800 : UInt32)) = 0 := by decide
    rw [h2, UInt32.and_zero]
  · rw [UInt32.and_assoc]
    have h2 : (~~~(0x0800 : UInt32) &&& (0x0800 : UInt32)) = 0 := by decide
    rw [h2, UInt32.and_zero]

end BashLean.PosixFS
