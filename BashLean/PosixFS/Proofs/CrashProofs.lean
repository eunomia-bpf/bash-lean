-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Crash
import BashLean.PosixFS.Proofs.Invariants

/-!
# Crash-Consistency Preservation & Durability Witness Theorems

Proves:
- `CrashStep_preserves_wf`: every `CrashStep` transition preserves `CrashState.WF`.
- `fsync_file_without_parent_dir_can_vanish`: concrete witness showing that calling
  `fsync` on a newly created regular file without `fsync`ing its parent directory
  persists the inode data in `durable` while leaving the directory entry absent
  after an immediate crash.
- `fsync_dir_persists_created_entry_across_crash`: after `flushDir rootIno`,
  both the directory entry and the newly created file inode survive a crash.
- `osync_write_persists_inode_across_crash`: `O_SYNC` writes persist the updated
  regular file inode directly across an immediate crash.
-/

namespace BashLean.PosixFS.Proofs

theorem CrashStep_preserves_wf {prof : OsProfile} {cs cs' : CrashState}
    {pid : Pid} {op : Option PosixOp} {res : PosixResult}
    (hwf : cs.WF) (hstep : CrashStep prof cs pid op res cs') : cs'.WF := by
  cases hstep with
  | normal hs =>
    exact ⟨stepPosix_preserves_wf hwf.1 hs, hwf.2.1, hwf.2.2.1, hwf.2.2.2⟩
  | fsyncFileBarrier _ _ _ _ _ _ =>
    exact CrashState.flushFileInode_wf hwf _
  | fdatasyncBarrier _ _ _ _ _ _ =>
    exact CrashState.flushFileInode_wf hwf _
  | fsyncDirBarrier _ _ _ _ _ _ =>
    exact CrashState.flushDir_wf hwf _
  | osyncWriteBarrier hs _ _ _ _ =>
    have hl' := stepPosix_preserves_wf hwf.1 hs
    have hfl := CrashState.flushFileInode_wf (cs := ⟨_, cs.durable⟩) ⟨hl', hwf.2.1, hwf.2.2.1, hwf.2.2.2⟩
    exact ⟨hl', (hfl _).2.1, (hfl _).2.2.1, (hfl _).2.2.2⟩
  | osyncPwriteBarrier hs _ _ _ _ =>
    have hl' := stepPosix_preserves_wf hwf.1 hs
    have hfl := CrashState.flushFileInode_wf (cs := ⟨_, cs.durable⟩) ⟨hl', hwf.2.1, hwf.2.2.1, hwf.2.2.2⟩
    exact ⟨hl', (hfl _).2.1, (hfl _).2.2.1, (hfl _).2.2.2⟩
  | syncAll =>
    exact ⟨hwf.1, CrashState.recover_wf hwf.1, rfl, rfl⟩
  | crash =>
    exact ⟨CrashState.recover_wf hwf.2.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2⟩

/-- `O_SYNC`/`O_DSYNC` write commits the updated regular `.file` inode to `durable`
    so it survives an immediate crash. -/
theorem osync_write_persists_inode_across_crash {cs : CrashState} {live' : FSState}
    {ino : InodeId} {node : Inode}
    (hlive : live'.inodes.get ino = some node)
    (hfile : node.kind = .file)
    (hdur : (match cs.durable.inodes.get ino with | some old => old.kind == .file | none => true) = true) :
    (CrashState.recover ({ cs with live := live' }.flushFileInode ino).durable).inodes.get ino = some node :=
  fsync_persists_inode_across_crash { cs with live := live' } ino node hlive hfile hdur

/-- Concrete witness: creating `"orphan.txt"` in `/`, writing `b"hi"`, calling `fsync`
    on the file fd (without calling `fsync` on `/`), and crashing leaves inode `1`
    present in `durable.inodes` with bytes `[0x68, 0x69]`, while the directory entry
    `("orphan.txt", 1)` in `/` vanishes! -/
theorem fsync_file_without_parent_dir_can_vanish :
    let node : Inode :=
      { kind := .file, mode := 0x01A4, uid := 0, gid := 0
        data := .file [0x68, 0x69]
        atime := ⟨2, 0⟩, mtime := ⟨2, 0⟩, ctime := ⟨2, 0⟩, xattrs := [] }
    let live1 : FSState :=
      { FSState.init with
          inodes := (FSState.init.inodes.set 1 node).set FSState.rootIno
            { kind := .dir, mode := 0x01ED, uid := 0, gid := 0
              data := .dir (some FSState.rootIno) [("orphan.txt", 1)]
              atime := ⟨1, 0⟩, mtime := ⟨2, 0⟩, ctime := ⟨2, 0⟩, xattrs := [] }
          nextIno := 2
          clock := ⟨2, 0⟩ }
    let cs : CrashState := { live := live1, durable := FSState.init }
    let after := CrashState.recover (cs.flushFileInode 1).durable
    after.inodes.get 1 = some node ∧
    ¬ after.HasDirEntry FSState.rootIno "orphan.txt" 1 := by
  refine ⟨?_, ?_⟩
  · decide
  · rintro ⟨m, u, g, p, es, a, mt, ct, xa, hroot, hmem⟩
    have h0 :
        (CrashState.recover
          (({ live := { FSState.init with
                          inodes := (FSState.init.inodes.set 1
                            { kind := .file, mode := 0x01A4, uid := 0, gid := 0
                              data := .file [0x68, 0x69]
                              atime := ⟨2, 0⟩, mtime := ⟨2, 0⟩, ctime := ⟨2, 0⟩, xattrs := [] }).set FSState.rootIno
                            { kind := .dir, mode := 0x01ED, uid := 0, gid := 0
                              data := .dir (some FSState.rootIno) [("orphan.txt", 1)]
                              atime := ⟨1, 0⟩, mtime := ⟨2, 0⟩, ctime := ⟨2, 0⟩, xattrs := [] }
                          nextIno := 2
                          clock := ⟨2, 0⟩ },
              durable := FSState.init } : CrashState).flushFileInode 1).durable).inodes.get FSState.rootIno =
          some ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩ := by
      decide
    rw [h0] at hroot
    simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hroot
    rcases hroot with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
    cases hmem

/-- Continuing the exact witness from `fsync_file_without_parent_dir_can_vanish`:
    flushing the parent directory `/` via `flushDir rootIno` makes BOTH the entry
    `("orphan.txt", 1)` and inode `1` survive an immediate crash. -/
theorem fsync_dir_persists_created_entry_across_crash :
    let node : Inode :=
      { kind := .file, mode := 0x01A4, uid := 0, gid := 0
        data := .file [0x68, 0x69]
        atime := ⟨2, 0⟩, mtime := ⟨2, 0⟩, ctime := ⟨2, 0⟩, xattrs := [] }
    let live1 : FSState :=
      { FSState.init with
          inodes := (FSState.init.inodes.set 1 node).set FSState.rootIno
            { kind := .dir, mode := 0x01ED, uid := 0, gid := 0
              data := .dir (some FSState.rootIno) [("orphan.txt", 1)]
              atime := ⟨1, 0⟩, mtime := ⟨2, 0⟩, ctime := ⟨2, 0⟩, xattrs := [] }
          nextIno := 2
          clock := ⟨2, 0⟩ }
    let cs : CrashState := { live := live1, durable := FSState.init }
    let after := CrashState.recover (cs.flushDir FSState.rootIno).durable
    after.inodes.get 1 = some node ∧
    after.HasDirEntry FSState.rootIno "orphan.txt" 1 := by
  refine ⟨?_, ?_⟩
  · decide
  · refine ⟨0x01ED, 0, 0, some FSState.rootIno, [("orphan.txt", 1)], ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, [], ?_, ?_⟩
    · decide
    · decide

end BashLean.PosixFS.Proofs
