-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Proofs.Invariants.RenameAt

namespace BashLean.PosixFS.Proofs

theorem read_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd : Fd} {len : Nat} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalOp prof pid (.read fd len) s) : s'.WF := by
  dsimp only [evalOp] at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    cases hf : lookupFd s proc fd with
    | error _ => simp [hf] at h
    | ok q =>
      rcases q with ⟨oid, ofd, node⟩
      have hofd := (lookupFd_ok_spec hf).1
      simp only [hf] at h
      by_cases hcr : (!ofd.canRead) = true
      · simp [hcr] at h
      · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at h
        cases hd : node.data with
        | dir _ _ => simp [hd] at h
        | symlink _ => simp [hd] at h
        | file bs =>
          simp only [hd, List.mem_singleton, Outcome.ok.injEq] at h
          rcases h with ⟨hs', _⟩; subst hs'
          exact setOfd_wf_of_get hwf hofd rfl

theorem write_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd : Fd} {data : List UInt8} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalOp prof pid (.write fd data) s) : s'.WF := by
  dsimp only [evalOp] at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    cases hf : lookupFd s proc fd with
    | error _ => simp [hf] at h
    | ok q =>
      rcases q with ⟨oid, ofd, node⟩
      have ⟨hofd, hino⟩ := lookupFd_ok_spec hf
      simp only [hf] at h
      by_cases hcw : (!ofd.canWrite) = true
      · simp [hcw] at h
      · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h
        cases hd : node.data with
        | dir _ _ => simp [hd] at h
        | symlink _ => simp [hd] at h
        | file bs =>
          simp only [hd, List.mem_singleton, Outcome.ok.injEq] at h
          rcases h with ⟨hs', _⟩; subst hs'
          have hwf0 := FSState.tickClock_wf hwf
          have hts := Timestamp.tick_valid s.clock
          have hkind := kind_eq_file_of_data (hwf.inodes_wf ofd.ino node hino).1 hd
          have hcts := (hwf.inodes_wf ofd.ino node hino).2.1
          have hwf1 := FSState.setNonDirInode_wf hwf0 hino (by simp [hkind]) (by simp [hkind])
            (by simp [Inode.kindMatchesData, hkind])
            (show ({ node with mode := clearSetidOnWrite proc node,
                                data := .file (writeAtOffset bs (if ofd.append then bs.length else ofd.offset) data),
                                mtime := s.tickClock.2, ctime := s.tickClock.2 } : Inode).timestampsValid
              from ⟨hcts.1, hts, hts⟩)
          exact setOfd_wf_of_get hwf1 hofd rfl

theorem pwrite_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd : Fd} {off : Int} {data : List UInt8} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalOp prof pid (.pwrite fd off data) s) : s'.WF := by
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
        rcases q with ⟨oid, ofd, node⟩
        have hino := (lookupFd_ok_spec hf).2
        simp only [hf] at h
        split at h
        · simp at h
        · cases hd : node.data with
          | file bs =>
            simp only [hd, List.mem_singleton, Outcome.ok.injEq] at h
            rcases h with ⟨hs', _⟩; subst hs'
            have hwf0 := FSState.tickClock_wf hwf
            have hts := Timestamp.tick_valid s.clock
            have hkind := kind_eq_file_of_data (hwf.inodes_wf ofd.ino node hino).1 hd
            have hcts := (hwf.inodes_wf ofd.ino node hino).2.1
            exact FSState.setNonDirInode_wf hwf0 hino (by simp [hkind]) (by simp [hkind])
              (by simp [Inode.kindMatchesData, hkind]) ⟨hcts.1, hts, hts⟩
          | dir _ _ => simp [hd] at h
          | symlink _ => simp [hd] at h

theorem lseek_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd : Fd} {whence : SeekWhence} {off : Int} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalOp prof pid (.lseek fd whence off) s) : s'.WF := by
  dsimp only [evalOp] at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    cases hf : lookupFd s proc fd with
    | error _ => simp [hf] at h
    | ok q =>
      rcases q with ⟨oid, ofd, node⟩
      have hofd := (lookupFd_ok_spec hf).1
      simp only [hf] at h
      cases whence <;> dsimp only at h
      · split at h
        · simp at h
        · simp only [List.mem_singleton, Outcome.ok.injEq] at h
          rcases h with ⟨hs', _⟩; subst hs'; exact setOfd_wf_of_get hwf hofd rfl
      · split at h
        · simp at h
        · simp only [List.mem_singleton, Outcome.ok.injEq] at h
          rcases h with ⟨hs', _⟩; subst hs'; exact setOfd_wf_of_get hwf hofd rfl
      · split at h
        · simp at h
        · simp only [List.mem_singleton, Outcome.ok.injEq] at h
          rcases h with ⟨hs', _⟩; subst hs'; exact setOfd_wf_of_get hwf hofd rfl
      · split at h
        · simp at h
        · generalize (if (node.kind == ObjKind.dir && prof.traits.dirSeekDataHoleMaxLfs) = true then 0x7fffffffffffffff else node.size) = limit at h
          split at h
          · simp only [List.mem_singleton, Outcome.ok.injEq] at h
            rcases h with ⟨hs', _⟩; subst hs'; exact setOfd_wf_of_get hwf hofd rfl
          · simp at h
      · split at h
        · simp at h
        · generalize (if (node.kind == ObjKind.dir && prof.traits.dirSeekDataHoleMaxLfs) = true then 0x7fffffffffffffff else node.size) = limit at h
          split at h
          · simp only [List.mem_singleton, Outcome.ok.injEq] at h
            rcases h with ⟨hs', _⟩; subst hs'; exact setOfd_wf_of_get hwf hofd rfl
          · simp at h

theorem ftruncate_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {fd : Fd} {sz : Nat} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalOp prof pid (.ftruncate fd sz) s) : s'.WF := by
  dsimp only [evalOp] at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    cases hf : lookupFd s proc fd with
    | error _ => simp [hf] at h
    | ok q =>
      rcases q with ⟨oid, ofd, node⟩
      have hino := (lookupFd_ok_spec hf).2
      simp only [hf] at h
      split at h
      · simp at h
      · cases hd : node.data with
        | file bs =>
          simp only [hd, List.mem_singleton, Outcome.ok.injEq] at h
          rcases h with ⟨hs', _⟩; subst hs'
          have hwf0 := FSState.tickClock_wf hwf
          have hts := Timestamp.tick_valid s.clock
          have hkind := kind_eq_file_of_data (hwf.inodes_wf ofd.ino node hino).1 hd
          have hcts := (hwf.inodes_wf ofd.ino node hino).2.1
          exact FSState.setNonDirInode_wf hwf0 hino (by simp [hkind]) (by simp [hkind])
            (by simp [Inode.kindMatchesData, hkind]) ⟨hcts.1, hts, hts⟩
        | dir _ _ => simp [hd] at h
        | symlink _ => simp [hd] at h

theorem truncate_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {path : String} {sz : Nat} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalOp prof pid (.truncate path sz) s) : s'.WF := by
  dsimp only [evalOp] at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    cases hr : resolveAt prof.traits s proc proc.cwd path true with
    | error _ => simp [hr] at h
    | ok ino =>
      simp only [hr] at h
      cases hi : s.inodes.get ino with
      | none => simp [hi] at h
      | some node =>
        simp only [hi] at h
        cases hd : node.data with
        | dir _ _ => simp [hd] at h
        | symlink _ => simp [hd] at h
        | file bs =>
          simp only [hd] at h
          split at h
          · simp at h
          · simp only [List.mem_singleton, Outcome.ok.injEq] at h
            rcases h with ⟨hs', _⟩; subst hs'
            have hwf0 := FSState.tickClock_wf hwf
            have hts := Timestamp.tick_valid s.clock
            have hkind := kind_eq_file_of_data (hwf.inodes_wf ino node hi).1 hd
            have hcts := (hwf.inodes_wf ino node hi).2.1
            exact FSState.setNonDirInode_wf hwf0 hi (by simp [hkind]) (by simp [hkind])
              (by simp [Inode.kindMatchesData, hkind]) ⟨hcts.1, hts, hts⟩


end BashLean.PosixFS.Proofs
