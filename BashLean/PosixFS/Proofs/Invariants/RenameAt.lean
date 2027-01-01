-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Proofs.Invariants.Directory

namespace BashLean.PosixFS.Proofs

/-! ## Top-Level `evalOp_preserves_wf` and `stepPosix_preserves_wf` -/

theorem lookupProc_ok_get {s : FSState} {pid : Pid} {proc : ProcState}
    (hp : lookupProc s pid = .ok proc) : s.procs.get pid = some proc := by
  unfold lookupProc at hp; cases hg : s.procs.get pid <;> simp_all

theorem lookupFd_ok_spec {s : FSState} {proc : ProcState} {fd : Fd}
    {oid : OpenFileId} {ofd : OpenFileDesc} {node : Inode}
    (hf : lookupFd s proc fd = .ok (oid, ofd, node)) :
    s.openFiles.get oid = some ofd ∧ s.inodes.get ofd.ino = some node := by
  unfold lookupFd at hf
  cases h1 : proc.fds.get fd with
  | none => simp [h1, Bind.bind, Except.bind] at hf
  | some fe =>
    simp only [h1, Bind.bind, Except.bind] at hf
    cases h2 : s.openFiles.get fe.ofd with
    | none => simp [h2] at hf
    | some d =>
      simp only [h2] at hf
      cases h3 : s.inodes.get d.ino with
      | none => simp [h3] at hf
      | some n =>
        simp only [h3, Except.ok.injEq, Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl, rfl⟩
        exact ⟨h2, h3⟩

theorem setOfd_wf_of_get {s : FSState} (hwf : s.WF) {oid : OpenFileId}
    {ofd ofd' : OpenFileDesc} (hofd : s.openFiles.get oid = some ofd) (hino : ofd'.ino = ofd.ino) :
    (s.setOfd oid ofd').WF :=
  FSState.setOfd_wf hwf (hwf.ofds_wf oid ofd hofd).1 (by rw [hino]; exact (hwf.ofds_wf oid ofd hofd).2)

theorem setInode_withClock (s : FSState) (i : InodeId) (n : Inode) (c : Timestamp) :
    ({ s with clock := c } : FSState).setInode i n = { s.setInode i n with clock := c } := rfl

theorem withClock_wf {s : FSState} {c : Timestamp} (hwf : s.WF) (hc : c.valid) :
    ({ s with clock := c } : FSState).WF :=
  { hwf with clock_valid := hc }

theorem evalRenameAt2_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {oldDirfd : Option Fd} {oldPath : String} {newDirfd : Option Fd} {newPath : String}
    {flags : RenameFlags} {res : PosixResult}
    (hwf : s.WF)
    (h : Outcome.ok s' res ∈ evalRenameAt2 prof pid oldDirfd oldPath newDirfd newPath flags s) :
    s'.WF := by
  unfold evalRenameAt2 at h
  by_cases hne : (flags.noreplace && flags.exchange) = true
  · simp [hne] at h
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      cases h1 : resolveDirfd s proc oldDirfd with
      | error _ => simp [h1] at h
      | ok ob =>
        cases h2 : resolveDirfd s proc newDirfd with
        | error _ => simp [h1, h2] at h
        | ok nb =>
          simp only [h1, h2] at h
          cases hr1 : resolveParentAt prof.traits s proc ob oldPath with
          | error _ => simp [hr1] at h
          | ok p1 =>
            rcases p1 with ⟨srcDir, srcName, srcSlash⟩
            cases hr2 : resolveParentAt prof.traits s proc nb newPath with
            | error _ => simp [hr1, hr2] at h
            | ok p2 =>
              rcases p2 with ⟨dstDir, dstName, dstSlash⟩
              simp only [hr1, hr2] at h
              by_cases hg1 : (srcName == "." || srcName == ".." || dstName == "." || dstName == "..") = true
              · simp [hg1] at h
              · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hg2 : (!isValidComponent srcName || !isValidComponent dstName) = true
                · simp [hg2] at h
                · simp only [hg2, Bool.false_eq_true, ↓reduceIte] at h
                  have hvs : isValidComponent srcName = true := by
                    cases hv : isValidComponent srcName <;> simp [hv] at hg2 ⊢
                  have hvd : isValidComponent dstName = true := by
                    cases hv : isValidComponent dstName <;> simp [hv] at hg2 ⊢
                  cases hsd : s.inodes.get srcDir with
                  | none => simp [hsd] at h
                  | some snode =>
                    cases hdd : s.inodes.get dstDir with
                    | none => simp [hsd, hdd] at h
                    | some dnode =>
                      have hskm := (hwf.inodes_wf srcDir snode hsd).1
                      have hdkm := (hwf.inodes_wf dstDir dnode hdd).1
                      cases snode with | mk sk sm su sg sd sa smt sct sxa =>
                      cases dnode with | mk dk dm du dg dd da dmt dct dxa =>
                      cases sd with
                      | file _ => simp [hsd, hdd] at h
                      | symlink _ => simp [hsd, hdd] at h
                      | dir sp ses =>
                        cases dd with
                        | file _ => simp [hsd, hdd] at h
                        | symlink _ => simp [hsd, hdd] at h
                        | dir dp des =>
                          have hsk : sk = .dir := by cases sk <;> simp [Inode.kindMatchesData] at hskm ⊢
                          have hdk : dk = .dir := by cases dk <;> simp [Inode.kindMatchesData] at hdkm ⊢
                          subst hsk; subst hdk
                          simp only [hsd, hdd] at h
                          by_cases hperm : (!checkPerm proc ⟨.dir, sm, su, sg, .dir sp ses, sa, smt, sct, sxa⟩ false true true ||
                              !checkPerm proc ⟨.dir, dm, du, dg, .dir dp des, da, dmt, dct, dxa⟩ false true true) = true
                          · simp only [hperm, ↓reduceIte, List.mem_singleton] at h; cases h
                          · simp only [hperm, Bool.false_eq_true, ↓reduceIte] at h
                            cases hse : ses.get srcName with
                            | none => simp [hse] at h
                            | some srcIno =>
                              simp only [hse] at h
                              by_cases hnr1 : (srcIno == FSState.rootIno) = true
                              · simp [hnr1] at h
                              · have hsrc_ne_root : srcIno ≠ FSState.rootIno := by simpa using hnr1
                                simp only [hnr1, Bool.false_eq_true, ↓reduceIte] at h
                                cases hsi : s.inodes.get srcIno with
                                | none => simp [hsi] at h
                                | some srcNode =>
                                  simp only [hsi] at h
                                  by_cases hst1 : (!checkSticky prof.traits proc ⟨.dir, sm, su, sg, .dir sp ses, sa, smt, sct, sxa⟩ srcNode) = true
                                  · simp only [hst1, ↓reduceIte, List.mem_singleton] at h; cases h
                                  · simp only [hst1, Bool.false_eq_true, ↓reduceIte] at h
                                    by_cases hsl1 : (srcSlash && srcNode.kind != .dir) = true
                                    · simp only [hsl1, ↓reduceIte, List.mem_singleton] at h; cases h
                                    · simp only [hsl1, Bool.false_eq_true, ↓reduceIte] at h
                                      by_cases hsl2 : (dstSlash && srcNode.kind != .dir && !flags.exchange) = true
                                      · simp only [hsl2, ↓reduceIte, List.mem_singleton] at h; cases h
                                      · simp only [hsl2, Bool.false_eq_true, ↓reduceIte] at h
                                        by_cases hexch : flags.exchange = true
                                        · -- RENAME_EXCHANGE
                                          simp only [hexch, ↓reduceIte] at h
                                          cases hde : des.get dstName with
                                          | none => simp [hde] at h
                                          | some dstIno =>
                                            simp only [hde] at h
                                            by_cases hsame : (dstIno == srcIno) = true
                                            · simp only [hsame, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
                                              rcases h with ⟨hs', _⟩; subst hs'; exact hwf
                                            · have hne_ino : dstIno ≠ srcIno := by simpa using hsame
                                              simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                                              by_cases hnr2 : (dstIno == FSState.rootIno) = true
                                              · simp [hnr2] at h
                                              · have hdst_ne_root : dstIno ≠ FSState.rootIno := by simpa using hnr2
                                                simp only [hnr2, Bool.false_eq_true, ↓reduceIte] at h
                                                cases hdi : s.inodes.get dstIno with
                                                | none => simp [hdi] at h
                                                | some dstNode =>
                                                  simp only [hdi] at h
                                                  by_cases hst2 : (!checkSticky prof.traits proc ⟨.dir, dm, du, dg, .dir dp des, da, dmt, dct, dxa⟩ dstNode) = true
                                                  · simp only [hst2, ↓reduceIte, List.mem_singleton] at h; cases h
                                                  · simp only [hst2, Bool.false_eq_true, ↓reduceIte] at h
                                                    by_cases hsl3 : (dstSlash && dstNode.kind != .dir) = true
                                                    · simp only [hsl3, ↓reduceIte, List.mem_singleton] at h; cases h
                                                    · simp only [hsl3, Bool.false_eq_true, ↓reduceIte] at h
                                                      by_cases hsl4 : (srcSlash && dstNode.kind != .dir) = true
                                                      · simp only [hsl4, ↓reduceIte, List.mem_singleton] at h; cases h
                                                      · simp only [hsl4, Bool.false_eq_true, ↓reduceIte] at h
                                                        by_cases hbad : ((srcNode.kind == .dir && srcDir != dstDir && isSubtreeOf s srcIno dstDir s.nextIno) ||
                                                            (dstNode.kind == .dir && srcDir != dstDir && isSubtreeOf s dstIno srcDir s.nextIno)) = true
                                                        · simp only [hbad, ↓reduceIte, List.mem_singleton] at h; cases h
                                                        · simp only [hbad, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
                                                          have hbad_s : (srcNode.kind == .dir && srcDir != dstDir && isSubtreeOf s srcIno dstDir s.nextIno) = false := by
                                                            cases hb1 : (srcNode.kind == .dir && srcDir != dstDir && isSubtreeOf s srcIno dstDir s.nextIno) <;> simp [hb1] at hbad ⊢
                                                          have hbad_d : (dstNode.kind == .dir && srcDir != dstDir && isSubtreeOf s dstIno srcDir s.nextIno) = false := by
                                                            cases hb2 : (dstNode.kind == .dir && srcDir != dstDir && isSubtreeOf s dstIno srcDir s.nextIno) <;> simp [hb2] at hbad ⊢
                                                          rcases h with ⟨hs', _⟩; subst hs'
                                                          have hwf_ex := exchangeDir_wf hwf (Timestamp.tick_valid s.clock) hsd hdd hsi hdi hse hde
                                                            hsrc_ne_root hdst_ne_root hne_ino hvs hvd hbad_s hbad_d
                                                          dsimp only [FSState.tickClock] at hwf_ex ⊢
                                                          by_cases heqd : (srcDir == dstDir) = true
                                                          · simp only [heqd, ↓reduceIte] at hwf_ex ⊢
                                                            cases hsd' : srcNode.data <;> cases hdd' : dstNode.data <;>
                                                              simp only [hsd', hdd', setInode_withClock] at hwf_ex ⊢ <;>
                                                              exact withClock_wf hwf_ex (Timestamp.tick_valid s.clock)
                                                          · simp only [heqd, Bool.false_eq_true, ↓reduceIte] at hwf_ex ⊢
                                                            cases hsd' : srcNode.data <;> cases hdd' : dstNode.data <;>
                                                              simp only [hsd', hdd', setInode_withClock] at hwf_ex ⊢ <;>
                                                              exact withClock_wf hwf_ex (Timestamp.tick_valid s.clock)
                                        · -- Standard rename / RENAME_NOREPLACE
                                          simp only [hexch, Bool.false_eq_true, ↓reduceIte] at h
                                          have hFinishND : srcNode.kind ≠ .dir →
                                              ((let st := s.tickClock.1; let ts := s.tickClock.2
                                                (if (srcDir == dstDir) = true then
                                                  st.setInode srcDir ⟨.dir, sm, su, sg, .dir sp ((ses.erase srcName).set dstName srcIno), sa, ts, ts, sxa⟩
                                                else
                                                  (st.setInode srcDir ⟨.dir, sm, su, sg, .dir sp (ses.erase srcName), sa, ts, ts, sxa⟩).setInode
                                                    dstDir ⟨.dir, dm, du, dg, .dir dp (des.set dstName srcIno), da, ts, ts, dxa⟩).setInode
                                                  srcIno { srcNode with ctime := ts })).WF := by
                                            intro hnd
                                            have hwf0 := FSState.tickClock_wf hwf
                                            have hts := Timestamp.tick_valid s.clock
                                            have hcts := (hwf.inodes_wf srcIno _ hsi).2.1
                                            have hne_s : srcIno ≠ srcDir := by
                                              intro h'; subst h'; rw [hsd] at hsi; cases hsi; exact hnd rfl
                                            have hs1_wf : (if (srcDir == dstDir) = true then
                                                s.tickClock.1.setInode srcDir ⟨.dir, sm, su, sg, .dir sp ((ses.erase srcName).set dstName srcIno), sa, s.tickClock.2, s.tickClock.2, sxa⟩
                                              else
                                                (s.tickClock.1.setInode srcDir ⟨.dir, sm, su, sg, .dir sp (ses.erase srcName), sa, s.tickClock.2, s.tickClock.2, sxa⟩).setInode
                                                  dstDir ⟨.dir, dm, du, dg, .dir dp (des.set dstName srcIno), da, s.tickClock.2, s.tickClock.2, dxa⟩).WF := by
                                              by_cases heq : srcDir = dstDir
                                              · subst heq
                                                rw [hsd] at hdd; simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hdd
                                                rcases hdd with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
                                                simp only [beq_self_eq_true, ↓reduceIte]
                                                have hwf1 := FSState.removeDirEntry_wf hwf0 hsd srcName s.tickClock.2 s.tickClock.2 hts hts
                                                have hd1 : (s.tickClock.1.setInode srcDir ⟨.dir, sm, su, sg, .dir sp (ses.erase srcName), sa, s.tickClock.2, s.tickClock.2, sxa⟩).inodes.get srcDir =
                                                    some ⟨.dir, sm, su, sg, .dir sp (ses.erase srcName), sa, s.tickClock.2, s.tickClock.2, sxa⟩ :=
                                                  AssocMap.get_set_eq _ _ _
                                                have hc1 : (s.tickClock.1.setInode srcDir ⟨.dir, sm, su, sg, .dir sp (ses.erase srcName), sa, s.tickClock.2, s.tickClock.2, sxa⟩).inodes.get srcIno = some srcNode := by
                                                  simp [FSState.setInode, FSState.tickClock, AssocMap.get_set_ne _ _ hne_s, hsi]
                                                have hwf2 := FSState.addNonDirEntry_wf hwf1 hd1 hc1 hnd hvd s.tickClock.2 s.tickClock.2 hts hts
                                                simpa only [FSState.setInode, AssocMap.set_set_same] using hwf2
                                              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                                                have hne_d : dstDir ≠ srcDir := Ne.symm heq
                                                have hwf1 := FSState.removeDirEntry_wf hwf0 hsd srcName s.tickClock.2 s.tickClock.2 hts hts
                                                have hd1 : (s.tickClock.1.setInode srcDir ⟨.dir, sm, su, sg, .dir sp (ses.erase srcName), sa, s.tickClock.2, s.tickClock.2, sxa⟩).inodes.get dstDir =
                                                    some ⟨.dir, dm, du, dg, .dir dp des, da, dmt, dct, dxa⟩ := by
                                                  simp [FSState.setInode, FSState.tickClock, AssocMap.get_set_ne _ _ hne_d, hdd]
                                                have hc1 : (s.tickClock.1.setInode srcDir ⟨.dir, sm, su, sg, .dir sp (ses.erase srcName), sa, s.tickClock.2, s.tickClock.2, sxa⟩).inodes.get srcIno = some srcNode := by
                                                  simp [FSState.setInode, FSState.tickClock, AssocMap.get_set_ne _ _ hne_s, hsi]
                                                exact FSState.addNonDirEntry_wf hwf1 hd1 hc1 hnd hvd s.tickClock.2 s.tickClock.2 hts hts
                                            have hget_src : (if (srcDir == dstDir) = true then
                                                s.tickClock.1.setInode srcDir ⟨.dir, sm, su, sg, .dir sp ((ses.erase srcName).set dstName srcIno), sa, s.tickClock.2, s.tickClock.2, sxa⟩
                                              else
                                                (s.tickClock.1.setInode srcDir ⟨.dir, sm, su, sg, .dir sp (ses.erase srcName), sa, s.tickClock.2, s.tickClock.2, sxa⟩).setInode
                                                  dstDir ⟨.dir, dm, du, dg, .dir dp (des.set dstName srcIno), da, s.tickClock.2, s.tickClock.2, dxa⟩).inodes.get srcIno = some srcNode := by
                                              by_cases heq : srcDir = dstDir
                                              · simp only [heq, beq_self_eq_true, ↓reduceIte, FSState.setInode, FSState.tickClock]
                                                rw [heq] at hne_s
                                                rw [AssocMap.get_set_ne _ _ hne_s]; exact hsi
                                              · have hne_d : srcIno ≠ dstDir := by
                                                  intro h'; subst h'; rw [hdd] at hsi; cases hsi; exact hnd rfl
                                                simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, FSState.setInode, FSState.tickClock]
                                                rw [AssocMap.get_set_ne _ _ hne_d, AssocMap.get_set_ne _ _ hne_s]; exact hsi
                                            exact FSState.setInodeMeta_wf hs1_wf hget_src srcNode.mode srcNode.uid srcNode.gid
                                              srcNode.atime srcNode.mtime s.tickClock.2 srcNode.xattrs hcts.1 hcts.2.1 hts
                                          have hdiff : ∀ {dstIno}, des.get dstName = some dstIno → dstIno ≠ srcIno →
                                              srcDir = dstDir → srcName ≠ dstName := by
                                            intro dstIno hde hne heqD; subst heqD
                                            rw [hsd] at hdd; cases hdd
                                            intro heqN; subst heqN
                                            rw [hse] at hde; cases hde; exact hne rfl
                                          cases hde : des.get dstName with
                                          | some dstIno =>
                                            simp only [hde] at h
                                            split at h
                                            · simp at h
                                            · by_cases hsame : (dstIno == srcIno) = true
                                              · simp only [hsame, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
                                                rcases h with ⟨hs', _⟩; subst hs'; exact hwf
                                              · have hne_ino : dstIno ≠ srcIno := by simpa using hsame
                                                simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                                                split at h
                                                · simp at h
                                                · cases hdi : s.inodes.get dstIno with
                                                  | none => simp [hdi] at h
                                                  | some dstNode =>
                                                    simp only [hdi] at h
                                                    split at h
                                                    · simp at h
                                                    · cases hsnd : srcNode.data with
                                                      | dir srcP srcEs =>
                                                        cases hdnd : dstNode.data with
                                                        | dir _ _ =>
                                                          simp only [hsnd, hdnd] at h
                                                          by_cases hsub : isSubtreeOf s srcIno dstDir s.nextIno = true
                                                          · simp [hsub] at h
                                                          · have hns : isSubtreeOf s srcIno dstDir s.nextIno = false := by cases hb : isSubtreeOf s srcIno dstDir s.nextIno <;> simp_all
                                                            simp only [hns, Bool.false_eq_true, ↓reduceIte] at h
                                                            split at h
                                                            · exact (not_ok_of_mem_map_err h).elim
                                                            · simp only [List.mem_singleton, Outcome.ok.injEq] at h
                                                              rcases h with ⟨hs', _⟩; subst hs'
                                                              have hsrc_orig : srcNode = ⟨.dir, srcNode.mode, srcNode.uid, srcNode.gid, .dir srcP srcEs, srcNode.atime, srcNode.mtime, srcNode.ctime, srcNode.xattrs⟩ := by
                                                                cases srcNode with | mk k m u g d a mt ct xa =>
                                                                  have hkm := (hwf.inodes_wf srcIno _ hsi).1
                                                                  cases k <;> simp_all [Inode.kindMatchesData]
                                                              have hsk_dir : srcNode.kind = .dir := by rw [hsrc_orig]
                                                              have hwf_rn := renameDir_wf hwf (Timestamp.tick_valid s.clock) hsd hdd
                                                                (hsrc_orig ▸ hsi) hse hsrc_ne_root hns hvd (hdiff hde hne_ino)
                                                              dsimp only [FSState.tickClock] at hwf_rn ⊢
                                                              simp only [hsk_dir]
                                                              by_cases heqd : (srcDir == dstDir) = true
                                                              · simp only [heqd, ↓reduceIte] at hwf_rn ⊢
                                                                simp only [setInode_withClock]
                                                                exact withClock_wf hwf_rn (Timestamp.tick_valid s.clock)
                                                              · simp only [heqd, Bool.false_eq_true, ↓reduceIte] at hwf_rn ⊢
                                                                simp only [setInode_withClock]
                                                                exact withClock_wf hwf_rn (Timestamp.tick_valid s.clock)
                                                        | file _ => simp [hsnd, hdnd] at h; split at h <;> simp at h
                                                        | symlink _ => simp [hsnd, hdnd] at h; split at h <;> simp at h
                                                      | file _ =>
                                                        cases hdnd : dstNode.data <;> simp [hsnd, hdnd] at h <;>
                                                          (rcases h with ⟨hs', _⟩; subst hs';
                                                           simpa only [hsnd, beq_iff_eq] using hFinishND (kind_ne_dir_of_data_file (hwf.inodes_wf srcIno _ hsi).1 hsnd))
                                                      | symlink _ =>
                                                        cases hdnd : dstNode.data <;> simp [hsnd, hdnd] at h <;>
                                                          (rcases h with ⟨hs', _⟩; subst hs';
                                                           simpa only [hsnd, beq_iff_eq] using hFinishND (kind_ne_dir_of_data_symlink (hwf.inodes_wf srcIno _ hsi).1 hsnd))
                                          | none =>
                                            simp only [hde] at h
                                            split at h
                                            · simp at h
                                            · have hdiff_none : srcDir = dstDir → srcName ≠ dstName := by
                                                intro heqD; subst heqD
                                                rw [hsd] at hdd; cases hdd
                                                intro heqN; subst heqN
                                                rw [hse] at hde; cases hde
                                              cases hsnd : srcNode.data with
                                              | dir srcP srcEs =>
                                                simp only [hsnd] at h
                                                by_cases hsub : isSubtreeOf s srcIno dstDir s.nextIno = true
                                                · simp [hsub] at h
                                                · have hns : isSubtreeOf s srcIno dstDir s.nextIno = false := by cases hb : isSubtreeOf s srcIno dstDir s.nextIno <;> simp_all
                                                  simp only [hns, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
                                                  rcases h with ⟨hs', _⟩; subst hs'
                                                  have hsrc_orig : srcNode = ⟨.dir, srcNode.mode, srcNode.uid, srcNode.gid, .dir srcP srcEs, srcNode.atime, srcNode.mtime, srcNode.ctime, srcNode.xattrs⟩ := by
                                                    cases srcNode with | mk k m u g d a mt ct xa =>
                                                      have hkm := (hwf.inodes_wf srcIno _ hsi).1
                                                      cases k <;> simp_all [Inode.kindMatchesData]
                                                  have hsk_dir : srcNode.kind = .dir := by rw [hsrc_orig]
                                                  have hwf_rn := renameDir_wf hwf (Timestamp.tick_valid s.clock) hsd hdd
                                                    (hsrc_orig ▸ hsi) hse hsrc_ne_root hns hvd hdiff_none
                                                  dsimp only [FSState.tickClock] at hwf_rn ⊢
                                                  simp only [hsk_dir]
                                                  by_cases heqd : (srcDir == dstDir) = true
                                                  · simp only [heqd, ↓reduceIte] at hwf_rn ⊢
                                                    simp only [setInode_withClock]
                                                    exact withClock_wf hwf_rn (Timestamp.tick_valid s.clock)
                                                  · simp only [heqd, Bool.false_eq_true, ↓reduceIte] at hwf_rn ⊢
                                                    simp only [setInode_withClock]
                                                    exact withClock_wf hwf_rn (Timestamp.tick_valid s.clock)
                                              | file _ =>
                                                simp only [hsnd, List.mem_singleton, Outcome.ok.injEq] at h
                                                rcases h with ⟨hs', _⟩; subst hs'
                                                simpa only [hsnd, beq_iff_eq] using hFinishND (kind_ne_dir_of_data_file (hwf.inodes_wf srcIno _ hsi).1 hsnd)
                                              | symlink _ =>
                                                simp only [hsnd, List.mem_singleton, Outcome.ok.injEq] at h
                                                rcases h with ⟨hs', _⟩; subst hs'
                                                simpa only [hsnd, beq_iff_eq] using hFinishND (kind_ne_dir_of_data_symlink (hwf.inodes_wf srcIno _ hsi).1 hsnd)


end BashLean.PosixFS.Proofs
