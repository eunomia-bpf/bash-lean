-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Proofs.Invariants.Move

namespace BashLean.PosixFS.Proofs

/-- Atomic `RENAME_EXCHANGE` preserves `FSState.WF` across all 4 combinations
(same-parent / cross-parent × dir↔dir / dir↔non-dir / non-dir↔non-dir). -/
theorem exchangeDir_wf {s : FSState} (hwf : s.WF)
    {srcDir dstDir srcIno dstIno : InodeId}
    {sm dm : UInt32} {su du : Uid} {sg dg : Gid}
    {sp dp : Option InodeId} {ses des : AssocMap String InodeId}
    {sa da smt dmt sct dct ts : Timestamp} {sxa dxa : AssocMap String (List UInt8)}
    {srcNode dstNode : Inode}
    {srcName dstName : String}
    (hts : ts.valid)
    (hsd : s.inodes.get srcDir = some ⟨.dir, sm, su, sg, .dir sp ses, sa, smt, sct, sxa⟩)
    (hdd : s.inodes.get dstDir = some ⟨.dir, dm, du, dg, .dir dp des, da, dmt, dct, dxa⟩)
    (hsi : s.inodes.get srcIno = some srcNode)
    (hdi : s.inodes.get dstIno = some dstNode)
    (hsrc_entry : ses.get srcName = some srcIno)
    (hdst_entry : des.get dstName = some dstIno)
    (hsrc_ne_root : srcIno ≠ FSState.rootIno)
    (hdst_ne_root : dstIno ≠ FSState.rootIno)
    (hne_ino : dstIno ≠ srcIno)
    (hvalid_src : isValidComponent srcName = true)
    (hvalid_dst : isValidComponent dstName = true)
    (hbad_src : (srcNode.kind == .dir && srcDir != dstDir && isSubtreeOf s srcIno dstDir s.nextIno) = false)
    (hbad_dst : (dstNode.kind == .dir && srcDir != dstDir && isSubtreeOf s dstIno srcDir s.nextIno) = false) :
    let s1 :=
      if srcDir == dstDir then
        s.setInode srcDir ⟨.dir, sm, su, sg, .dir sp ((ses.set srcName dstIno).set dstName srcIno), sa, ts, ts, sxa⟩
      else
        (s.setInode srcDir ⟨.dir, sm, su, sg, .dir sp (ses.set srcName dstIno), sa, ts, ts, sxa⟩).setInode
          dstDir ⟨.dir, dm, du, dg, .dir dp (des.set dstName srcIno), da, ts, ts, dxa⟩
    let s2 :=
      match srcNode.data with
      | .dir _ srcEs => s1.setInode srcIno { srcNode with data := .dir (some dstDir) srcEs, ctime := ts }
      | _ => s1.setInode srcIno { srcNode with ctime := ts }
    let s3 :=
      match dstNode.data with
      | .dir _ dstEs => s2.setInode dstIno { dstNode with data := .dir (some srcDir) dstEs, ctime := ts }
      | _ => s2.setInode dstIno { dstNode with ctime := ts }
    s3.WF := by
  intro s1 s2 s3
  have hs3_nextIno : s3.nextIno = s.nextIno := by
    dsimp only [s3, s2, s1]
    cases dstNode.data <;> cases srcNode.data <;> simp only [FSState.setInode] <;> split <;> rfl
  have hs3_openFiles : s3.openFiles = s.openFiles := by
    dsimp only [s3, s2, s1]
    cases dstNode.data <;> cases srcNode.data <;> simp only [FSState.setInode] <;> split <;> rfl
  have hs3_nextOfd : s3.nextOfd = s.nextOfd := by
    dsimp only [s3, s2, s1]
    cases dstNode.data <;> cases srcNode.data <;> simp only [FSState.setInode] <;> split <;> rfl
  have hs3_procs : s3.procs = s.procs := by
    dsimp only [s3, s2, s1]
    cases dstNode.data <;> cases srcNode.data <;> simp only [FSState.setInode] <;> split <;> rfl
  have hs3_nextFd : s3.nextFd = s.nextFd := by
    dsimp only [s3, s2, s1]
    cases dstNode.data <;> cases srcNode.data <;> simp only [FSState.setInode] <;> split <;> rfl
  have hs3_locks : s3.locks = s.locks := by
    dsimp only [s3, s2, s1]
    cases dstNode.data <;> cases srcNode.data <;> simp only [FSState.setInode] <;> split <;> rfl
  have hs3_clock : s3.clock = s.clock := by
    dsimp only [s3, s2, s1]
    cases dstNode.data <;> cases srcNode.data <;> simp only [FSState.setInode] <;> split <;> rfl
  have hsd_lt := (hwf.inodes_wf srcDir _ hsd).2.2
  have hdd_lt := (hwf.inodes_wf dstDir _ hdd).2.2
  have hsi_lt := (hwf.inodes_wf srcIno _ hsi).2.2
  have hdi_lt := (hwf.inodes_wf dstIno _ hdi).2.2
  have hsi_km := (hwf.inodes_wf srcIno _ hsi).1
  have hdi_km := (hwf.inodes_wf dstIno _ hdi).1
  have hsi_ts := (hwf.inodes_wf srcIno _ hsi).2.1
  have hdi_ts := (hwf.inodes_wf dstIno _ hdi).2.1
  have hsa := (hwf.inodes_wf srcDir _ hsd).2.1.1
  have hda := (hwf.inodes_wf dstDir _ hdd).2.1.1
  have hsrc_has : s.HasDirEntry srcDir srcName srcIno :=
    ⟨sm, su, sg, sp, ses, sa, smt, sct, sxa, hsd, hsrc_entry⟩
  have hdst_has : s.HasDirEntry dstDir dstName dstIno :=
    ⟨dm, du, dg, dp, des, da, dmt, dct, dxa, hdd, hdst_entry⟩
  have hdiff_pair : ¬(srcDir = dstDir ∧ srcName = dstName) := by
    rintro ⟨heqD, heqN⟩; subst heqD; subst heqN
    rw [hsd] at hdd; cases hdd
    rw [hsrc_entry] at hdst_entry; cases hdst_entry
    exact hne_ino rfl
  -- Helper: srcIno and dstIno are never equal to their parent dirs when dirs
  have hsrc_ne_sd : ∀ {p es}, srcNode.data = .dir p es → srcDir ≠ srcIno := by
    intro p es hdata
    have hdir_s : s.IsDirWithParent srcIno p := by
      cases srcNode with | mk k m u g d a mt ct xa =>
        cases k <;> simp_all [Inode.kindMatchesData]; exact ⟨m, u, g, es, a, mt, ct, xa, hsi⟩
    have hp_eq := hwf.named_dir_parent_agrees srcDir srcName srcIno p hsrc_has hdir_s
    subst hp_eq
    rcases hwf.dir_acyclic with ⟨depth, hdep⟩
    have hlt := hdep srcIno srcDir hsrc_ne_root hdir_s
    intro heq; subst heq; omega
  have hdst_ne_dd : ∀ {p es}, dstNode.data = .dir p es → dstDir ≠ dstIno := by
    intro p es hdata
    have hdir_d : s.IsDirWithParent dstIno p := by
      cases dstNode with | mk k m u g d a mt ct xa =>
        cases k <;> simp_all [Inode.kindMatchesData]; exact ⟨m, u, g, es, a, mt, ct, xa, hdi⟩
    have hp_eq := hwf.named_dir_parent_agrees dstDir dstName dstIno p hdst_has hdir_d
    subst hp_eq
    rcases hwf.dir_acyclic with ⟨depth, hdep⟩
    have hlt := hdep dstIno dstDir hdst_ne_root hdir_d
    intro heq; subst heq; omega
  -- Helper: updated srcNode / dstNode lookups
  let srcNode' : Inode :=
    match srcNode.data with
    | .dir _ srcEs => { srcNode with data := .dir (some dstDir) srcEs, ctime := ts }
    | _ => { srcNode with ctime := ts }
  let dstNode' : Inode :=
    match dstNode.data with
    | .dir _ dstEs => { dstNode with data := .dir (some srcDir) dstEs, ctime := ts }
    | _ => { dstNode with ctime := ts }
  have hs3_eq : s3 = (s1.setInode srcIno srcNode').setInode dstIno dstNode' := by
    dsimp only [s3, s2, srcNode', dstNode']
    cases dstNode.data <;> cases srcNode.data <;> rfl
  -- Neither dir is in the other's subtree (holds for both same-parent and cross-parent!)
  have hnot_src_dst : ∀ {p es}, srcNode.data = .dir p es →
      isSubtreeOf s srcIno dstDir s.nextIno = false := by
    intro p es hdata
    have hkind : srcNode.kind = .dir := by
      cases srcNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
    by_cases hsd_dd : srcDir = dstDir
    · subst hsd_dd
      rcases hwf.dir_acyclic with ⟨depth, hdep⟩
      have hdir_s : s.IsDirWithParent srcIno p := by
        cases srcNode with | mk k m u g d a mt ct xa =>
          cases k <;> simp_all [Inode.kindMatchesData]; exact ⟨m, u, g, es, a, mt, ct, xa, hsi⟩
      have hp_eq := hwf.named_dir_parent_agrees srcDir srcName srcIno p hsrc_has hdir_s
      subst hp_eq
      have hlt := hdep srcIno srcDir hsrc_ne_root hdir_s
      cases hb : isSubtreeOf s srcIno srcDir s.nextIno with
      | false => rfl
      | true => have hle := depth_lt_of_isSubtreeOf hwf hdep hb; omega
    · have hne_b : (srcDir != dstDir) = true := bne_iff_ne.mpr hsd_dd
      simp only [hkind, beq_self_eq_true, hne_b, Bool.true_and] at hbad_src
      exact hbad_src
  have hnot_dst_src : ∀ {p es}, dstNode.data = .dir p es →
      isSubtreeOf s dstIno srcDir s.nextIno = false := by
    intro p es hdata
    have hkind : dstNode.kind = .dir := by
      cases dstNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
    by_cases hsd_dd : srcDir = dstDir
    · subst hsd_dd
      rcases hwf.dir_acyclic with ⟨depth, hdep⟩
      have hdir_d : s.IsDirWithParent dstIno p := by
        cases dstNode with | mk k m u g d a mt ct xa =>
          cases k <;> simp_all [Inode.kindMatchesData]; exact ⟨m, u, g, es, a, mt, ct, xa, hdi⟩
      have hp_eq := hwf.named_dir_parent_agrees srcDir dstName dstIno p hdst_has hdir_d
      subst hp_eq
      have hlt := hdep dstIno srcDir hdst_ne_root hdir_d
      cases hb : isSubtreeOf s dstIno srcDir s.nextIno with
      | false => rfl
      | true => have hle := depth_lt_of_isSubtreeOf hwf hdep hb; omega
    · have hne_b : (srcDir != dstDir) = true := bne_iff_ne.mpr hsd_dd
      simp only [hkind, beq_self_eq_true, hne_b, Bool.true_and] at hbad_dst
      exact hbad_dst
  have hnot_src_src : ∀ {p es}, srcNode.data = .dir p es →
      isSubtreeOf s srcIno srcDir s.nextIno = false := by
    intro p es hdata
    rcases hwf.dir_acyclic with ⟨depth, hdep⟩
    have hdir_s : s.IsDirWithParent srcIno p := by
      cases srcNode with | mk k m u g d a mt ct xa =>
        cases k <;> simp_all [Inode.kindMatchesData]; exact ⟨m, u, g, es, a, mt, ct, xa, hsi⟩
    have hp_eq := hwf.named_dir_parent_agrees srcDir srcName srcIno p hsrc_has hdir_s
    subst hp_eq
    have hlt := hdep srcIno srcDir hsrc_ne_root hdir_s
    cases hb : isSubtreeOf s srcIno srcDir s.nextIno with
    | false => rfl
    | true => have hle := depth_lt_of_isSubtreeOf hwf hdep hb; omega
  have hnot_dst_dst : ∀ {p es}, dstNode.data = .dir p es →
      isSubtreeOf s dstIno dstDir s.nextIno = false := by
    intro p es hdata
    rcases hwf.dir_acyclic with ⟨depth, hdep⟩
    have hdir_d : s.IsDirWithParent dstIno p := by
      cases dstNode with | mk k m u g d a mt ct xa =>
        cases k <;> simp_all [Inode.kindMatchesData]; exact ⟨m, u, g, es, a, mt, ct, xa, hdi⟩
    have hp_eq := hwf.named_dir_parent_agrees dstDir dstName dstIno p hdst_has hdir_d
    subst hp_eq
    have hlt := hdep dstIno dstDir hdst_ne_root hdir_d
    cases hb : isSubtreeOf s dstIno dstDir s.nextIno with
    | false => rfl
    | true => have hle := depth_lt_of_isSubtreeOf hwf hdep hb; omega
  -- If srcNode is a dir, srcIno ≠ dstDir and dstIno ≠ srcDir follow from not_sub;
  -- note also srcNode' might overwrite dstDir if srcIno = dstDir (impossible for dirs).
  -- More directly: dstIno ≠ srcDir if dstNode is a dir, and dstIno ≠ dstDir if dstNode is a dir.
  have hsrc_ne_dd : ∀ {p es}, srcNode.data = .dir p es → dstDir ≠ srcIno := by
    intro p es hdata heq; subst heq
    have hns := hnot_src_dst hdata
    rw [isSubtreeOf_self_true hwf hsi_lt] at hns; cases hns
  have hdst_ne_sd : ∀ {p es}, dstNode.data = .dir p es → srcDir ≠ dstIno := by
    intro p es hdata heq; subst heq
    have hns := hnot_dst_src hdata
    rw [isSubtreeOf_self_true hwf hdi_lt] at hns; cases hns
  have hSome : ∀ i, (s.inodes.get i).isSome = true → (s3.inodes.get i).isSome = true := by
    intro i hi
    rw [hs3_eq]
    by_cases h1 : i = dstIno
    · subst h1; simp [FSState.setInode, AssocMap.get_set_eq]
    · simp only [FSState.setInode, AssocMap.get_set_ne _ _ h1]
      by_cases h2 : i = srcIno
      · subst h2; simp [AssocMap.get_set_eq]
      · simp only [AssocMap.get_set_ne _ _ h2, s1]
        by_cases hsd_dd : srcDir = dstDir
        · simp only [hsd_dd, beq_self_eq_true, ↓reduceIte, FSState.setInode]
          by_cases h3 : i = dstDir
          · subst h3; simp [AssocMap.get_set_eq]
          · simp [AssocMap.get_set_ne _ _ h3, hi]
        · simp only [beq_false_of_ne hsd_dd, Bool.false_eq_true, ↓reduceIte, FSState.setInode]
          by_cases h3 : i = dstDir
          · subst h3; simp [AssocMap.get_set_eq]
          · simp only [AssocMap.get_set_ne _ _ h3]
            by_cases h4 : i = srcDir
            · subst h4; simp [AssocMap.get_set_eq]
            · simp [AssocMap.get_set_ne _ _ h4, hi]
  -- For any directory entry in s3, it is either one of the two swapped entries or an untouched old entry.
  have hEntry_cases : ∀ d' n c, s3.HasDirEntry d' n c →
      (d' = srcDir ∧ n = srcName ∧ c = dstIno) ∨
      (d' = dstDir ∧ n = dstName ∧ c = srcIno) ∨
      (s.HasDirEntry d' n c ∧ ¬(d' = srcDir ∧ n = srcName) ∧ ¬(d' = dstDir ∧ n = dstName)) := by
    rintro d' n c ⟨m', u', g', p', es', a', mt', ct', xa', hget, he⟩
    rw [hs3_eq] at hget
    simp only [FSState.setInode] at hget
    by_cases hdi_eq : d' = dstIno
    · subst hdi_eq
      simp only [AssocMap.get_set_eq, Option.some.injEq] at hget
      cases hdd_data : dstNode.data with
      | file _ =>
        simp only [dstNode', hdd_data] at hget
        have hk : dstNode.kind = .dir := (Inode.mk.inj hget).1
        cases dstNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
      | symlink _ =>
        simp only [dstNode', hdd_data] at hget
        have hk : dstNode.kind = .dir := (Inode.mk.inj hget).1
        cases dstNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
      | dir dp0 des0 =>
        simp only [dstNode', hdd_data] at hget
        have hdd_orig : dstNode = ⟨.dir, m', u', g', .dir dp0 es', a', mt', dstNode.ctime, xa'⟩ := by
          rcases (Inode.mk.inj hget) with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩
          have hde : des0 = es' := (InodeData.dir.inj h5).2
          subst hde; cases dstNode; simp_all
        right; right
        refine ⟨⟨m', u', g', dp0, es', a', mt', dstNode.ctime, xa', hdd_orig ▸ hdi, he⟩, ?_, ?_⟩
        · rintro ⟨heq, _⟩; exact hdst_ne_sd hdd_data heq.symm
        · rintro ⟨heq, _⟩; exact hdst_ne_dd hdd_data heq.symm
    · simp only [AssocMap.get_set_ne _ _ hdi_eq] at hget
      by_cases hsi_eq : d' = srcIno
      · subst hsi_eq
        simp only [AssocMap.get_set_eq, Option.some.injEq] at hget
        cases hsd_data : srcNode.data with
        | file _ =>
          simp only [srcNode', hsd_data] at hget
          have hk : srcNode.kind = .dir := (Inode.mk.inj hget).1
          cases srcNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
        | symlink _ =>
          simp only [srcNode', hsd_data] at hget
          have hk : srcNode.kind = .dir := (Inode.mk.inj hget).1
          cases srcNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
        | dir sp0 ses0 =>
          simp only [srcNode', hsd_data] at hget
          have hsd_orig : srcNode = ⟨.dir, m', u', g', .dir sp0 es', a', mt', srcNode.ctime, xa'⟩ := by
            rcases (Inode.mk.inj hget) with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩
            have hse : ses0 = es' := (InodeData.dir.inj h5).2
            subst hse; cases srcNode; simp_all
          right; right
          refine ⟨⟨m', u', g', sp0, es', a', mt', srcNode.ctime, xa', hsd_orig ▸ hsi, he⟩, ?_, ?_⟩
          · rintro ⟨heq, _⟩; exact hsrc_ne_sd hsd_data heq.symm
          · rintro ⟨heq, _⟩; exact hsrc_ne_dd hsd_data heq.symm
      · simp only [AssocMap.get_set_ne _ _ hsi_eq] at hget
        dsimp only [s1] at hget
        by_cases hsd_dd : srcDir = dstDir
        · subst hsd_dd
          simp only [beq_self_eq_true, ↓reduceIte, FSState.setInode, AssocMap.get_set_cases] at hget
          by_cases h1 : d' = srcDir
          · subst h1
            simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hget
            rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
            simp only [AssocMap.get_set_cases] at he
            by_cases hn2 : n = dstName
            · subst hn2; simp only [↓reduceIte, Option.some.injEq] at he; subst he
              right; left; exact ⟨rfl, rfl, rfl⟩
            · simp only [hn2, ↓reduceIte] at he
              by_cases hn1 : n = srcName
              · subst hn1; simp only [↓reduceIte, Option.some.injEq] at he; subst he
                left; exact ⟨rfl, rfl, rfl⟩
              · simp only [hn1, ↓reduceIte] at he
                right; right
                exact ⟨⟨sm, su, sg, sp, ses, sa, smt, sct, sxa, hsd, he⟩,
                       fun h => hn1 h.2, fun h => hn2 h.2⟩
          · simp only [h1, ↓reduceIte] at hget
            right; right
            exact ⟨⟨m', u', g', p', es', a', mt', ct', xa', hget, he⟩,
                   fun h => h1 h.1, fun h => h1 h.1⟩
        · have hbf : (srcDir == dstDir) = false := beq_false_of_ne hsd_dd
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, FSState.setInode, AssocMap.get_set_cases] at hget
          by_cases h1 : d' = dstDir
          · subst h1
            simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hget
            rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
            simp only [AssocMap.get_set_cases] at he
            by_cases hn2 : n = dstName
            · subst hn2; simp only [↓reduceIte, Option.some.injEq] at he; subst he
              right; left; exact ⟨rfl, rfl, rfl⟩
            · simp only [hn2, ↓reduceIte] at he
              right; right
              exact ⟨⟨dm, du, dg, dp, des, da, dmt, dct, dxa, hdd, he⟩,
                     fun h => hsd_dd h.1.symm, fun h => hn2 h.2⟩
          · simp only [h1, ↓reduceIte] at hget
            by_cases h2 : d' = srcDir
            · subst h2
              simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hget
              rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
              simp only [AssocMap.get_set_cases] at he
              by_cases hn1 : n = srcName
              · subst hn1; simp only [↓reduceIte, Option.some.injEq] at he; subst he
                left; exact ⟨rfl, rfl, rfl⟩
              · simp only [hn1, ↓reduceIte] at he
                right; right
                exact ⟨⟨sm, su, sg, sp, ses, sa, smt, sct, sxa, hsd, he⟩,
                       fun h => hn1 h.2, fun h => hsd_dd h.1⟩
            · simp only [h2, ↓reduceIte] at hget
              right; right
              exact ⟨⟨m', u', g', p', es', a', mt', ct', xa', hget, he⟩,
                     fun h => h2 h.1, fun h => h1 h.1⟩
  have hDirP_cases : ∀ i q, s3.IsDirWithParent i q →
      (i = srcIno ∧ q = some dstDir ∧ ∃ p es, srcNode.data = .dir p es) ∨
      (i = dstIno ∧ q = some srcDir ∧ ∃ p es, dstNode.data = .dir p es) ∨
      (i ≠ srcIno ∧ i ≠ dstIno ∧ s.IsDirWithParent i q) := by
    rintro i q ⟨m', u', g', es', a', mt', ct', xa', hi⟩
    rw [hs3_eq] at hi; simp only [FSState.setInode] at hi
    by_cases hdi_eq : i = dstIno
    · subst hdi_eq; simp only [AssocMap.get_set_eq, Option.some.injEq] at hi
      cases hdd_data : dstNode.data with
      | file _ =>
        simp only [dstNode', hdd_data] at hi
        have hk : dstNode.kind = .dir := (Inode.mk.inj hi).1
        cases dstNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
      | symlink _ =>
        simp only [dstNode', hdd_data] at hi
        have hk : dstNode.kind = .dir := (Inode.mk.inj hi).1
        cases dstNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
      | dir dp0 des0 =>
        simp only [dstNode', hdd_data] at hi
        have hq : some srcDir = q := (InodeData.dir.inj (Inode.mk.inj hi).2.2.2.2.1).1
        right; left; exact ⟨rfl, hq.symm, dp0, des0, rfl⟩
    · simp only [AssocMap.get_set_ne _ _ hdi_eq] at hi
      by_cases hsi_eq : i = srcIno
      · subst hsi_eq; simp only [AssocMap.get_set_eq, Option.some.injEq] at hi
        cases hsd_data : srcNode.data with
        | file _ =>
          simp only [srcNode', hsd_data] at hi
          have hk : srcNode.kind = .dir := (Inode.mk.inj hi).1
          cases srcNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
        | symlink _ =>
          simp only [srcNode', hsd_data] at hi
          have hk : srcNode.kind = .dir := (Inode.mk.inj hi).1
          cases srcNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
        | dir sp0 ses0 =>
          simp only [srcNode', hsd_data] at hi
          have hq : some dstDir = q := (InodeData.dir.inj (Inode.mk.inj hi).2.2.2.2.1).1
          left; exact ⟨rfl, hq.symm, sp0, ses0, rfl⟩
      · simp only [AssocMap.get_set_ne _ _ hsi_eq] at hi
        right; right; refine ⟨hsi_eq, hdi_eq, ?_⟩
        dsimp only [s1] at hi
        by_cases hsd_dd : srcDir = dstDir
        · subst hsd_dd
          simp only [beq_self_eq_true, ↓reduceIte, FSState.setInode, AssocMap.get_set_cases] at hi
          by_cases h1 : i = srcDir
          · subst h1
            simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
            rcases hi with ⟨_, _, _, _, ⟨hq, _⟩, _, _, _, _⟩; subst hq
            exact ⟨sm, su, sg, ses, sa, smt, sct, sxa, hsd⟩
          · simp only [h1, ↓reduceIte] at hi; exact ⟨m', u', g', es', a', mt', ct', xa', hi⟩
        · have hbf : (srcDir == dstDir) = false := beq_false_of_ne hsd_dd
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, FSState.setInode, AssocMap.get_set_cases] at hi
          by_cases h1 : i = dstDir
          · subst h1
            simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
            rcases hi with ⟨_, _, _, _, ⟨hq, _⟩, _, _, _, _⟩; subst hq
            exact ⟨dm, du, dg, des, da, dmt, dct, dxa, hdd⟩
          · simp only [h1, ↓reduceIte] at hi
            by_cases h2 : i = srcDir
            · subst h2
              simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
              rcases hi with ⟨_, _, _, _, ⟨hq, _⟩, _, _, _, _⟩; subst hq
              exact ⟨sm, su, sg, ses, sa, smt, sct, sxa, hsd⟩
            · simp only [h2, ↓reduceIte] at hi; exact ⟨m', u', g', es', a', mt', ct', xa', hi⟩
  have hDirP_of_old : ∀ i q, i ≠ srcIno → i ≠ dstIno → s.IsDirWithParent i q → s3.IsDirWithParent i q := by
    rintro i q hns hnd ⟨m', u', g', es', a', mt', ct', xa', hi⟩
    have hpre : ∀ n', s3.inodes.get i = n' ↔ s1.inodes.get i = n' := by
      intro n'; rw [hs3_eq]; simp [FSState.setInode, AssocMap.get_set_ne _ _ hnd, AssocMap.get_set_ne _ _ hns]
    by_cases hsd_dd : srcDir = dstDir
    · subst hsd_dd
      by_cases h1 : i = srcDir
      · subst h1; rw [hsd] at hi
        simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
        rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
        exact ⟨sm, su, sg, (ses.set srcName dstIno).set dstName srcIno, sa, ts, ts, sxa, by
          rw [hpre]; simp [s1, FSState.setInode, AssocMap.get_set_eq]⟩
      · exact ⟨m', u', g', es', a', mt', ct', xa', by
          rw [hpre]; simp [s1, FSState.setInode, AssocMap.get_set_ne _ _ h1, hi]⟩
    · have hbf : (srcDir == dstDir) = false := beq_false_of_ne hsd_dd
      by_cases h1 : i = dstDir
      · subst h1; rw [hdd] at hi
        simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
        rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
        exact ⟨dm, du, dg, des.set dstName srcIno, da, ts, ts, dxa, by
          rw [hpre]; simp [s1, hbf, FSState.setInode, AssocMap.get_set_eq]⟩
      · by_cases h2 : i = srcDir
        · subst h2; rw [hsd] at hi
          simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
          rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
          exact ⟨sm, su, sg, ses.set srcName dstIno, sa, ts, ts, sxa, by
            rw [hpre]; simp [s1, hbf, FSState.setInode, AssocMap.get_set_ne _ _ h1, AssocMap.get_set_eq]⟩
        · exact ⟨m', u', g', es', a', mt', ct', xa', by
            rw [hpre]; simp [s1, hbf, FSState.setInode, AssocMap.get_set_ne _ _ h1, AssocMap.get_set_ne _ _ h2, hi]⟩
  have hDirP_src : ∀ p es, srcNode.data = .dir p es → s3.IsDirWithParent srcIno (some dstDir) := by
    intro p es hdata
    have hk : srcNode.kind = .dir := by
      cases srcNode with | mk k _ _ _ d _ _ _ _ => cases k <;> simp_all [Inode.kindMatchesData]
    exact ⟨srcNode.mode, srcNode.uid, srcNode.gid, es, srcNode.atime, srcNode.mtime, ts, srcNode.xattrs, by
      rw [hs3_eq]
      simp only [FSState.setInode, AssocMap.get_set_ne _ _ hne_ino.symm, AssocMap.get_set_eq,
                 srcNode', hdata, hk]⟩
  have hDirP_dst : ∀ p es, dstNode.data = .dir p es → s3.IsDirWithParent dstIno (some srcDir) := by
    intro p es hdata
    have hk : dstNode.kind = .dir := by
      cases dstNode with | mk k _ _ _ d _ _ _ _ => cases k <;> simp_all [Inode.kindMatchesData]
    exact ⟨dstNode.mode, dstNode.uid, dstNode.gid, es, dstNode.atime, dstNode.mtime, ts, dstNode.xattrs, by
      rw [hs3_eq]
      simp only [FSState.setInode, AssocMap.get_set_eq, dstNode', hdata, hk]⟩
  have hDir_old_of_data : ∀ {i n p es}, s.inodes.get i = some n → n.kindMatchesData →
      n.data = .dir p es → ∃ q, s.IsDirWithParent i q := by
    intro i n p es hg hkm hd
    cases n with | mk k m u g d a mt ct xa =>
      cases k <;> simp_all [Inode.kindMatchesData]
      exact ⟨p, m, u, g, es, a, mt, ct, xa, hg⟩
  exact
    { clock_valid := by rw [hs3_clock]; exact hwf.clock_valid
      root_exists := by
        rcases hwf.root_exists with ⟨mr, ur, gr, esr, ar, mtr, ctr, xar, hr⟩
        exact hDirP_of_old FSState.rootIno (some FSState.rootIno) hsrc_ne_root.symm hdst_ne_root.symm
          ⟨mr, ur, gr, esr, ar, mtr, ctr, xar, hr⟩
      inodes_wf := by
        intro i n hi
        change n.kindMatchesData ∧ n.timestampsValid ∧ i < s3.nextIno
        rw [hs3_nextIno]
        rw [hs3_eq] at hi; simp only [FSState.setInode, AssocMap.get_set_cases] at hi
        by_cases h0 : i = dstIno
        · subst h0; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
          cases hd0 : dstNode.data with
          | file _ =>
            simp only [dstNode', hd0]
            exact ⟨by simp only [Inode.kindMatchesData]; rw [← hd0]; exact hdi_km,
                   ⟨hdi_ts.1, hdi_ts.2.1, hts⟩, hdi_lt⟩
          | symlink _ =>
            simp only [dstNode', hd0]
            exact ⟨by simp only [Inode.kindMatchesData]; rw [← hd0]; exact hdi_km,
                   ⟨hdi_ts.1, hdi_ts.2.1, hts⟩, hdi_lt⟩
          | dir _ _ =>
            simp only [dstNode', hd0]
            have hk : dstNode.kind = .dir := by cases dstNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
            exact ⟨by simp [Inode.kindMatchesData, hk], ⟨hdi_ts.1, hdi_ts.2.1, hts⟩, hdi_lt⟩
        · simp only [h0, ↓reduceIte] at hi
          by_cases h1 : i = srcIno
          · subst h1; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
            cases hs0 : srcNode.data with
            | file _ =>
              simp only [srcNode', hs0]
              exact ⟨by simp only [Inode.kindMatchesData]; rw [← hs0]; exact hsi_km,
                     ⟨hsi_ts.1, hsi_ts.2.1, hts⟩, hsi_lt⟩
            | symlink _ =>
              simp only [srcNode', hs0]
              exact ⟨by simp only [Inode.kindMatchesData]; rw [← hs0]; exact hsi_km,
                     ⟨hsi_ts.1, hsi_ts.2.1, hts⟩, hsi_lt⟩
            | dir _ _ =>
              simp only [srcNode', hs0]
              have hk : srcNode.kind = .dir := by cases srcNode with | mk k m u g d a mt ct xa => cases k <;> simp_all [Inode.kindMatchesData]
              exact ⟨by simp [Inode.kindMatchesData, hk], ⟨hsi_ts.1, hsi_ts.2.1, hts⟩, hsi_lt⟩
          · simp only [h1, ↓reduceIte] at hi
            dsimp only [s1] at hi
            by_cases hsd_dd : srcDir = dstDir
            · subst hsd_dd
              simp only [beq_self_eq_true, ↓reduceIte, FSState.setInode, AssocMap.get_set_cases] at hi
              by_cases h2 : i = srcDir
              · subst h2; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
                exact ⟨trivial, ⟨hsa, hts, hts⟩, hsd_lt⟩
              · simp only [h2, ↓reduceIte] at hi; exact hwf.inodes_wf i n hi
            · have hbf : (srcDir == dstDir) = false := beq_false_of_ne hsd_dd
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, FSState.setInode, AssocMap.get_set_cases] at hi
              by_cases h2 : i = dstDir
              · subst h2; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
                exact ⟨trivial, ⟨hda, hts, hts⟩, hdd_lt⟩
              · simp only [h2, ↓reduceIte] at hi
                by_cases h3 : i = srcDir
                · subst h3; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
                  exact ⟨trivial, ⟨hsa, hts, hts⟩, hsd_lt⟩
                · simp only [h3, ↓reduceIte] at hi; exact hwf.inodes_wf i n hi
      entries_wf := by
        intro d' n c he
        rcases hEntry_cases d' n c he with ⟨_, hn, hc⟩ | ⟨_, hn, hc⟩ | ⟨hold, _, _⟩
        · rw [hn, hc]; exact ⟨hvalid_src, hSome dstIno (by simp [hdi])⟩
        · rw [hn, hc]; exact ⟨hvalid_dst, hSome srcIno (by simp [hsi])⟩
        · rcases hwf.entries_wf d' n c hold with ⟨hv, hs⟩; exact ⟨hv, hSome c hs⟩
      dir_single_parent := by
        intro d₁ n₁ d₂ n₂ c h1 h2 ⟨q, hq⟩
        have hq_old : ∃ q0, s.IsDirWithParent c q0 := by
          rcases hDirP_cases c q hq with ⟨hc, _, p, es, hd⟩ | ⟨hc, _, p, es, hd⟩ | ⟨_, _, hq'⟩
          · rw [hc]; exact hDir_old_of_data hsi hsi_km hd
          · rw [hc]; exact hDir_old_of_data hdi hdi_km hd
          · exact ⟨q, hq'⟩
        rcases hEntry_cases d₁ n₁ c h1 with ⟨hd1, hn1, hc1⟩ | ⟨hd1, hn1, hc1⟩ | ⟨hold1, hne1s, hne1d⟩
        · rcases hEntry_cases d₂ n₂ c h2 with ⟨hd2, hn2, _⟩ | ⟨_, _, hc2⟩ | ⟨hold2, _, hne2d⟩
          · exact ⟨hd1.trans hd2.symm, hn1.trans hn2.symm⟩
          · exact absurd (hc1.symm.trans hc2) hne_ino
          · rw [hc1] at hold2 hq_old
            exact absurd (hwf.dir_single_parent d₂ n₂ dstDir dstName dstIno hold2 hdst_has hq_old) hne2d
        · rcases hEntry_cases d₂ n₂ c h2 with ⟨_, _, hc2⟩ | ⟨hd2, hn2, _⟩ | ⟨hold2, hne2s, _⟩
          · exact absurd (hc2.symm.trans hc1) hne_ino
          · exact ⟨hd1.trans hd2.symm, hn1.trans hn2.symm⟩
          · rw [hc1] at hold2 hq_old
            exact absurd (hwf.dir_single_parent d₂ n₂ srcDir srcName srcIno hold2 hsrc_has hq_old) hne2s
        · rcases hEntry_cases d₂ n₂ c h2 with ⟨_, _, hc2⟩ | ⟨_, _, hc2⟩ | ⟨hold2, _, _⟩
          · rw [hc2] at hold1 hq_old
            exact absurd (hwf.dir_single_parent d₁ n₁ dstDir dstName dstIno hold1 hdst_has hq_old) hne1d
          · rw [hc2] at hold1 hq_old
            exact absurd (hwf.dir_single_parent d₁ n₁ srcDir srcName srcIno hold1 hsrc_has hq_old) hne1s
          · exact hwf.dir_single_parent d₁ n₁ d₂ n₂ c hold1 hold2 hq_old
      named_dir_parent_agrees := by
        intro d' n c q h1 hq
        rcases hDirP_cases c q hq with ⟨hc, hqd, p, es, hd⟩ | ⟨hc, hqs, p, es, hd⟩ | ⟨hns, hnd, hq'⟩
        · rw [hc] at h1; rw [hqd]
          rcases hEntry_cases d' n srcIno h1 with ⟨_, _, hc'⟩ | ⟨hd', _, _⟩ | ⟨hold, hneS, _⟩
          · exact absurd hc' hne_ino.symm
          · exact congrArg some hd'.symm
          · exact absurd (hwf.dir_single_parent d' n srcDir srcName srcIno hold hsrc_has
              (hDir_old_of_data hsi hsi_km hd)) hneS
        · rw [hc] at h1; rw [hqs]
          rcases hEntry_cases d' n dstIno h1 with ⟨hd', _, _⟩ | ⟨_, _, hc'⟩ | ⟨hold, _, hneD⟩
          · exact congrArg some hd'.symm
          · exact absurd hc' hne_ino
          · exact absurd (hwf.dir_single_parent d' n dstDir dstName dstIno hold hdst_has
              (hDir_old_of_data hdi hdi_km hd)) hneD
        · rcases hEntry_cases d' n c h1 with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨hold, _, _⟩
          · exact absurd hc hnd
          · exact absurd hc hns
          · exact hwf.named_dir_parent_agrees d' n c q hold hq'
      dir_parent_exists := by
        intro c q hq
        rcases hDirP_cases c (some q) hq with ⟨_, hqd, _⟩ | ⟨_, hqs, _⟩ | ⟨_, _, hq'⟩
        · simp only [Option.some.injEq] at hqd; rw [hqd]; exact hSome dstDir (by simp [hdd])
        · simp only [Option.some.injEq] at hqs; rw [hqs]; exact hSome srcDir (by simp [hsd])
        · exact hSome q (hwf.dir_parent_exists c q hq')
      dir_acyclic := by
        rcases hwf.dir_acyclic with ⟨depth, hdep⟩
        let shift := max (depth dstDir) (depth srcDir) + 1
        let inS (i : InodeId) : Bool :=
          match srcNode.data with
          | .dir _ _ => isSubtreeOf s srcIno i s.nextIno
          | _ => false
        let inD (i : InodeId) : Bool :=
          match dstNode.data with
          | .dir _ _ => isSubtreeOf s dstIno i s.nextIno
          | _ => false
        refine ⟨fun i => depth i + (if inS i then shift else 0) + (if inD i then shift else 0), ?_⟩
        intro c q hne_root hq
        have hsd_not_inS : inS srcDir = false := by
          dsimp only [inS]; cases h : srcNode.data <;> first | rfl | exact hnot_src_src h
        have hsd_not_inD : inD srcDir = false := by
          dsimp only [inD]; cases h : dstNode.data <;> first | rfl | exact hnot_dst_src h
        have hdd_not_inS : inS dstDir = false := by
          dsimp only [inS]; cases h : srcNode.data <;> first | rfl | exact hnot_src_dst h
        have hdd_not_inD : inD dstDir = false := by
          dsimp only [inD]; cases h : dstNode.data <;> first | rfl | exact hnot_dst_dst h
        rcases hDirP_cases c (some q) hq with ⟨hc, hqd, p, es, hd⟩ | ⟨hc, hqs, p, es, hd⟩ | ⟨hns, hnd, hq'⟩
        · simp only [Option.some.injEq] at hqd; rw [hc, hqd]
          have hself : inS srcIno = true := by
            dsimp only [inS]; rw [hd]; exact isSubtreeOf_self_true hwf hsi_lt
          simp only [hdd_not_inS, hdd_not_inD, hself, Bool.false_eq_true, ↓reduceIte]
          split <;> omega
        · simp only [Option.some.injEq] at hqs; rw [hc, hqs]
          have hself : inD dstIno = true := by
            dsimp only [inD]; rw [hd]; exact isSubtreeOf_self_true hwf hdi_lt
          simp only [hsd_not_inS, hsd_not_inD, hself, Bool.false_eq_true, ↓reduceIte]
          split <;> omega
        · have hs_step : inS c = inS q := by
            dsimp only [inS]; cases srcNode.data <;> first | rfl | exact isSubtreeOf_step_eq hwf hns hne_root hq'
          have hd_step : inD c = inD q := by
            dsimp only [inD]; cases dstNode.data <;> first | rfl | exact isSubtreeOf_step_eq hwf hnd hne_root hq'
          have hlt := hdep c q hne_root hq'
          dsimp only; rw [hs_step, hd_step]; omega
      ofds_wf := by
        intro oid ofd h
        change s3.openFiles.get oid = some ofd at h
        change oid < s3.nextOfd ∧ (s3.inodes.get ofd.ino).isSome = true
        rw [hs3_openFiles] at h; rw [hs3_nextOfd]
        rcases hwf.ofds_wf oid ofd h with ⟨hl, hs⟩
        exact ⟨hl, hSome ofd.ino hs⟩
      procs_wf := by
        intro pid proc h
        change s3.procs.get pid = some proc at h
        rw [hs3_procs] at h; rw [hs3_nextFd, hs3_openFiles]
        rcases hwf.procs_wf pid proc h with ⟨⟨q, hq⟩, hfd⟩
        refine ⟨?_, hfd⟩
        by_cases hcs : proc.cwd = srcIno
        · rw [hcs] at hq ⊢
          rcases hq with ⟨m', u', g', es', a', mt', ct', xa', hg⟩
          rw [hsi] at hg; cases hg
          exact ⟨some dstDir, hDirP_src _ _ rfl⟩
        · by_cases hcd : proc.cwd = dstIno
          · rw [hcd] at hq ⊢
            rcases hq with ⟨m', u', g', es', a', mt', ct', xa', hg⟩
            rw [hdi] at hg; cases hg
            exact ⟨some srcDir, hDirP_dst _ _ rfl⟩
          · exact ⟨q, hDirP_of_old proc.cwd q hcs hcd hq⟩
      locks_wf := by
        intro e he; change e ∈ s3.locks at he; rw [hs3_locks] at he
        exact hSome e.1 (hwf.locks_wf e he)
      locks_consistent := by
        change ∀ l₁ ∈ s3.locks, ∀ l₂ ∈ s3.locks, l₁.1 = l₂.1 → locksConflict l₁.2 l₂.2 = false
        rw [hs3_locks]; exact hwf.locks_consistent }


end BashLean.PosixFS.Proofs
