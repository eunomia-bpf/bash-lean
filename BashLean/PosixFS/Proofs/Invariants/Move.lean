-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Ops
import BashLean.PosixFS.Proofs.Hoare

/-!
# Directory Acyclicity, Rename & Atomic `RENAME_EXCHANGE` Preservation

Split out from `BashLean.PosixFS.Proofs.Invariants` for faster incremental compilation.
-/

namespace BashLean.PosixFS.Proofs

/-! ## Pigeonhole and `isSubtreeOf` Fuel-Stability -/

theorem nodup_lt_length_le (n : Nat) :
    ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  induction n with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => simp
    | cons x _ =>
      have := hlt x (List.mem_cons_self ..)
      omega
  | succ n ih =>
    intro l hnd hlt
    by_cases hn : n ∈ l
    · have hnd' : (l.erase n).Nodup := hnd.erase n
      have hlt' : ∀ x ∈ l.erase n, x < n := by
        intro x hx
        have hmem : x ∈ l := List.mem_of_mem_erase hx
        have hxlt : x < n + 1 := hlt x hmem
        have hxne : x ≠ n := (List.Nodup.mem_erase_iff hnd).mp hx |>.1
        omega
      have hle : (l.erase n).length ≤ n := ih (l.erase n) hnd' hlt'
      have hlen : (l.erase n).length = l.length - 1 := List.length_erase_of_mem hn
      have hpos : 0 < l.length := List.length_pos_of_mem hn
      omega
    · have hlt' : ∀ x ∈ l, x < n := by
        intro x hx
        have hxlt : x < n + 1 := hlt x hx
        have hxne : x ≠ n := fun heq => hn (heq ▸ hx)
        omega
      exact Nat.le_trans (ih l hnd hlt') (Nat.le_succ n)

theorem isDirWithParent_of_dirParent_eq_some {s : FSState} {c p : InodeId}
    (h : s.dirParent c = some p) : s.IsDirWithParent c (some p) := by
  unfold FSState.dirParent at h
  cases hc : s.inodes.get c with
  | none => simp [hc] at h
  | some node =>
    cases node with
    | mk kind mode uid gid data at_ mt_ ct_ xa =>
      cases kind <;> cases data <;> simp [hc] at h
      subst h
      exact ⟨mode, uid, gid, _, at_, mt_, ct_, xa, hc⟩

theorem ne_root_of_dirParent_ne_self {s : FSState} (hwf : s.WF) {c p : InodeId}
    (h : s.dirParent c = some p) (hne : p ≠ c) : c ≠ FSState.rootIno := by
  intro heq; subst heq
  rcases hwf.root_exists with ⟨m, u, g, es, a, mt, ct, xa, hr⟩
  unfold FSState.dirParent at h
  simp [hr] at h
  exact hne h.symm

theorem isSubtreeOf_chain_of_diff {s : FSState} (hwf : s.WF)
    {depth : InodeId → Nat}
    (hdep : ∀ c p, c ≠ FSState.rootIno → s.IsDirWithParent c (some p) → depth p < depth c)
    (k : Nat) (anc cand : InodeId)
    (h1 : isSubtreeOf s anc cand (k + 1) = true)
    (h0 : isSubtreeOf s anc cand k = false) :
    ∃ l : List InodeId,
      l.length = k + 2 ∧ l.Nodup ∧ (∀ x ∈ l, x < s.nextIno) ∧ (∀ x ∈ l, depth x ≤ depth cand) := by
  induction k generalizing cand with
  | zero =>
    simp only [isSubtreeOf] at h0 h1
    have hca : (cand == anc) = false := h0
    simp only [hca, Bool.false_eq_true, ↓reduceIte] at h1
    cases hp : s.dirParent cand with
    | none => simp [hp] at h1
    | some p =>
      simp only [hp] at h1
      by_cases hpc : p = cand
      · subst hpc; simp at h1
      · have hbp : (p == cand) = false := beq_false_of_ne hpc
        simp only [hbp, Bool.false_eq_true, ↓reduceIte] at h1
        have hdir : s.IsDirWithParent cand (some p) := isDirWithParent_of_dirParent_eq_some hp
        have hne_root : cand ≠ FSState.rootIno := ne_root_of_dirParent_ne_self hwf hp hpc
        have hplt : depth p < depth cand := hdep cand p hne_root hdir
        have hcand_lt : cand < s.nextIno := by
          rcases hdir with ⟨_, _, _, _, _, _, _, _, hc⟩
          exact (hwf.inodes_wf cand _ hc).2.2
        have hp_lt : p < s.nextIno := by
          have hs := hwf.dir_parent_exists cand p hdir
          cases hgp : s.inodes.get p with
          | none => simp [hgp] at hs
          | some pn => exact (hwf.inodes_wf p pn hgp).2.2
        refine ⟨[cand, p], rfl, ?_, ?_, ?_⟩
        · simp [List.nodup_cons, Ne.symm hpc]
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Nat.le_refl _
          · exact Nat.le_of_lt hplt
  | succ k ih =>
    unfold isSubtreeOf at h0 h1
    by_cases hca : cand = anc
    · subst hca; simp at h0
    · have hbca : (cand == anc) = false := beq_false_of_ne hca
      simp only [hbca, Bool.false_eq_true, ↓reduceIte] at h0 h1
      cases hp : s.dirParent cand with
      | none => simp [hp] at h1
      | some p =>
        simp only [hp] at h0 h1
        by_cases hpc : p = cand
        · subst hpc; simp at h1
        · have hbp : (p == cand) = false := beq_false_of_ne hpc
          simp only [hbp, Bool.false_eq_true, ↓reduceIte] at h0 h1
          have hdir : s.IsDirWithParent cand (some p) := isDirWithParent_of_dirParent_eq_some hp
          have hne_root : cand ≠ FSState.rootIno := ne_root_of_dirParent_ne_self hwf hp hpc
          have hplt : depth p < depth cand := hdep cand p hne_root hdir
          have hcand_lt : cand < s.nextIno := by
            rcases hdir with ⟨_, _, _, _, _, _, _, _, hc⟩
            exact (hwf.inodes_wf cand _ hc).2.2
          rcases ih p h1 h0 with ⟨l, hlen, hnd, hlt, hdle⟩
          refine ⟨cand :: l, by simp [hlen], ?_, ?_, ?_⟩
          · refine List.nodup_cons.mpr ⟨?_, hnd⟩
            intro hmem
            have := hdle cand hmem
            omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact hcand_lt
            · exact hlt x hrest
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact Nat.le_refl _
            · exact Nat.le_trans (hdle x hrest) (Nat.le_of_lt hplt)

theorem isSubtreeOf_mono {s : FSState} {anc cand : InodeId} {k₁ k₂ : Nat}
    (hle : k₁ ≤ k₂) (h : isSubtreeOf s anc cand k₁ = true) :
    isSubtreeOf s anc cand k₂ = true := by
  induction k₁ generalizing cand k₂ with
  | zero =>
    simp [isSubtreeOf] at h; subst h
    cases k₂ <;> simp [isSubtreeOf]
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      unfold isSubtreeOf at h ⊢
      by_cases hca : cand = anc
      · subst hca; simp
      · have hbca : (cand == anc) = false := beq_false_of_ne hca
        simp only [hbca, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hp : s.dirParent cand with
        | none => simp [hp] at h
        | some p =>
          simp only [hp] at h ⊢
          by_cases hpc : p = cand
          · subst hpc; simp at h
          · have hbp : (p == cand) = false := beq_false_of_ne hpc
            simp only [hbp, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact ih (by omega) h

theorem isSubtreeOf_succ_eq {s : FSState} (hwf : s.WF) (anc cand : InodeId) :
    isSubtreeOf s anc cand (s.nextIno + 1) = isSubtreeOf s anc cand s.nextIno := by
  cases h0 : isSubtreeOf s anc cand s.nextIno with
  | true => exact isSubtreeOf_mono (Nat.le_succ _) h0
  | false =>
    cases h1 : isSubtreeOf s anc cand (s.nextIno + 1) with
    | false => rfl
    | true =>
      rcases hwf.dir_acyclic with ⟨depth, hdep⟩
      rcases isSubtreeOf_chain_of_diff hwf hdep s.nextIno anc cand h1 h0 with
        ⟨l, hlen, hnd, hlt, _⟩
      have hle : l.length ≤ s.nextIno := nodup_lt_length_le s.nextIno l hnd hlt
      omega

theorem isSubtreeOf_step_eq {s : FSState} (hwf : s.WF)
    {anc c p : InodeId} (hca : c ≠ anc) (hne_root : c ≠ FSState.rootIno)
    (hdir : s.IsDirWithParent c (some p)) :
    isSubtreeOf s anc c s.nextIno = isSubtreeOf s anc p s.nextIno := by
  rw [← isSubtreeOf_succ_eq hwf anc c]
  rw [isSubtreeOf]
  have hbca : (c == anc) = false := beq_false_of_ne hca
  simp only [hbca, Bool.false_eq_true, ↓reduceIte]
  rcases hdir with ⟨m, u, g, es, a, mt, ct, xa, hc⟩
  have hdp : s.dirParent c = some p := by simp [FSState.dirParent, hc]
  simp only [hdp]
  rcases hwf.dir_acyclic with ⟨depth, hdep⟩
  have hlt : depth p < depth c := hdep c p hne_root ⟨m, u, g, es, a, mt, ct, xa, hc⟩
  have hpc : p ≠ c := by intro heq; subst heq; omega
  simp [beq_false_of_ne hpc]

theorem isSubtreeOf_self_true {s : FSState} (_hwf : s.WF) {i : InodeId}
    (hlt : i < s.nextIno) : isSubtreeOf s i i s.nextIno = true := by
  cases hn : s.nextIno with
  | zero => rw [hn] at hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ k => simp [isSubtreeOf]

theorem depth_lt_of_isSubtreeOf {s : FSState} (hwf : s.WF)
    {depth : InodeId → Nat}
    (hdep : ∀ c p, c ≠ FSState.rootIno → s.IsDirWithParent c (some p) → depth p < depth c)
    {anc cand : InodeId} {k : Nat}
    (hsub : isSubtreeOf s anc cand k = true) : depth anc ≤ depth cand := by
  induction k generalizing cand with
  | zero => simp [isSubtreeOf] at hsub; subst hsub; exact Nat.le_refl _
  | succ k ih =>
    unfold isSubtreeOf at hsub
    by_cases hca : cand = anc
    · subst hca; exact Nat.le_refl _
    · have hbca : (cand == anc) = false := beq_false_of_ne hca
      simp only [hbca, Bool.false_eq_true, ↓reduceIte] at hsub
      cases hp : s.dirParent cand with
      | none => simp [hp] at hsub
      | some p =>
        simp only [hp] at hsub
        by_cases hpc : p = cand
        · subst hpc; simp at hsub
        · simp only [beq_false_of_ne hpc, Bool.false_eq_true, ↓reduceIte] at hsub
          have hdir := isDirWithParent_of_dirParent_eq_some hp
          have hnr := ne_root_of_dirParent_ne_self hwf hp hpc
          exact Nat.le_trans (ih hsub) (Nat.le_of_lt (hdep cand p hnr hdir))


/-! ## Directory Rename & Atomic `RENAME_EXCHANGE` Preservation -/

theorem renameDir_wf {s : FSState} (hwf : s.WF)
    {srcDir dstDir srcIno : InodeId}
    {sm dm srcM : UInt32} {su du srcU : Uid} {sg dg srcG : Gid}
    {sp dp srcP : Option InodeId}
    {ses des srcEs : AssocMap String InodeId}
    {sa da srcA smt dmt srcMt sct dct srcCt ts : Timestamp}
    {sxa dxa srcXa : AssocMap String (List UInt8)}
    {srcName dstName : String}
    (hts : ts.valid)
    (hsd : s.inodes.get srcDir = some ⟨.dir, sm, su, sg, .dir sp ses, sa, smt, sct, sxa⟩)
    (hdd : s.inodes.get dstDir = some ⟨.dir, dm, du, dg, .dir dp des, da, dmt, dct, dxa⟩)
    (hsi : s.inodes.get srcIno = some ⟨.dir, srcM, srcU, srcG, .dir srcP srcEs, srcA, srcMt, srcCt, srcXa⟩)
    (hsrc_entry : ses.get srcName = some srcIno)
    (hsrc_ne_root : srcIno ≠ FSState.rootIno)
    (hnot_sub : isSubtreeOf s srcIno dstDir s.nextIno = false)
    (hvalid_dst : isValidComponent dstName = true)
    (hdiff_name : srcDir = dstDir → srcName ≠ dstName) :
    let s1 :=
      if srcDir == dstDir then
        s.setInode srcDir ⟨.dir, sm, su, sg, .dir sp ((ses.erase srcName).set dstName srcIno), sa, ts, ts, sxa⟩
      else
        (s.setInode srcDir ⟨.dir, sm, su, sg, .dir sp (ses.erase srcName), sa, ts, ts, sxa⟩).setInode
          dstDir ⟨.dir, dm, du, dg, .dir dp (des.set dstName srcIno), da, ts, ts, dxa⟩
    (s1.setInode srcIno ⟨.dir, srcM, srcU, srcG, .dir (some dstDir) srcEs, srcA, srcMt, ts, srcXa⟩).WF := by
  intro s1
  let s2 := s1.setInode srcIno ⟨.dir, srcM, srcU, srcG, .dir (some dstDir) srcEs, srcA, srcMt, ts, srcXa⟩
  have hs2_nextIno : s2.nextIno = s.nextIno := by simp only [s2, s1, FSState.setInode]; split <;> rfl
  have hs2_openFiles : s2.openFiles = s.openFiles := by simp only [s2, s1, FSState.setInode]; split <;> rfl
  have hs2_nextOfd : s2.nextOfd = s.nextOfd := by simp only [s2, s1, FSState.setInode]; split <;> rfl
  have hs2_procs : s2.procs = s.procs := by simp only [s2, s1, FSState.setInode]; split <;> rfl
  have hs2_nextFd : s2.nextFd = s.nextFd := by simp only [s2, s1, FSState.setInode]; split <;> rfl
  have hs2_locks : s2.locks = s.locks := by simp only [s2, s1, FSState.setInode]; split <;> rfl
  have hs2_clock : s2.clock = s.clock := by simp only [s2, s1, FSState.setInode]; split <;> rfl
  have hsd_lt : srcDir < s.nextIno := (hwf.inodes_wf srcDir _ hsd).2.2
  have hdd_lt : dstDir < s.nextIno := (hwf.inodes_wf dstDir _ hdd).2.2
  have hsi_lt : srcIno < s.nextIno := (hwf.inodes_wf srcIno _ hsi).2.2
  have hsa : sa.valid := (hwf.inodes_wf srcDir _ hsd).2.1.1
  have hda : da.valid := (hwf.inodes_wf dstDir _ hdd).2.1.1
  have hsrcA : srcA.valid := (hwf.inodes_wf srcIno _ hsi).2.1.1
  have hsrcMt : srcMt.valid := (hwf.inodes_wf srcIno _ hsi).2.1.2.1
  have hsrc_has : s.HasDirEntry srcDir srcName srcIno :=
    ⟨sm, su, sg, sp, ses, sa, smt, sct, sxa, hsd, hsrc_entry⟩
  have hsrcP_eq : srcP = some srcDir :=
    hwf.named_dir_parent_agrees srcDir srcName srcIno srcP hsrc_has
      ⟨srcM, srcU, srcG, srcEs, srcA, srcMt, srcCt, srcXa, hsi⟩
  have hsd_ne_si : srcDir ≠ srcIno := by
    rcases hwf.dir_acyclic with ⟨depth, hdep⟩
    have hlt := hdep srcIno srcDir hsrc_ne_root
      ⟨srcM, srcU, srcG, srcEs, srcA, srcMt, srcCt, srcXa, hsrcP_eq ▸ hsi⟩
    intro heq; subst heq; omega
  have hdd_ne_si : dstDir ≠ srcIno := by
    intro heq; subst heq
    rw [isSubtreeOf_self_true hwf hsi_lt] at hnot_sub
    cases hnot_sub
  have hSome : ∀ i, (s.inodes.get i).isSome = true → (s2.inodes.get i).isSome = true := by
    intro i hi
    simp only [s2, s1, FSState.setInode]
    split
    · simp only [AssocMap.get_set_cases]; split <;> first | rfl | (split <;> first | rfl | exact hi)
    · simp only [AssocMap.get_set_cases]; split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | exact hi))
  have hEntry_cases : ∀ d' n c, s2.HasDirEntry d' n c →
      (d' = dstDir ∧ n = dstName ∧ c = srcIno) ∨
      (s.HasDirEntry d' n c ∧ ¬(d' = srcDir ∧ n = srcName)) := by
    rintro d' n c ⟨m', u', g', p', es', a', mt', ct', xa', hget, he⟩
    simp only [s2, s1, FSState.setInode] at hget
    by_cases hsi_eq : d' = srcIno
    · subst hsi_eq
      simp only [AssocMap.get_set_eq, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hget
      rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
      right
      exact ⟨⟨srcM, srcU, srcG, srcP, srcEs, srcA, srcMt, srcCt, srcXa, hsi, he⟩,
             fun h => hsd_ne_si h.1.symm⟩
    · simp only [AssocMap.get_set_ne _ _ hsi_eq] at hget
      by_cases hsd_dd : srcDir = dstDir
      · subst hsd_dd
        simp only [beq_self_eq_true, ↓reduceIte, AssocMap.get_set_cases] at hget
        by_cases h1 : d' = srcDir
        · subst h1
          simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hget
          rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
          simp only [AssocMap.get_set_cases] at he
          by_cases hn : n = dstName
          · subst hn; simp only [↓reduceIte, Option.some.injEq] at he; subst he
            left; exact ⟨rfl, rfl, rfl⟩
          · simp only [hn, ↓reduceIte, AssocMap.get_erase_cases] at he
            by_cases hsn : n = srcName
            · subst hsn; simp at he
            · simp only [hsn, ↓reduceIte] at he
              right; exact ⟨⟨sm, su, sg, sp, ses, sa, smt, sct, sxa, hsd, he⟩, fun h => hsn h.2⟩
        · simp only [h1, ↓reduceIte] at hget
          right; exact ⟨⟨m', u', g', p', es', a', mt', ct', xa', hget, he⟩, fun h => h1 h.1⟩
      · have hbf : (srcDir == dstDir) = false := beq_false_of_ne hsd_dd
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, AssocMap.get_set_cases] at hget
        by_cases h1 : d' = dstDir
        · subst h1
          simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hget
          rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
          simp only [AssocMap.get_set_cases] at he
          by_cases hn : n = dstName
          · subst hn; simp only [↓reduceIte, Option.some.injEq] at he; subst he
            left; exact ⟨rfl, rfl, rfl⟩
          · simp only [hn, ↓reduceIte] at he
            right; exact ⟨⟨dm, du, dg, dp, des, da, dmt, dct, dxa, hdd, he⟩, fun h => hsd_dd h.1.symm⟩
        · simp only [h1, ↓reduceIte] at hget
          by_cases h2 : d' = srcDir
          · subst h2
            simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hget
            rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
            simp only [AssocMap.get_erase_cases] at he
            by_cases hsn : n = srcName
            · subst hsn; simp at he
            · simp only [hsn, ↓reduceIte] at he
              right; exact ⟨⟨sm, su, sg, sp, ses, sa, smt, sct, sxa, hsd, he⟩, fun h => hsn h.2⟩
          · simp only [h2, ↓reduceIte] at hget
            right; exact ⟨⟨m', u', g', p', es', a', mt', ct', xa', hget, he⟩, fun h => h2 h.1⟩
  have hDirP_cases : ∀ i q, s2.IsDirWithParent i q →
      (i = srcIno ∧ q = some dstDir) ∨ (i ≠ srcIno ∧ s.IsDirWithParent i q) := by
    rintro i q ⟨m', u', g', es', a', mt', ct', xa', hi⟩
    simp only [s2, s1, FSState.setInode] at hi
    by_cases hsi_eq : i = srcIno
    · subst hsi_eq
      simp only [AssocMap.get_set_eq, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
      rcases hi with ⟨_, _, _, _, ⟨hq, _⟩, _, _, _, _⟩
      left; exact ⟨rfl, hq.symm⟩
    · simp only [AssocMap.get_set_ne _ _ hsi_eq] at hi
      right; refine ⟨hsi_eq, ?_⟩
      by_cases hsd_dd : srcDir = dstDir
      · subst hsd_dd
        simp only [beq_self_eq_true, ↓reduceIte, AssocMap.get_set_cases] at hi
        by_cases h1 : i = srcDir
        · subst h1
          simp only [↓reduceIte, Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
          rcases hi with ⟨_, _, _, _, ⟨hq, _⟩, _, _, _, _⟩; subst hq
          exact ⟨sm, su, sg, ses, sa, smt, sct, sxa, hsd⟩
        · simp only [h1, ↓reduceIte] at hi; exact ⟨m', u', g', es', a', mt', ct', xa', hi⟩
      · have hbf : (srcDir == dstDir) = false := beq_false_of_ne hsd_dd
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, AssocMap.get_set_cases] at hi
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
  have hDirP_of_old : ∀ i q, i ≠ srcIno → s.IsDirWithParent i q → s2.IsDirWithParent i q := by
    rintro i q hne ⟨m', u', g', es', a', mt', ct', xa', hi⟩
    by_cases hsd_dd : srcDir = dstDir
    · subst hsd_dd
      by_cases h1 : i = srcDir
      · subst h1; rw [hsd] at hi
        simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
        rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
        exact ⟨sm, su, sg, (ses.erase srcName).set dstName srcIno, sa, ts, ts, sxa, by
          simp only [s2, s1, FSState.setInode, AssocMap.get_set_ne _ _ hne,
            beq_self_eq_true, ↓reduceIte, AssocMap.get_set_eq]⟩
      · exact ⟨m', u', g', es', a', mt', ct', xa', by
          simp only [s2, s1, FSState.setInode, AssocMap.get_set_ne _ _ hne,
            beq_self_eq_true, ↓reduceIte, AssocMap.get_set_ne _ _ h1, hi]⟩
    · have hbf : (srcDir == dstDir) = false := beq_false_of_ne hsd_dd
      by_cases h1 : i = dstDir
      · subst h1; rw [hdd] at hi
        simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
        rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
        exact ⟨dm, du, dg, des.set dstName srcIno, da, ts, ts, dxa, by
          simp only [s2, s1, FSState.setInode, AssocMap.get_set_ne _ _ hne,
            hbf, Bool.false_eq_true, ↓reduceIte, AssocMap.get_set_eq]⟩
      · by_cases h2 : i = srcDir
        · subst h2; rw [hsd] at hi
          simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
          rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
          exact ⟨sm, su, sg, ses.erase srcName, sa, ts, ts, sxa, by
            simp only [s2, s1, FSState.setInode, AssocMap.get_set_ne _ _ hne,
              hbf, Bool.false_eq_true, ↓reduceIte, AssocMap.get_set_ne _ _ h1, AssocMap.get_set_eq]⟩
        · exact ⟨m', u', g', es', a', mt', ct', xa', by
            simp only [s2, s1, FSState.setInode, AssocMap.get_set_ne _ _ hne,
              hbf, Bool.false_eq_true, ↓reduceIte, AssocMap.get_set_ne _ _ h1, AssocMap.get_set_ne _ _ h2, hi]⟩
  exact
    { clock_valid := by rw [hs2_clock]; exact hwf.clock_valid
      root_exists := by
        rcases hwf.root_exists with ⟨mr, ur, gr, esr, ar, mtr, ctr, xar, hr⟩
        exact hDirP_of_old FSState.rootIno (some FSState.rootIno) hsrc_ne_root.symm
          ⟨mr, ur, gr, esr, ar, mtr, ctr, xar, hr⟩
      inodes_wf := by
        intro i n hi
        change n.kindMatchesData ∧ n.timestampsValid ∧ i < s2.nextIno
        rw [hs2_nextIno]
        simp only [s1, FSState.setInode, AssocMap.get_set_cases] at hi
        by_cases h0 : i = srcIno
        · subst h0; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi
          exact ⟨trivial, ⟨hsrcA, hsrcMt, hts⟩, hsi_lt⟩
        · simp only [h0, ↓reduceIte] at hi
          by_cases hsd_dd : srcDir = dstDir
          · subst hsd_dd
            simp only [beq_self_eq_true, ↓reduceIte, AssocMap.get_set_cases] at hi
            split at hi
            · rename_i h1; subst h1; simp only [Option.some.injEq] at hi; subst hi
              exact ⟨trivial, ⟨hsa, hts, hts⟩, hsd_lt⟩
            · exact hwf.inodes_wf i n hi
          · have hbf : (srcDir == dstDir) = false := beq_false_of_ne hsd_dd
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, AssocMap.get_set_cases] at hi
            split at hi
            · rename_i h1; subst h1; simp only [Option.some.injEq] at hi; subst hi
              exact ⟨trivial, ⟨hda, hts, hts⟩, hdd_lt⟩
            · split at hi
              · rename_i h2; subst h2; simp only [Option.some.injEq] at hi; subst hi
                exact ⟨trivial, ⟨hsa, hts, hts⟩, hsd_lt⟩
              · exact hwf.inodes_wf i n hi
      entries_wf := by
        intro d' n c he
        rcases hEntry_cases d' n c he with ⟨_, hn', hc'⟩ | ⟨hold, _⟩
        · rw [hn', hc']; exact ⟨hvalid_dst, hSome srcIno (by simp [hsi])⟩
        · rcases hwf.entries_wf d' n c hold with ⟨hv, hs⟩
          exact ⟨hv, hSome c hs⟩
      dir_single_parent := by
        intro d₁ n₁ d₂ n₂ c h1 h2 ⟨q, hq⟩
        have hq_old : ∃ q0, s.IsDirWithParent c q0 := by
          rcases hDirP_cases c q hq with ⟨hc_eq, _⟩ | ⟨_, hq'⟩
          · rw [hc_eq]; exact ⟨srcP, srcM, srcU, srcG, srcEs, srcA, srcMt, srcCt, srcXa, hsi⟩
          · exact ⟨q, hq'⟩
        rcases hEntry_cases d₁ n₁ c h1 with ⟨hd1, hn1, hc1⟩ | ⟨hold1, hne1⟩
        · rcases hEntry_cases d₂ n₂ c h2 with ⟨hd2, hn2, _⟩ | ⟨hold2, hne2⟩
          · exact ⟨hd1.trans hd2.symm, hn1.trans hn2.symm⟩
          · rw [hc1] at hold2 hq_old
            exact absurd (hwf.dir_single_parent d₂ n₂ srcDir srcName srcIno hold2 hsrc_has hq_old) hne2
        · rcases hEntry_cases d₂ n₂ c h2 with ⟨_, _, hc2⟩ | ⟨hold2, _⟩
          · rw [hc2] at hold1 hq_old
            exact absurd (hwf.dir_single_parent d₁ n₁ srcDir srcName srcIno hold1 hsrc_has hq_old) hne1
          · exact hwf.dir_single_parent d₁ n₁ d₂ n₂ c hold1 hold2 hq_old
      named_dir_parent_agrees := by
        intro d' n c q h1 hq
        rcases hDirP_cases c q hq with ⟨hc_eq, hq_eq⟩ | ⟨hc_ne, hq'⟩
        · rw [hc_eq] at h1; rw [hq_eq]
          rcases hEntry_cases d' n srcIno h1 with ⟨hd', _, _⟩ | ⟨hold1, hne1⟩
          · exact congrArg some hd'.symm
          · exact absurd (hwf.dir_single_parent d' n srcDir srcName srcIno hold1 hsrc_has
              ⟨srcP, srcM, srcU, srcG, srcEs, srcA, srcMt, srcCt, srcXa, hsi⟩) hne1
        · rcases hEntry_cases d' n c h1 with ⟨_, _, hc_eq⟩ | ⟨hold1, _⟩
          · exact absurd hc_eq hc_ne
          · exact hwf.named_dir_parent_agrees d' n c q hold1 hq'
      dir_parent_exists := by
        intro c q hq
        rcases hDirP_cases c (some q) hq with ⟨_, hqd⟩ | ⟨_, hq'⟩
        · simp only [Option.some.injEq] at hqd
          rw [hqd]; exact hSome dstDir (by simp [hdd])
        · exact hSome q (hwf.dir_parent_exists c q hq')
      dir_acyclic := by
        rcases hwf.dir_acyclic with ⟨depth, hdep⟩
        let shift := depth dstDir + 1
        refine ⟨fun i => if isSubtreeOf s srcIno i s.nextIno then depth i + shift else depth i, ?_⟩
        intro c q hne_root hq
        rcases hDirP_cases c (some q) hq with ⟨hc_eq, hqd⟩ | ⟨hc_ne, hq'⟩
        · simp only [Option.some.injEq] at hqd
          rw [hc_eq, hqd]
          simp only [hnot_sub, isSubtreeOf_self_true hwf hsi_lt, Bool.false_eq_true, ↓reduceIte]
          omega
        · have hstep := isSubtreeOf_step_eq hwf hc_ne hne_root hq'
          have hlt := hdep c q hne_root hq'
          dsimp only; rw [hstep]; split <;> omega
      ofds_wf := by
        intro oid ofd h
        change s2.openFiles.get oid = some ofd at h
        change oid < s2.nextOfd ∧ (s2.inodes.get ofd.ino).isSome = true
        rw [hs2_openFiles] at h; rw [hs2_nextOfd]
        rcases hwf.ofds_wf oid ofd h with ⟨hl, hs⟩
        exact ⟨hl, hSome ofd.ino hs⟩
      procs_wf := by
        intro pid proc h
        change s2.procs.get pid = some proc at h
        rw [hs2_procs] at h; rw [hs2_nextFd, hs2_openFiles]
        rcases hwf.procs_wf pid proc h with ⟨⟨q, hq⟩, hfd⟩
        refine ⟨?_, hfd⟩
        by_cases heq : proc.cwd = srcIno
        · exact ⟨some dstDir, srcM, srcU, srcG, srcEs, srcA, srcMt, ts, srcXa,
            by rw [heq]; simp [FSState.setInode]⟩
        · exact ⟨q, hDirP_of_old proc.cwd q heq hq⟩
      locks_wf := by
        intro e he; change e ∈ s2.locks at he; rw [hs2_locks] at he
        exact hSome e.1 (hwf.locks_wf e he)
      locks_consistent := by
        change ∀ l₁ ∈ s2.locks, ∀ l₂ ∈ s2.locks, l₁.1 = l₂.1 → locksConflict l₁.2 l₂.2 = false
        rw [hs2_locks]; exact hwf.locks_consistent }


end BashLean.PosixFS.Proofs
