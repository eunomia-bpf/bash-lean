-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Ops
import BashLean.PosixFS.Proofs.Hoare

/-!
# Lock-Table & Close/Cloexec Invariant Preservation

Split out from `BashLean.PosixFS.Proofs.Invariants` for faster incremental compilation.
-/

namespace BashLean.PosixFS.Proofs

/-! ## Lock-Table Well-Formedness & Consistency Helpers -/

theorem splitLocksOut_mem {locks : List (InodeId × PosixLock)} {ino : InodeId}
    {owner : LockOwner} {range : LockRange} {entry : InodeId × PosixLock}
    (h : entry ∈ splitLocksOut locks ino owner range) :
    (entry.1 = ino ∧ entry.2.owner = owner ∧
      ∃ lk, (ino, lk) ∈ locks ∧ lk.owner = owner ∧
        (∃ r' ∈ lk.range.subtract range, entry.2 = { lk with range := r' })) ∨
    (entry ∈ locks ∧ ¬(entry.1 = ino ∧ entry.2.owner = owner)) := by
  unfold splitLocksOut at h
  simp only [List.mem_flatMap] at h
  rcases h with ⟨⟨i, lk⟩, hmem, hflat⟩
  by_cases hc : (i == ino && lk.owner == owner) = true
  · simp only [hc, ↓reduceIte, List.mem_map] at hflat
    rcases hflat with ⟨r', hr', heq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨hi, ho⟩; subst hi
    left
    have h1 : entry.1 = i := (Prod.mk.inj heq).1.symm
    have h2 : entry.2 = { lk with range := r' } := (Prod.mk.inj heq).2.symm
    exact ⟨h1, by rw [h2]; exact ho, lk, hmem, ho, r', hr', h2⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hflat
    right; subst hflat
    refine ⟨hmem, ?_⟩
    rintro ⟨hi, ho⟩
    exact hc (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hi, ho⟩)

theorem splitLocksOut_locks_wf {s : FSState} (hwf : s.WF)
    (ino : InodeId) (owner : LockOwner) (range : LockRange) :
    ∀ entry ∈ splitLocksOut s.locks ino owner range, (s.inodes.get entry.1).isSome = true := by
  intro entry hmem
  rcases splitLocksOut_mem hmem with ⟨hi, _, lk, hlk, _, _⟩ | ⟨hold, _⟩
  · rw [hi]; exact hwf.locks_wf (ino, lk) hlk
  · exact hwf.locks_wf entry hold

theorem splitLocksOut_consistent {s : FSState} (hwf : s.WF)
    (ino : InodeId) (owner : LockOwner) (range : LockRange) :
    ∀ l₁ ∈ splitLocksOut s.locks ino owner range,
    ∀ l₂ ∈ splitLocksOut s.locks ino owner range,
      l₁.1 = l₂.1 → locksConflict l₁.2 l₂.2 = false := by
  intro l₁ h₁ l₂ h₂ heq
  rcases splitLocksOut_mem h₁ with ⟨hi₁, ho₁, lk₁, hlk₁, ho₁', r₁, hr₁, hl₁⟩ | ⟨h₁old, _⟩
  · rcases splitLocksOut_mem h₂ with ⟨_, ho₂, _, _, _, _, _, _⟩ | ⟨h₂old, _⟩
    · exact locksConflict_same_owner_false l₁.2 l₂.2 (ho₁.trans ho₂.symm)
    · have hci := hwf.locks_consistent (ino, lk₁) hlk₁ l₂ h₂old (hi₁.symm.trans heq)
      by_cases hcf : locksConflict l₁.2 l₂.2 = true
      · rw [hl₁] at hcf
        simp only [locksConflict, Bool.and_eq_true] at hcf
        have hsup := LockRange.subtract_subset_overlaps lk₁.range range r₁ l₂.2.range hr₁ hcf.2
        have hcf' : locksConflict lk₁ l₂.2 = true := by
          simp only [locksConflict, Bool.and_eq_true]; exact ⟨hcf.1, hsup⟩
        rw [hci] at hcf'; cases hcf'
      · cases hb : locksConflict l₁.2 l₂.2 <;> simp_all
  · rcases splitLocksOut_mem h₂ with ⟨hi₂, _, lk₂, hlk₂, _, r₂, hr₂, hl₂⟩ | ⟨h₂old, _⟩
    · have hci := hwf.locks_consistent l₁ h₁old (ino, lk₂) hlk₂ (heq.trans hi₂)
      by_cases hcf : locksConflict l₁.2 l₂.2 = true
      · rw [hl₂] at hcf
        simp only [locksConflict, Bool.and_eq_true] at hcf
        have hsub : r₂.overlaps l₁.2.range = true := by
          rw [LockRange.overlaps_symm]; exact hcf.2
        have hsup := LockRange.subtract_subset_overlaps lk₂.range range r₂ l₁.2.range hr₂ hsub
        rw [LockRange.overlaps_symm] at hsup
        have hcf' : locksConflict l₁.2 lk₂ = true := by
          simp only [locksConflict, Bool.and_eq_true]; exact ⟨hcf.1, hsup⟩
        rw [hci] at hcf'; cases hcf'
      · cases hb : locksConflict l₁.2 l₂.2 <;> simp_all
    · exact hwf.locks_consistent l₁ h₁old l₂ h₂old heq

theorem setLock_wf {s s' : FSState} (hwf : s.WF)
    {ino : InodeId} {ofd : OpenFileDesc} {owner : LockOwner}
    {ltype : LockType} {range : LockRange} {res : PosixResult}
    (hino : (s.inodes.get ino).isSome = true)
    (h : Outcome.ok s' res ∈ evalSetLock s ino ofd owner ltype range) : s'.WF := by
  have addReq : ∀ (lt : LockType),
      (s.locks.any fun (i, lk) => i == ino && locksConflict ⟨lt, range, owner⟩ lk) = false →
      (s.setLocks ((ino, ⟨lt, range, owner⟩) :: splitLocksOut s.locks ino owner range)).WF := by
    intro lt hno
    let req : PosixLock := ⟨lt, range, owner⟩
    have hnone : ∀ x ∈ s.locks, x.1 = ino → locksConflict req x.2 = false := by
      intro x hx hxi
      by_cases hcf : locksConflict req x.2 = true
      · have hany : (s.locks.any fun (i, lk) => i == ino && locksConflict req lk) = true :=
          List.any_eq_true.mpr ⟨x, hx, by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hxi, hcf⟩⟩
        rw [hno] at hany; cases hany
      · cases hb : locksConflict req x.2 <;> simp_all
    refine FSState.setLocks_wf hwf _ ?_ ?_
    · intro entry he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hino
      · exact splitLocksOut_locks_wf hwf ino owner range entry hrest
    · intro l₁ hl₁ l₂ hl₂ heq
      have hkept_no : ∀ x ∈ splitLocksOut s.locks ino owner range,
          x.1 = ino → locksConflict req x.2 = false := by
        intro x hx hxi
        rcases splitLocksOut_mem hx with ⟨_, ho, _⟩ | ⟨hxold, _⟩
        · exact locksConflict_same_owner_false req x.2 ho.symm
        · exact hnone x hxold hxi
      rcases List.mem_cons.mp hl₁ with rfl | hr₁
      · rcases List.mem_cons.mp hl₂ with rfl | hr₂
        · exact locksConflict_same_owner_false req req rfl
        · exact hkept_no l₂ hr₂ heq.symm
      · rcases List.mem_cons.mp hl₂ with rfl | hr₂
        · rw [locksConflict_symm]; exact hkept_no l₁ hr₁ heq
        · exact splitLocksOut_consistent hwf ino owner range l₁ hr₁ l₂ hr₂ heq
  unfold evalSetLock at h
  cases ltype with
  | unlck =>
    simp only [List.mem_singleton, Outcome.ok.injEq] at h
    rcases h with ⟨hs', _⟩; subst hs'
    exact FSState.setLocks_wf hwf _
      (splitLocksOut_locks_wf hwf ino owner range)
      (splitLocksOut_consistent hwf ino owner range)
  | rdlck =>
    dsimp only at h
    by_cases hr : (!ofd.canRead) = true
    · simp [hr] at h
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc : (s.locks.any fun (i, lk) => i == ino && locksConflict ⟨.rdlck, range, owner⟩ lk) = true
      · simp [hc] at h
      · have hno : (s.locks.any fun (i, lk) => i == ino && locksConflict ⟨.rdlck, range, owner⟩ lk) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hno, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
        rcases h with ⟨hs', _⟩; subst hs'; exact addReq .rdlck hno
  | wrlck =>
    dsimp only at h
    by_cases hw : (!ofd.canWrite) = true
    · simp [hw] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc : (s.locks.any fun (i, lk) => i == ino && locksConflict ⟨.wrlck, range, owner⟩ lk) = true
      · simp [hc] at h
      · have hno : (s.locks.any fun (i, lk) => i == ino && locksConflict ⟨.wrlck, range, owner⟩ lk) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hno, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
        rcases h with ⟨hs', _⟩; subst hs'; exact addReq .wrlck hno

theorem filterLocks_wf {s : FSState} (hwf : s.WF) (p : InodeId × PosixLock → Bool) :
    (s.setLocks (s.locks.filter p)).WF :=
  FSState.setLocks_wf hwf _
    (fun e he => hwf.locks_wf e (List.mem_filter.mp he).1)
    (fun l₁ h₁ l₂ h₂ heq =>
      hwf.locks_consistent l₁ (List.mem_filter.mp h₁).1 l₂ (List.mem_filter.mp h₂).1 heq)

theorem closeFdInState_wf {s s' : FSState} (hwf : s.WF) {pid : Pid} {proc : ProcState}
    {fd : Fd} (hproc : s.procs.get pid = some proc)
    (h : closeFdInState s pid proc fd = some s') : s'.WF := by
  unfold closeFdInState at h
  cases hfe : proc.fds.get fd with
  | none => simp [hfe] at h
  | some fe =>
    simp only [hfe, Option.some.injEq] at h
    subst h
    have hwf1 : (s.setProc pid { proc with fds := proc.fds.erase fd }).WF := by
      rcases hwf.procs_wf pid proc hproc with ⟨hcwd, hfds⟩
      refine FSState.setProc_wf hwf pid _ hcwd ?_
      intro f e hge
      by_cases hf : f = fd
      · subst hf; rw [AssocMap.get_erase_eq] at hge; cases hge
      · rw [AssocMap.get_erase_ne _ hf] at hge
        exact hfds f e hge
    have h1 : ∀ e ∈ (match s.openFiles.get fe.ofd with
        | some ofd => releasePidLocks s.locks ofd.ino pid | none => s.locks), e ∈ s.locks := by
      intro e he
      cases ho : s.openFiles.get fe.ofd with
      | none => simp only [ho] at he; exact he
      | some ofd => simp only [ho, releasePidLocks, List.mem_filter] at he; exact he.1
    split
    · -- ofdRefCount == 0: releaseOfdLocks (locks1)
      exact FSState.setLocks_wf hwf1 _
        (fun e he => hwf1.locks_wf e (h1 e (List.mem_filter.mp he).1))
        (fun l₁ h₁' l₂ h₂' heq =>
          hwf1.locks_consistent l₁ (h1 l₁ (List.mem_filter.mp h₁').1)
            l₂ (h1 l₂ (List.mem_filter.mp h₂').1) heq)
    · -- keep OFD locks
      exact FSState.setLocks_wf hwf1 _
        (fun e he => hwf1.locks_wf e (h1 e he))
        (fun l₁ h₁' l₂ h₂' heq =>
          hwf1.locks_consistent l₁ (h1 l₁ h₁') l₂ (h1 l₂ h₂') heq)

theorem closeCloexecFds_wf {s : FSState} (hwf : s.WF) (pid : Pid) :
    (closeCloexecFds s pid).WF := by
  unfold closeCloexecFds
  cases hp : s.procs.get pid with
  | none => exact hwf
  | some proc =>
    have hfold : ∀ (fds : List Fd) (st : FSState), st.WF →
        (fds.foldl (fun a x => match a.procs.get pid with
          | some p => (closeFdInState a pid p x).getD a | none => a) st).WF := by
      intro fds; induction fds with
      | nil => intro st h; exact h
      | cons hd tl ih =>
        intro st h
        simp only [List.foldl_cons]
        cases hsp : st.procs.get pid with
        | none => exact ih st h
        | some p =>
          cases hc : closeFdInState st pid p hd with
          | none =>
            simpa [hsp, hc] using ih st h
          | some st' =>
            simpa [hsp, hc] using ih st' (closeFdInState_wf h hsp hc)
    exact hfold _ s hwf


end BashLean.PosixFS.Proofs
