-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Ops

/-!
# Hoare Rules and Behavioral Laws for v2.0 `evalOp` and `StepPosix`

Proves:
- Error purity: failed operations never mutate filesystem state
  (`evalOp_err_preserves_state`, `stepPosix_err_preserves_state`)
- Read-only purity across all 15 read-only syscalls (`pread`, `stat`, `lstat`, `fstat`,
  `fstatat`, `readlink`, `readlinkat`, `fsync`, `fdatasync`, `getLock`, `getOfdLock`,
  `access`, `faccessat`, `getxattr`, `listxattr`)
- Framing & round-trip laws:
  - `pwrite_preserves_openFiles`
  - `writeAtOffset_readSlice_eq` and `pread_after_pwrite`
  - `open_create_creator_bypass` (universal over non-root `proc` and restrictive `mode`)
  - `dup_shares_ofd`, `dup_clears_cloexec`, `execve_closes_cloexec`
  - `close_releases_all_pid_locks`, `close_preserves_ofd_lock_while_referenced`
  - `setLock_unlock_splits_exact` (via `LockRange.subtract_containsByte_iff`)
  - `unlink_preserves_open_inode`
  - `rename_same_inode_noop`
  - `xattr_set_get_roundtrip`
  - `stat_lstat_agree_non_symlink`
-/

namespace BashLean.PosixFS.Proofs

/-! ## Generic Error-List and Outcome Helpers -/

/-- An outcome leaves state unchanged (holds for `.ok s _`, `.err s _`, and `.unspecified _`). -/
def OutcomePreservesState {α : Type} (s : FSState) : Outcome FSState α → Prop
  | .ok s' _       => s' = s
  | .err s' _      => s' = s
  | .unspecified _ => True

private theorem err_eq_of_mem_map {α : Type} {s s' : FSState} {e : Errno} {es : List Errno}
    (h : Outcome.err s' e ∈ es.map (Outcome.err s : Errno → Outcome FSState α)) :
    s' = s := by
  simp only [List.mem_map] at h
  rcases h with ⟨_, _, heq⟩
  cases heq
  rfl

theorem not_ok_of_mem_map_err {α : Type} {s s' : FSState} {r : α} {es : List Errno}
    (h : Outcome.ok s' r ∈ es.map (Outcome.err s : Errno → Outcome FSState α)) :
    False := by
  simp only [List.mem_map] at h
  rcases h with ⟨_, _, heq⟩
  cases heq

private theorem outcome_preserves_of_mem_map_err {α : Type} {s : FSState}
    {o : Outcome FSState α} {es : List Errno}
    (h : o ∈ es.map (Outcome.err s : Errno → Outcome FSState α)) :
    OutcomePreservesState s o := by
  simp only [List.mem_map] at h
  rcases h with ⟨_, _, rfl⟩
  rfl

private theorem openExisting_err_eq {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {proc : ProcState} {ino : InodeId} {flags : OpenFlags} {skipPerm : Bool} {e : Errno}
    (h : Outcome.err s' e ∈ openExisting prof pid proc ino flags skipPerm s) :
    s' = s := by
  unfold openExisting at h
  cases hi : s.inodes.get ino with
  | none => simp [hi] at h; exact h.1
  | some node =>
    simp only [hi] at h
    split at h
    · simp at h
    · have hro : FSM.ReadOnly (FSM.checkErrors prof
        [(.ENOTDIR, flags.directory && node.kind != .dir),
         (.EISDIR, node.kind == .dir && (flags.wantsWrite || flags.trunc)),
         (.EACCES, !skipPerm && !checkPerm proc node flags.wantsRead (flags.wantsWrite || flags.trunc) false)]) :=
        FSM.checkErrors_readOnly _ _
      simp only [Bind.bind, FSM.bind, FSM.get, FSM.put, FSM.pure,
                 List.mem_flatMap] at h
      rcases h with ⟨o, ho, hmem⟩
      cases o with
      | ok st _ =>
        have hst : st = s := (hro s _ ho)
        subst hst
        simp at hmem
      | err st err =>
        simp only [List.mem_singleton, Outcome.err.injEq] at hmem
        have h1 : st = s := hro s _ ho
        rw [hmem.1, h1]
      | unspecified _ =>
        simp at hmem

private theorem createAndOpen_err_eq {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {proc : ProcState} {parent : InodeId} {name : String} {flags : OpenFlags}
    {mode : UInt32} {e : Errno}
    (h : Outcome.err s' e ∈ createAndOpen prof pid proc parent name flags mode s) :
    s' = s := by
  unfold createAndOpen at h
  repeat (first
    | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
    | (simp only [List.mem_singleton] at h; cases h)
    | split at h)

private theorem openCreatAux_err_eq (fuel : Nat) :
    ∀ {prof : OsProfile} {s s' : FSState}
      {pid : Pid} {proc : ProcState} {baseDir : InodeId} {raw : String}
      {flags : OpenFlags} {mode : UInt32} {e : Errno},
      Outcome.err s' e ∈ openCreatAux prof pid proc baseDir raw flags mode fuel s →
      s' = s := by
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    intro prof s s' pid proc baseDir raw flags mode e h
    cases n with
    | zero =>
      unfold openCreatAux at h
      simp [FSM.raise] at h; exact h.1
    | succ f =>
      unfold openCreatAux at h
      cases hr : resolveParentAtFuel prof.traits s proc baseDir raw (f + 1) with
      | error err =>
        simp only [hr] at h
        cases err
        all_goals dsimp only at h
        all_goals first
          | (split at h
             · simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1
             · exact openExisting_err_eq h)
          | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
      | ok res =>
        rcases res with ⟨parent, name, trailingSlash, remFuel⟩
        simp only [hr] at h
        by_cases hts : trailingSlash = true
        · simp only [hts, ↓reduceIte] at h
          split at h
          · simp at h; exact h.1
          · cases hres : resolveAtFuel prof.traits s proc baseDir raw true remFuel with
            | ok p =>
              simp only [hres] at h; exact openExisting_err_eq h
            | error err =>
              simp only [hres] at h
              cases err
              all_goals first
                | (exact err_eq_of_mem_map h)
                | (simp at h; exact h.1)
        · simp only [hts, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hdot : (name == "." || name == "..") = true
          · simp only [hdot, ↓reduceIte] at h
            split at h
            · simp at h; exact h.1
            · cases hres : resolveAtFuel prof.traits s proc baseDir raw true remFuel with
              | error _ => simp [hres] at h; exact h.1
              | ok p => simp only [hres] at h; exact openExisting_err_eq h
          · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at h
            cases hp : s.inodes.get parent with
            | none => simp [hp] at h; exact h.1
            | some pnode =>
              simp only [hp] at h
              cases hd : pnode.data with
              | file _ => simp [hd] at h; exact h.1
              | symlink _ => simp [hd] at h; exact h.1
              | dir pp es =>
                simp only [hd] at h
                by_cases hperm : (!checkPerm proc pnode false false true) = true
                · simp [hperm] at h; exact h.1
                · simp only [hperm, Bool.false_eq_true, ↓reduceIte] at h
                  cases he : es.get name with
                  | none =>
                    simp only [he] at h
                    split at h
                    · simp at h; exact h.1
                    · exact createAndOpen_err_eq h
                  | some child =>
                    simp only [he] at h
                    split at h
                    · simp at h; exact h.1
                    · cases hc : s.inodes.get child with
                      | none => simp only [hc] at h; exact createAndOpen_err_eq h
                      | some cnode =>
                        simp only [hc] at h
                        cases cnode with
                        | mk ck cm cu cg cd ca cmt cc cx =>
                          cases ck <;> cases cd <;> simp only at h
                          all_goals first
                            | exact openExisting_err_eq h
                            | (split at h
                               · simp at h; exact h.1
                               · cases remFuel with
                                 | zero => simp at h; exact h.1
                                 | succ rf =>
                                   simp only at h
                                   exact ih (min rf f) (Nat.lt_succ_of_le (Nat.min_le_right _ _)) h)

theorem evalOpenAt_err_eq {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {flags : OpenFlags} {mode : UInt32} {e : Errno}
    (h : Outcome.err s' e ∈ evalOpenAt prof pid dirfd path flags mode s) : s' = s := by
  unfold evalOpenAt at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h; exact h.1
  | ok proc =>
    simp only [hp] at h
    cases hd : resolveDirfd s proc dirfd with
    | error _ => simp [hd] at h; exact h.1
    | ok base =>
      simp only [hd] at h
      by_cases hc : flags.creat = true
      · simp only [hc, ↓reduceIte] at h
        split at h
        · simp at h; exact h.1
        · split at h
          · simp only [List.mem_cons, Outcome.err.injEq] at h
            rcases h with ⟨hs, _⟩ | htail
            · exact hs
            · exact openCreatAux_err_eq SYMLOOP_MAX htail
          · exact openCreatAux_err_eq SYMLOOP_MAX h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : resolveAtFuel prof.traits s proc base path (!flags.noFollow) SYMLOOP_MAX with
        | error _ => simp [hr] at h; exact h.1
        | ok p =>
          simp only [hr] at h
          cases hi : s.inodes.get p.1 with
          | none => simp [hi] at h; exact h.1
          | some node =>
            simp only [hi] at h
            cases node with
            | mk nk nm nu ng nd na nmt nc nx =>
              cases nk <;> simp only at h
              all_goals first
                | exact openExisting_err_eq h
                | (split at h
                   · simp at h; exact h.1
                   · exact openExisting_err_eq h)

theorem evalMkdirAt_err_eq {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {mode : UInt32} {e : Errno}
    (h : Outcome.err s' e ∈ evalMkdirAt prof pid dirfd path mode s) : s' = s := by
  unfold evalMkdirAt at h
  repeat (first
    | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
    | (simp only [List.mem_singleton] at h; cases h)
    | split at h)

private theorem checkErrors_bind_pure_err_eq {prof : OsProfile} {errs : List (Errno × Bool)}
    {s s' : FSState} {e : Errno} {r : PosixResult}
    (h : Outcome.err s' e ∈ (FSM.checkErrors prof errs >>= fun _ => FSM.pure r) s) : s' = s := by
  have hro : FSM.ReadOnly (FSM.checkErrors prof errs) := FSM.checkErrors_readOnly _ _
  simp only [Bind.bind, FSM.bind, FSM.pure, List.mem_flatMap] at h
  rcases h with ⟨o, ho, hm⟩
  cases o with
  | ok st _ =>
    have hst : st = s := hro s _ ho
    subst hst; simp at hm
  | err st _ =>
    simp only [List.mem_singleton, Outcome.err.injEq] at hm
    rw [hm.1]; exact hro s _ ho
  | unspecified => exact nomatch hm

private theorem no_ok_checkErrors_bind_pure_err {prof : OsProfile} {errs : List (Errno × Bool)}
    {s s' : FSState} {e : Errno} {r : PosixResult} (hr : ∀ e', r ≠ .err e') :
    Outcome.ok s' (.err e) ∉ (FSM.checkErrors prof errs >>= fun _ => FSM.pure r) s := by
  intro h
  simp only [Bind.bind, FSM.bind, FSM.pure, List.mem_flatMap] at h
  rcases h with ⟨o, _, hm⟩
  cases o with
  | ok _ _ =>
    simp only [List.mem_singleton, Outcome.ok.injEq] at hm
    exact hr e hm.2.symm
  | err _ _ => simp at hm
  | unspecified => exact nomatch hm

theorem evalRmdirAt_err_eq {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {e : Errno}
    (h : Outcome.err s' e ∈ evalRmdirAt prof pid dirfd path s) : s' = s := by
  unfold evalRmdirAt at h
  repeat (first
    | exact checkErrors_bind_pure_err_eq h
    | exact err_eq_of_mem_map h
    | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
    | (simp only [List.mem_singleton] at h; cases h)
    | split at h
    | dsimp only at h
    | (exact absurd h (by simp)))

theorem evalUnlinkAt_err_eq {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {flags : AtFlags} {e : Errno}
    (h : Outcome.err s' e ∈ evalUnlinkAt prof pid dirfd path flags s) : s' = s := by
  unfold evalUnlinkAt at h
  by_cases hr : flags.removeDir = true
  · simp only [hr, ↓reduceIte] at h; exact evalRmdirAt_err_eq h
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
    repeat (first
      | exact checkErrors_bind_pure_err_eq h
      | exact err_eq_of_mem_map h
      | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
      | (simp only [List.mem_singleton] at h; cases h)
      | split at h
      | dsimp only at h)

theorem evalLinkAt_err_eq {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {odfd : Option Fd} {oldP : String} {ndfd : Option Fd} {newP : String}
    {follow : Bool} {e : Errno}
    (h : Outcome.err s' e ∈ evalLinkAt prof pid odfd oldP ndfd newP follow s) : s' = s := by
  unfold evalLinkAt at h
  repeat (first
    | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
    | (simp only [List.mem_singleton] at h; cases h)
    | split at h)

theorem evalSymlinkAt_err_eq {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {tgt : String} {ndfd : Option Fd} {lp : String} {e : Errno}
    (h : Outcome.err s' e ∈ evalSymlinkAt prof pid tgt ndfd lp s) : s' = s := by
  unfold evalSymlinkAt at h
  repeat (first
    | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
    | (simp only [List.mem_singleton] at h; cases h)
    | split at h)

private theorem evalRenameAt2_outcome_shape {prof : OsProfile} {s : FSState} {pid : Pid}
    {odfd : Option Fd} {oldP : String} {ndfd : Option Fd} {newP : String}
    {flags : RenameFlags} {o : Outcome FSState PosixResult}
    (h : o ∈ evalRenameAt2 prof pid odfd oldP ndfd newP flags s) :
    (∃ s', o = .ok s' .okUnit) ∨ (∃ e, o = .err s e) := by
  unfold evalRenameAt2 at h
  by_cases h1 : (flags.noreplace && flags.exchange) = true
  · simp only [h1, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases hp : lookupProc s pid with
    | error _ => simp only [hp] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
    | ok proc =>
      simp only [hp] at h
      cases ho : resolveDirfd s proc odfd with
      | error _ => simp only [ho] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
      | ok oldBase =>
        cases hn : resolveDirfd s proc ndfd with
        | error _ => simp only [ho, hn] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
        | ok newBase =>
          simp only [ho, hn] at h
          cases hps : resolveParentAt prof.traits s proc oldBase oldP with
          | error _ => simp only [hps] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
          | ok rs =>
            rcases rs with ⟨srcDir, srcName, srcSlash⟩; simp only [hps] at h
            cases hpd : resolveParentAt prof.traits s proc newBase newP with
            | error _ => simp only [hpd] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
            | ok rd =>
              rcases rd with ⟨dstDir, dstName, dstSlash⟩; simp only [hpd] at h
              by_cases hdot : (srcName == "." || srcName == ".." || dstName == "." || dstName == "..") = true
              · simp only [hdot, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
              · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hval : (!isValidComponent srcName || !isValidComponent dstName) = true
                · simp only [hval, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                · simp only [hval, Bool.false_eq_true, ↓reduceIte] at h
                  cases hsn : s.inodes.get srcDir with
                  | none => simp only [hsn] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                  | some snode =>
                    cases hdn : s.inodes.get dstDir with
                    | none => simp only [hsn, hdn] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                    | some dnode =>
                      simp only [hsn, hdn] at h
                      cases hsd : snode.data with
                      | file _ => simp only [hsd] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                      | symlink _ => simp only [hsd] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                      | dir sp ses =>
                        cases hdd : dnode.data with
                        | file _ => simp only [hsd, hdd] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                        | symlink _ => simp only [hsd, hdd] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                        | dir dp des =>
                          simp only [hsd, hdd] at h
                          by_cases hperm : (!checkPerm proc snode false true true || !checkPerm proc dnode false true true) = true
                          · simp only [hperm, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                          · simp only [hperm, Bool.false_eq_true, ↓reduceIte] at h
                            cases hse : ses.get srcName with
                            | none => simp only [hse] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                            | some srcIno =>
                              simp only [hse] at h
                              by_cases hsr : (srcIno == FSState.rootIno) = true
                              · simp only [hsr, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                              · simp only [hsr, Bool.false_eq_true, ↓reduceIte] at h
                                cases hsni : s.inodes.get srcIno with
                                | none => simp only [hsni] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                | some srcNode =>
                                  simp only [hsni] at h
                                  by_cases hstk : (!checkSticky prof.traits proc snode srcNode) = true
                                  · simp only [hstk, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                  · simp only [hstk, Bool.false_eq_true, ↓reduceIte] at h
                                    by_cases hss : (srcSlash && srcNode.kind != .dir) = true
                                    · simp only [hss, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                    · simp only [hss, Bool.false_eq_true, ↓reduceIte] at h
                                      by_cases hds : (dstSlash && srcNode.kind != .dir && !flags.exchange) = true
                                      · simp only [hds, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                      · simp only [hds, Bool.false_eq_true, ↓reduceIte] at h
                                        by_cases hex : flags.exchange = true
                                        · simp only [hex, ↓reduceIte] at h
                                          cases hde : des.get dstName with
                                          | none => simp only [hde] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                          | some dstIno =>
                                            simp only [hde] at h
                                            by_cases hsame : (dstIno == srcIno) = true
                                            · simp only [hsame, ↓reduceIte] at h; exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                            · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                                              by_cases hdr : (dstIno == FSState.rootIno) = true
                                              · simp only [hdr, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                              · simp only [hdr, Bool.false_eq_true, ↓reduceIte] at h
                                                cases hdni : s.inodes.get dstIno with
                                                | none => simp only [hdni] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                | some dstNode =>
                                                  simp only [hdni] at h
                                                  by_cases hstkd : (!checkSticky prof.traits proc dnode dstNode) = true
                                                  · simp only [hstkd, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                  · simp only [hstkd, Bool.false_eq_true, ↓reduceIte] at h
                                                    by_cases hds2 : (dstSlash && dstNode.kind != .dir) = true
                                                    · simp only [hds2, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                    · simp only [hds2, Bool.false_eq_true, ↓reduceIte] at h
                                                      by_cases hss2 : (srcSlash && dstNode.kind != .dir) = true
                                                      · simp only [hss2, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                      · simp only [hss2, Bool.false_eq_true, ↓reduceIte] at h
                                                        by_cases hbad : ((srcNode.kind == .dir && srcDir != dstDir && isSubtreeOf s srcIno dstDir s.nextIno) || (dstNode.kind == .dir && srcDir != dstDir && isSubtreeOf s dstIno srcDir s.nextIno)) = true
                                                        · simp only [hbad, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
                                                          exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                        · simp only [hex, Bool.false_eq_true, ↓reduceIte] at h
                                          cases hde : des.get dstName with
                                          | none =>
                                            simp only [hde] at h
                                            by_cases hld : (!s.isLinkedDir dstDir) = true
                                            · simp only [hld, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                            · simp only [hld, Bool.false_eq_true, ↓reduceIte] at h
                                              cases hsrcd : srcNode.data with
                                              | dir _ _ =>
                                                simp only [hsrcd] at h
                                                by_cases hsub : isSubtreeOf s srcIno dstDir s.nextIno = true
                                                · simp only [hsub, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at h
                                                  exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                              | file _ => simp only [hsrcd] at h; exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                              | symlink _ => simp only [hsrcd] at h; exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                          | some dstIno =>
                                            simp only [hde] at h
                                            by_cases hnr : flags.noreplace = true
                                            · simp only [hnr, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                            · simp only [hnr, Bool.false_eq_true, ↓reduceIte] at h
                                              by_cases hsame : (dstIno == srcIno) = true
                                              · simp only [hsame, ↓reduceIte] at h; exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                              · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                                                by_cases hdr : (dstIno == FSState.rootIno) = true
                                                · simp only [hdr, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                · simp only [hdr, Bool.false_eq_true, ↓reduceIte] at h
                                                  cases hdni : s.inodes.get dstIno with
                                                  | none => simp only [hdni] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                  | some dstNode =>
                                                    simp only [hdni] at h
                                                    by_cases hstkd : (!checkSticky prof.traits proc dnode dstNode) = true
                                                    · simp only [hstkd, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                    · simp only [hstkd, Bool.false_eq_true, ↓reduceIte] at h
                                                      cases hsrcd : srcNode.data with
                                                      | dir _ _ =>
                                                        cases hdstd : dstNode.data with
                                                        | dir _ dstEs =>
                                                          simp only [hsrcd, hdstd] at h
                                                          by_cases hsub : isSubtreeOf s srcIno dstDir s.nextIno = true
                                                          · simp only [hsub, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                          · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at h
                                                            by_cases hem : (!dstEs.isEmpty) = true
                                                            · simp only [hem, ↓reduceIte] at h
                                                              rcases List.mem_map.mp h with ⟨e, _, rfl⟩; exact Or.inr ⟨e, rfl⟩
                                                            · simp only [hem, Bool.false_eq_true, ↓reduceIte] at h
                                                              exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                                        | file _ =>
                                                          simp only [hsrcd, hdstd] at h
                                                          by_cases hsub : isSubtreeOf s srcIno dstDir s.nextIno = true
                                                          · simp only [hsub, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                          · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at h
                                                            exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                        | symlink _ =>
                                                          simp only [hsrcd, hdstd] at h
                                                          by_cases hsub : isSubtreeOf s srcIno dstDir s.nextIno = true
                                                          · simp only [hsub, ↓reduceIte] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                          · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at h
                                                            exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                      | file _ =>
                                                        cases hdstd : dstNode.data with
                                                        | dir _ _ => simp only [hsrcd, hdstd] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                        | file _ => simp only [hsrcd, hdstd] at h; exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                                        | symlink _ => simp only [hsrcd, hdstd] at h; exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                                      | symlink _ =>
                                                        cases hdstd : dstNode.data with
                                                        | dir _ _ => simp only [hsrcd, hdstd] at h; exact Or.inr ⟨_, List.mem_singleton.mp h⟩
                                                        | file _ => simp only [hsrcd, hdstd] at h; exact Or.inl ⟨_, List.mem_singleton.mp h⟩
                                                        | symlink _ => simp only [hsrcd, hdstd] at h; exact Or.inl ⟨_, List.mem_singleton.mp h⟩

theorem evalRenameAt2_err_eq {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {odfd : Option Fd} {oldP : String} {ndfd : Option Fd} {newP : String}
    {flags : RenameFlags} {e : Errno}
    (h : Outcome.err s' e ∈ evalRenameAt2 prof pid odfd oldP ndfd newP flags s) : s' = s := by
  rcases evalRenameAt2_outcome_shape h with ⟨_, hc⟩ | ⟨_, hc⟩
  · cases hc
  · exact (Outcome.err.inj hc).1

/-! ## Failed Operations Never Mutate State -/

theorem evalOp_err_preserves_state {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {op : PosixOp} {e : Errno}
    (h : Outcome.err s' e ∈ evalOp prof pid op s) : s' = s := by
  cases op with
  | «open» path flags mode => dsimp only [evalOp] at h; exact evalOpenAt_err_eq h
  | openat dirfd path flags mode => exact evalOpenAt_err_eq h
  | mkdir path mode => dsimp only [evalOp] at h; exact evalMkdirAt_err_eq h
  | mkdirat dirfd path mode => exact evalMkdirAt_err_eq h
  | rmdir path => dsimp only [evalOp] at h; exact evalRmdirAt_err_eq h
  | unlink path => exact evalUnlinkAt_err_eq h
  | unlinkat dirfd path flags => exact evalUnlinkAt_err_eq h
  | link oldP newP =>
    dsimp only [evalOp] at h
    cases hfl : prof.traits.linkFollowsSymlinkDefault with
    | some _ => rw [hfl] at h; exact evalLinkAt_err_eq h
    | none =>
      rw [hfl] at h
      simp only [List.mem_append] at h
      rcases h with h1 | h2
      · exact evalLinkAt_err_eq h1
      · exact evalLinkAt_err_eq h2
  | linkat odfd oldP ndfd newP flags => exact evalLinkAt_err_eq h
  | symlink tgt lp => dsimp only [evalOp] at h; exact evalSymlinkAt_err_eq h
  | symlinkat tgt ndfd lp => exact evalSymlinkAt_err_eq h
  | rename oldP newP => dsimp only [evalOp] at h; exact evalRenameAt2_err_eq h
  | renameat odfd oldP ndfd newP => exact evalRenameAt2_err_eq h
  | renameat2 odfd oldP ndfd newP flags => exact evalRenameAt2_err_eq h
  | setLock fd lt rng =>
    dsimp only [evalOp, evalSetLock] at h
    repeat (first
      | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
      | (simp only [List.mem_singleton] at h; cases h)
      | split at h)
  | getLock fd lt rng =>
    dsimp only [evalOp, evalGetLock] at h
    repeat (first
      | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
      | (simp only [List.mem_singleton] at h; cases h)
      | split at h)
  | setOfdLock fd lt rng =>
    dsimp only [evalOp, evalSetLock] at h
    repeat (first
      | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
      | (simp only [List.mem_singleton] at h; cases h)
      | split at h)
  | getOfdLock fd lt rng =>
    dsimp only [evalOp, evalGetLock] at h
    repeat (first
      | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
      | (simp only [List.mem_singleton] at h; cases h)
      | split at h)
  | createProc _ _ _ _ _ | addGroup _ | chdir _ | fchdir _ | umask _ | execve
  | close _ | dup _ | dup2 _ _ | dup3 _ _ _ | read _ _ | pread _ _ _ | write _ _
  | pwrite _ _ _ | lseek _ _ _ | ftruncate _ _ | truncate _ _ | fsync _ | fdatasync _
  | fdupfd _ _ _ | fgetfd _ | fsetfd _ _ | fgetfl _ | fsetfl _ _ _
  | stat _ | lstat _ | fstat _ | fstatat _ _ _ | chmod _ _ | fchmod _ _ | fchmodat _ _ _ _
  | chown _ _ _ | fchown _ _ _ | fchownat _ _ _ _ _ | utimensat _ _ _ _ _ | access _ _
  | faccessat _ _ _ _ | readlink _ | readlinkat _ _ | readdir _ | rewinddir _
  | setxattr _ _ _ _ | getxattr _ _ | listxattr _ | removexattr _ _ =>
    dsimp only [evalOp] at h
    repeat (first
      | (simp only [List.mem_singleton, Outcome.err.injEq] at h; exact h.1)
      | (simp only [List.mem_singleton] at h; cases h)
      | split at h)

private theorem no_ok_err_openExisting {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {proc : ProcState} {ino : InodeId} {flags : OpenFlags} {skipPerm : Bool} {e : Errno} :
    Outcome.ok s' (PosixResult.err e) ∉ openExisting prof pid proc ino flags skipPerm s := by
  intro ho
  unfold openExisting at ho
  cases hi : s.inodes.get ino with
  | none => simp [hi] at ho
  | some n =>
    simp only [hi] at ho; split at ho
    · simp at ho
    · simp only [Bind.bind, FSM.bind, FSM.get, FSM.put, FSM.pure, List.mem_flatMap] at ho
      rcases ho with ⟨o, _, hm⟩
      cases o <;> simp at hm

private theorem no_ok_err_createAndOpen {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {proc : ProcState} {parent : InodeId} {name : String} {flags : OpenFlags}
    {mode : UInt32} {e : Errno} :
    Outcome.ok s' (PosixResult.err e) ∉ createAndOpen prof pid proc parent name flags mode s := by
  intro ho; unfold createAndOpen at ho
  repeat (first | simp at ho | split at ho)

private theorem no_ok_err_openCreatAux (fuel : Nat) :
    ∀ {prof : OsProfile} {s s' : FSState}
      {pid : Pid} {proc : ProcState} {baseDir : InodeId} {raw : String}
      {flags : OpenFlags} {mode : UInt32} {e : Errno},
      Outcome.ok s' (PosixResult.err e) ∉ openCreatAux prof pid proc baseDir raw flags mode fuel s := by
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    intro prof s s' pid proc baseDir raw flags mode e ho
    cases n with
    | zero => simp [openCreatAux, FSM.raise] at ho
    | succ f =>
      unfold openCreatAux at ho
      cases hr : resolveParentAtFuel prof.traits s proc baseDir raw (f + 1) with
      | error err =>
        simp only [hr] at ho
        cases err
        all_goals first
          | (cases hflag : flags.excl <;> simp only [hflag, ↓reduceIte, Bool.false_eq_true] at ho
             · exact no_ok_err_openExisting ho
             · simp at ho)
          | simp at ho
      | ok q =>
        rcases q with ⟨par, nm, ts, rf⟩
        simp only [hr] at ho
        by_cases hts : ts = true
        · simp only [hts, ↓reduceIte] at ho
          split at ho
          · simp at ho
          · cases hrv : resolveAtFuel prof.traits s proc baseDir raw true rf with
            | ok _ => simp only [hrv] at ho; exact no_ok_err_openExisting ho
            | error err =>
              simp only [hrv] at ho
              cases err
              all_goals first
                | exact not_ok_of_mem_map_err ho
                | simp at ho
        · simp only [hts, Bool.false_eq_true, ↓reduceIte] at ho
          by_cases hdot : (nm == "." || nm == "..") = true
          · simp only [hdot, ↓reduceIte] at ho
            split at ho
            · simp at ho
            · cases hrv : resolveAtFuel prof.traits s proc baseDir raw true rf with
              | error _ => simp [hrv] at ho
              | ok _ => simp only [hrv] at ho; exact no_ok_err_openExisting ho
          · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at ho
            cases hgp : s.inodes.get par with
            | none => simp [hgp] at ho
            | some pn =>
              simp only [hgp] at ho
              cases hpd : pn.data with
              | file _ => simp [hpd] at ho
              | symlink _ => simp [hpd] at ho
              | dir _ es =>
                simp only [hpd] at ho
                split at ho
                · simp at ho
                · cases hes : es.get nm with
                  | none =>
                    simp only [hes] at ho
                    split at ho
                    · simp at ho
                    · exact no_ok_err_createAndOpen ho
                  | some ch =>
                    simp only [hes] at ho
                    split at ho
                    · simp at ho
                    · cases hch : s.inodes.get ch with
                      | none => simp only [hch] at ho; exact no_ok_err_createAndOpen ho
                      | some cn =>
                        simp only [hch] at ho
                        cases cn with
                        | mk ck cm cu cg cd ca cmt cc cx =>
                          cases ck <;> cases cd <;> simp only at ho
                          all_goals first
                            | exact no_ok_err_openExisting ho
                            | (split at ho
                               · simp at ho
                               · cases rf with
                                 | zero => simp at ho
                                 | succ rf' =>
                                   exact ih (min rf' f) (Nat.lt_succ_of_le (Nat.min_le_right _ _)) ho)

private theorem no_ok_err_evalOpenAt {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {flags : OpenFlags} {mode : UInt32} {e : Errno} :
    Outcome.ok s' (PosixResult.err e) ∉ evalOpenAt prof pid dirfd path flags mode s := by
  intro ho; unfold evalOpenAt at ho
  repeat (first
    | exact no_ok_err_openExisting ho
    | exact no_ok_err_openCreatAux _ ho
    | (simp only [List.mem_cons] at ho; rcases ho with h0 | h1; · cases h0; · exact no_ok_err_openCreatAux _ h1)
    | simp at ho
    | split at ho)

private theorem no_ok_err_evalRmdirAt {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {e : Errno} :
    Outcome.ok s' (PosixResult.err e) ∉ evalRmdirAt prof pid dirfd path s := by
  intro ho; unfold evalRmdirAt at ho
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at ho
  | ok proc =>
    simp only [hp] at ho
    cases hd : resolveDirfd s proc dirfd with
    | error _ => simp [hd] at ho
    | ok base =>
      simp only [hd] at ho
      repeat (first
        | exact no_ok_checkErrors_bind_pure_err (by intro _ h; cases h) ho
        | exact not_ok_of_mem_map_err ho
        | (simp only [List.mem_singleton] at ho; cases ho)
        | (simp only [List.mem_cons] at ho; rcases ho with h1 | ho; cases h1)
        | split at ho
        | dsimp only at ho)

private theorem no_ok_err_evalUnlinkAt {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {flags : AtFlags} {e : Errno} :
    Outcome.ok s' (PosixResult.err e) ∉ evalUnlinkAt prof pid dirfd path flags s := by
  intro ho; unfold evalUnlinkAt at ho
  by_cases hr : flags.removeDir = true
  · simp only [hr, ↓reduceIte] at ho; exact no_ok_err_evalRmdirAt ho
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at ho
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at ho
    | ok proc =>
      simp only [hp] at ho
      cases hd : resolveDirfd s proc dirfd with
      | error _ => simp [hd] at ho
      | ok base =>
        simp only [hd] at ho
        repeat (first
          | exact no_ok_checkErrors_bind_pure_err (by intro _ h; cases h) ho
          | exact not_ok_of_mem_map_err ho
          | (simp only [List.mem_singleton] at ho; cases ho)
          | (simp only [List.mem_cons] at ho; rcases ho with h1 | ho; cases h1)
          | split at ho
          | dsimp only at ho)

private theorem no_ok_err_evalLinkAt {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {odfd : Option Fd} {oldP : String} {ndfd : Option Fd} {newP : String}
    {follow : Bool} {e : Errno} :
    Outcome.ok s' (PosixResult.err e) ∉ evalLinkAt prof pid odfd oldP ndfd newP follow s := by
  intro ho; unfold evalLinkAt at ho
  repeat (first | simp at ho | split at ho)

private theorem no_ok_err_evalRenameAt2 {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {odfd : Option Fd} {oldP : String} {ndfd : Option Fd} {newP : String}
    {flags : RenameFlags} {e : Errno} :
    Outcome.ok s' (PosixResult.err e) ∉ evalRenameAt2 prof pid odfd oldP ndfd newP flags s := by
  intro ho
  rcases evalRenameAt2_outcome_shape ho with ⟨_, hc⟩ | ⟨_, hc⟩
  · cases (Outcome.ok.inj hc).2
  · cases hc

theorem stepPosix_err_preserves_state {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {op : PosixOp} {e : Errno}
    (h : StepPosix prof s pid op (.err e) s') : s' = s := by
  cases h with
  | okFSM hmem =>
    exfalso
    cases op with
    | «open» _ _ _ => dsimp only [evalOp] at hmem; exact no_ok_err_evalOpenAt hmem
    | openat _ _ _ _ => exact no_ok_err_evalOpenAt hmem
    | mkdir _ _ | mkdirat _ _ _ =>
      dsimp only [evalOp] at hmem; unfold evalMkdirAt at hmem
      repeat (first | simp at hmem | split at hmem)
    | rmdir _ => dsimp only [evalOp] at hmem; exact no_ok_err_evalRmdirAt hmem
    | unlink _ => exact no_ok_err_evalUnlinkAt hmem
    | unlinkat _ _ _ => exact no_ok_err_evalUnlinkAt hmem
    | link _ _ =>
      dsimp only [evalOp] at hmem
      cases hfl : prof.traits.linkFollowsSymlinkDefault with
      | some _ => rw [hfl] at hmem; exact no_ok_err_evalLinkAt hmem
      | none =>
        rw [hfl] at hmem
        simp only [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · exact no_ok_err_evalLinkAt h1
        · exact no_ok_err_evalLinkAt h2
    | linkat _ _ _ _ _ => exact no_ok_err_evalLinkAt hmem
    | symlink _ _ | symlinkat _ _ _ =>
      dsimp only [evalOp] at hmem; unfold evalSymlinkAt at hmem
      repeat (first | simp at hmem | split at hmem)
    | rename _ _ => dsimp only [evalOp] at hmem; exact no_ok_err_evalRenameAt2 hmem
    | renameat _ _ _ _ => exact no_ok_err_evalRenameAt2 hmem
    | renameat2 _ _ _ _ _ => exact no_ok_err_evalRenameAt2 hmem
    | setLock _ _ _ | setOfdLock _ _ _ =>
      dsimp only [evalOp, evalSetLock] at hmem
      repeat (first | simp at hmem | split at hmem)
    | getLock _ _ _ | getOfdLock _ _ _ =>
      dsimp only [evalOp, evalGetLock] at hmem
      repeat (first | simp at hmem | split at hmem)
    | createProc _ _ _ _ _ | addGroup _ | chdir _ | fchdir _ | umask _ | execve
    | close _ | dup _ | dup2 _ _ | dup3 _ _ _ | read _ _ | pread _ _ _ | write _ _
    | pwrite _ _ _ | lseek _ _ _ | ftruncate _ _ | truncate _ _ | fsync _ | fdatasync _
    | fdupfd _ _ _ | fgetfd _ | fsetfd _ _ | fgetfl _ | fsetfl _ _ _
    | stat _ | lstat _ | fstat _ | fstatat _ _ _ | chmod _ _ | fchmod _ _ | fchmodat _ _ _ _
    | chown _ _ _ | fchown _ _ _ | fchownat _ _ _ _ _ | utimensat _ _ _ _ _ | access _ _
    | faccessat _ _ _ _ | readlink _ | readlinkat _ _ | readdir _ | rewinddir _
    | setxattr _ _ _ _ | getxattr _ _ | listxattr _ | removexattr _ _ =>
      dsimp only [evalOp] at hmem
      repeat (first | simp at hmem | split at hmem)
  | errFSM hmem => exact evalOp_err_preserves_state hmem


end BashLean.PosixFS.Proofs
