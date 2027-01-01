-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Proofs.Invariants.IO

namespace BashLean.PosixFS.Proofs

theorem evalOp_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {op : PosixOp} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalOp prof pid op s) : s'.WF := by
  cases op with
  | createProc newPid uid gid umask groups =>
    dsimp only [evalOp] at h
    cases hnp : s.procs.get newPid with
    | some _ => simp [hnp] at h
    | none =>
      simp only [hnp, List.mem_singleton, Outcome.ok.injEq] at h
      rcases h with ⟨hs', _⟩; subst hs'
      rcases hwf.root_exists with ⟨mr, ur, gr, esr, ar, mtr, ctr, xar, hr⟩
      exact FSState.setProc_wf hwf newPid _ ⟨some FSState.rootIno, mr, ur, gr, esr, ar, mtr, ctr, xar, hr⟩
        (fun _ _ hf => by cases hf)
  | addGroup gid =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      have hpr := lookupProc_ok_get hp
      simp only [hp, List.mem_singleton, Outcome.ok.injEq] at h
      rcases h with ⟨hs', _⟩; subst hs'
      rcases hwf.procs_wf pid proc hpr with ⟨hcwd, hfds⟩
      exact FSState.setProc_wf hwf pid _ hcwd hfds
  | chdir path =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      have hpr := lookupProc_ok_get hp
      simp only [hp] at h
      cases hr : resolveAt prof.traits s proc proc.cwd path true with
      | error _ => simp [hr] at h
      | ok ino =>
        simp only [hr] at h
        cases hi : s.inodes.get ino with
        | none => simp [hi] at h
        | some node =>
          simp only [hi] at h
          by_cases hkd : (node.kind != .dir) = true
          · simp [hkd] at h
          · have hdir : node.kind = .dir := by simpa using hkd
            simp only [hkd, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hpx : (!checkPerm proc node false false true) = true
            · simp [hpx] at h
            · simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
              rcases h with ⟨hs', _⟩; subst hs'
              have hdw : ∃ p, s.IsDirWithParent ino p := by
                cases node with | mk k m u g d a mt ct xa =>
                  have hkm := (hwf.inodes_wf ino _ hi).1
                  cases k <;> cases d <;> simp_all [Inode.kindMatchesData]
                  exact ⟨_, m, u, g, _, a, mt, ct, xa, hi⟩
              exact FSState.setProc_wf hwf pid _ hdw (hwf.procs_wf pid proc hpr).2
  | fchdir fd =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      have hpr := lookupProc_ok_get hp
      simp only [hp] at h
      cases hf : lookupFd s proc fd with
      | error _ => simp [hf] at h
      | ok q =>
        rcases q with ⟨oid, ofd, node⟩
        have hino := (lookupFd_ok_spec hf).2
        simp only [hf] at h
        by_cases hkd : (node.kind != .dir) = true
        · simp [hkd] at h
        · have hdir : node.kind = .dir := by simpa using hkd
          simp only [hkd, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hpx : (!checkPerm proc node false false true) = true
          · simp [hpx] at h
          · simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
            rcases h with ⟨hs', _⟩; subst hs'
            have hdw : ∃ p, s.IsDirWithParent ofd.ino p := by
              cases node with | mk k m u g d a mt ct xa =>
                have hkm := (hwf.inodes_wf ofd.ino _ hino).1
                cases k <;> cases d <;> simp_all [Inode.kindMatchesData]
                exact ⟨_, m, u, g, _, a, mt, ct, xa, hino⟩
            exact FSState.setProc_wf hwf pid _ hdw (hwf.procs_wf pid proc hpr).2
  | umask mask =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      have hpr := lookupProc_ok_get hp
      simp only [hp, List.mem_singleton, Outcome.ok.injEq] at h
      rcases h with ⟨hs', _⟩; subst hs'
      rcases hwf.procs_wf pid proc hpr with ⟨hcwd, hfds⟩
      exact FSState.setProc_wf hwf pid _ hcwd hfds
  | execve =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok _ =>
      simp only [hp, List.mem_singleton, Outcome.ok.injEq] at h
      rcases h with ⟨hs', _⟩; subst hs'
      exact closeCloexecFds_wf hwf pid
  | «open» path flags mode => dsimp only [evalOp] at h; exact evalOpenAt_preserves_wf hwf h
  | openat dirfd path flags mode => exact evalOpenAt_preserves_wf hwf h
  | close fd =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      have hpr := lookupProc_ok_get hp
      simp only [hp] at h
      cases hc : closeFdInState s pid proc fd with
      | none => simp [hc] at h
      | some st' =>
        simp only [hc, List.mem_singleton, Outcome.ok.injEq] at h
        rcases h with ⟨hs', _⟩; subst hs'
        exact closeFdInState_wf hwf hpr hc
  | dup fd =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      have hpr := lookupProc_ok_get hp
      simp only [hp] at h
      cases hfe : proc.fds.get fd with
      | none => simp [hfe] at h
      | some fe =>
        simp only [hfe, List.mem_singleton, Outcome.ok.injEq] at h
        rcases h with ⟨hs', _⟩; subst hs'
        exact FSState.allocFd_wf (slot := lowestFreeFdFrom proc.fds 0 (proc.fds.length + 1)) hwf false hpr ((hwf.procs_wf pid proc hpr).2 fd fe hfe).2
  | dup2 oldfd newfd | dup3 oldfd newfd _ =>
    have dup_body : ∀ {clo : Bool} {proc : ProcState} {fe : FdEntry},
        s.procs.get pid = some proc →
        proc.fds.get oldfd = some fe →
        let s1 := (closeFdInState s pid proc newfd).getD s
        let p1 := (s1.procs.get pid).getD proc
        ({ s1.setProc pid { p1 with fds := p1.fds.set newfd ⟨fe.ofd, clo⟩ } with
            nextFd := max s1.nextFd (newfd + 1) }).WF := by
      intro clo proc fe hpr hfe
      have hs1_wf : ((closeFdInState s pid proc newfd).getD s).WF := by
        cases hc : closeFdInState s pid proc newfd with
        | none => exact hwf
        | some st' => exact closeFdInState_wf hwf hpr hc
      have hof_eq : ((closeFdInState s pid proc newfd).getD s).openFiles = s.openFiles := by
        unfold closeFdInState
        cases hgn : proc.fds.get newfd with
        | none => rfl
        | some _ => dsimp only; split <;> rfl
      have hoid_ok : (((closeFdInState s pid proc newfd).getD s).openFiles.get fe.ofd).isSome = true := by
        rw [hof_eq]; exact ((hwf.procs_wf pid proc hpr).2 oldfd fe hfe).2
      have hp1_ex : ∃ p1, ((closeFdInState s pid proc newfd).getD s).procs.get pid = some p1 := by
        unfold closeFdInState
        cases hgn : proc.fds.get newfd with
        | none => exact ⟨proc, hpr⟩
        | some _ =>
          refine ⟨{ proc with fds := proc.fds.erase newfd }, ?_⟩
          dsimp only; split <;> simp [FSState.setLocks, FSState.setProc, AssocMap.get_set_eq]
      rcases hp1_ex with ⟨p1, hp1⟩
      rcases hs1_wf.procs_wf pid p1 hp1 with ⟨hcwd1, hfds1⟩
      let s1 := (closeFdInState s pid proc newfd).getD s
      exact
        { clock_valid := hs1_wf.clock_valid
          root_exists := hs1_wf.root_exists
          inodes_wf := hs1_wf.inodes_wf
          entries_wf := hs1_wf.entries_wf
          dir_single_parent := hs1_wf.dir_single_parent
          named_dir_parent_agrees := hs1_wf.named_dir_parent_agrees
          dir_parent_exists := hs1_wf.dir_parent_exists
          dir_acyclic := hs1_wf.dir_acyclic
          ofds_wf := hs1_wf.ofds_wf
          procs_wf := by
            intro pid' proc' hget
            simp only [FSState.setProc, AssocMap.get_set_cases] at hget
            by_cases heqp : pid' = pid
            · subst heqp; simp only [↓reduceIte, Option.some.injEq] at hget; subst hget
              refine ⟨by simp [hp1]; exact hcwd1, ?_⟩
              intro fd' fe' hfg
              simp only [hp1, Option.getD_some, AssocMap.get_set_cases] at hfg
              by_cases heqf : fd' = newfd
              · subst heqf; simp only [↓reduceIte, Option.some.injEq] at hfg; subst hfg
                exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _), hoid_ok⟩
              · simp only [heqf, ↓reduceIte] at hfg
                exact ⟨Nat.lt_of_lt_of_le (hfds1 fd' fe' hfg).1 (Nat.le_max_left _ _), (hfds1 fd' fe' hfg).2⟩
            · simp only [heqp, ↓reduceIte] at hget
              rcases hs1_wf.procs_wf pid' proc' hget with ⟨hc, hf⟩
              exact ⟨hc, fun fd' fe' hg => ⟨Nat.lt_of_lt_of_le (hf fd' fe' hg).1 (Nat.le_max_left _ _), (hf fd' fe' hg).2⟩⟩
          locks_wf := hs1_wf.locks_wf
          locks_consistent := hs1_wf.locks_consistent }
    dsimp only [evalOp] at h
    first
      | (by_cases heq : (oldfd == newfd) = true
         · simp [heq] at h
         · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
           cases hp : lookupProc s pid with
           | error _ => simp [hp] at h
           | ok proc =>
             have hpr := lookupProc_ok_get hp
             simp only [hp] at h
             cases hfe : proc.fds.get oldfd with
             | none => simp [hfe] at h
             | some fe =>
               simp only [hfe, List.mem_singleton, Outcome.ok.injEq] at h
               rcases h with ⟨hs', _⟩; subst hs'
               exact dup_body hpr hfe)
      | (cases hp : lookupProc s pid with
         | error _ => simp [hp] at h
         | ok proc =>
           have hpr := lookupProc_ok_get hp
           simp only [hp] at h
           cases hfe : proc.fds.get oldfd with
           | none => simp [hfe] at h
           | some fe =>
             simp only [hfe] at h
             by_cases heq : (oldfd == newfd) = true
             · simp only [heq, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
               rcases h with ⟨hs', _⟩; subst hs'; exact hwf
             · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
               rcases h with ⟨hs', _⟩; subst hs'
               exact dup_body hpr hfe)
  | read fd len => exact read_preserves_wf hwf h
  | pread _ _ _ => have := pread_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | write fd data => exact write_preserves_wf hwf h
  | pwrite fd off data => exact pwrite_preserves_wf hwf h
  | lseek fd whence off => exact lseek_preserves_wf hwf h
  | ftruncate fd sz => exact ftruncate_preserves_wf hwf h
  | truncate path sz => exact truncate_preserves_wf hwf h
  | fdupfd fd minFd cloexec =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      cases hf : proc.fds.get fd with
      | none => simp [hf] at h
      | some fe =>
        simp only [hf, List.mem_singleton, Outcome.ok.injEq] at h
        rcases h with ⟨hs', _⟩
        unfold allocFdFrom at hs'
        subst hs'
        have hproc_s : s.procs.get pid = some proc := by
          unfold lookupProc at hp; split at hp <;> simp_all
        have hofd_ok : (s.openFiles.get fe.ofd).isSome = true :=
          ((hwf.procs_wf pid proc hproc_s).2 fd fe hf).2
        refine
          { clock_valid := hwf.clock_valid
            root_exists := hwf.root_exists
            inodes_wf := hwf.inodes_wf
            entries_wf := hwf.entries_wf
            dir_single_parent := hwf.dir_single_parent
            named_dir_parent_agrees := hwf.named_dir_parent_agrees
            dir_parent_exists := hwf.dir_parent_exists
            dir_acyclic := hwf.dir_acyclic
            ofds_wf := hwf.ofds_wf
            procs_wf := by
              intro p' proc' hget
              let nfd := lowestFreeFdFrom proc.fds minFd (proc.fds.length + 1)
              by_cases hpe : p' = pid
              · subst hpe
                simp only [FSState.setProc, AssocMap.get_set_eq, Option.some.injEq] at hget
                subst hget
                rcases hwf.procs_wf p' proc hproc_s with ⟨hcwd, hfds⟩
                refine ⟨hcwd, fun f0 fe0 hg0 => ?_⟩
                by_cases hfe : f0 = nfd
                · subst hfe
                  simp only [nfd, AssocMap.get_set_eq, Option.some.injEq] at hg0
                  subst hg0
                  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _), hofd_ok⟩
                · dsimp only at hg0
                  rw [AssocMap.get_set_ne _ _ hfe] at hg0
                  have ho := hfds f0 fe0 hg0
                  exact ⟨Nat.lt_of_lt_of_le ho.1 (Nat.le_max_left _ _), ho.2⟩
              · simp only [FSState.setProc, AssocMap.get_set_ne _ _ hpe] at hget
                rcases hwf.procs_wf p' proc' hget with ⟨hcwd, hfds⟩
                exact ⟨hcwd, fun f0 fe0 hg0 =>
                  let ho := hfds f0 fe0 hg0
                  ⟨Nat.lt_of_lt_of_le ho.1 (Nat.le_max_left _ _), ho.2⟩⟩
            locks_wf := hwf.locks_wf
            locks_consistent := hwf.locks_consistent }
  | fgetfd _ => have := fgetfd_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | fsetfd fd cloexec =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      cases hf : proc.fds.get fd with
      | none => simp [hf] at h
      | some fe =>
        simp only [hf, List.mem_singleton, Outcome.ok.injEq] at h
        rcases h with ⟨hs', _⟩; subst hs'
        have hproc_s : s.procs.get pid = some proc := by
          unfold lookupProc at hp; split at hp <;> simp_all
        refine
          { clock_valid := hwf.clock_valid
            root_exists := hwf.root_exists
            inodes_wf := hwf.inodes_wf
            entries_wf := hwf.entries_wf
            dir_single_parent := hwf.dir_single_parent
            named_dir_parent_agrees := hwf.named_dir_parent_agrees
            dir_parent_exists := hwf.dir_parent_exists
            dir_acyclic := hwf.dir_acyclic
            ofds_wf := hwf.ofds_wf
            procs_wf := by
              intro p' proc' hget
              by_cases hpe : p' = pid
              · subst hpe
                simp only [FSState.setProc, AssocMap.get_set_eq, Option.some.injEq] at hget
                subst hget
                rcases hwf.procs_wf p' proc hproc_s with ⟨hcwd, hfds⟩
                refine ⟨hcwd, fun f0 fe0 hg0 => ?_⟩
                by_cases hfe : f0 = fd
                · subst hfe
                  simp only [AssocMap.get_set_eq, Option.some.injEq] at hg0
                  subst hg0
                  exact hfds f0 fe hf
                · dsimp only at hg0
                  rw [AssocMap.get_set_ne _ _ hfe] at hg0
                  exact hfds f0 fe0 hg0
              · simp only [FSState.setProc, AssocMap.get_set_ne _ _ hpe] at hget
                exact hwf.procs_wf p' proc' hget
            locks_wf := hwf.locks_wf
            locks_consistent := hwf.locks_consistent }
  | fgetfl _ => have := fgetfl_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | fsetfl fd append nonblock =>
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
        simp only [hf, List.mem_singleton, Outcome.ok.injEq] at h
        rcases h with ⟨hs', _⟩; subst hs'
        exact setOfd_wf_of_get hwf hofd rfl
  | fchmodat dirfd path mode flags =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      cases hd : resolveDirfd s proc dirfd with
      | error _ => simp [hd] at h
      | ok base =>
        simp only [hd] at h
        cases hr : resolveAt prof.traits s proc base path (!flags.symlinkNoFollow) with
        | error _ => simp [hr] at h
        | ok ino =>
          simp only [hr] at h
          cases hi : s.inodes.get ino with
          | none => simp [hi] at h
          | some node =>
            simp only [hi] at h
            repeat (first | (simp at h; try (rcases h with ⟨hs', _⟩; subst hs')) | split at h)
            have hwf0 := FSState.tickClock_wf hwf
            have hts := Timestamp.tick_valid s.clock
            have hcts := (hwf.inodes_wf ino node hi).2.1
            exact FSState.setInodeMeta_wf hwf0 hi _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts
  | fchownat dirfd path uidOpt gidOpt flags =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      have hstep : ∀ (t : Except Errno InodeId),
          Outcome.ok s' res ∈ (match t with
            | .error e => [Outcome.err s e]
            | .ok ino =>
              match s.inodes.get ino with
              | none => [Outcome.err s .ENOENT]
              | some node =>
                let newUid := uidOpt.getD node.uid
                let newGid := gidOpt.getD node.gid
                if proc.uid != 0 && (newUid != node.uid || proc.uid != node.uid || (newGid != node.gid && !inGroup proc newGid)) then
                  [Outcome.err s .EPERM]
                else
                  let (st, ts) := s.tickClock
                  let m' := clearSetidOnChown node
                  [Outcome.ok (st.setInode ino { node with mode := m', uid := newUid, gid := newGid, ctime := ts }) PosixResult.okUnit]) →
          s'.WF := by
        intro t ht
        cases t with
        | error _ => simp at ht
        | ok ino =>
          dsimp only at ht
          cases hino : s.inodes.get ino with
          | none => simp [hino] at ht
          | some node =>
            simp only [hino] at ht
            repeat (first | (simp at ht; try (rcases ht with ⟨hs', _⟩; subst hs')) | split at ht)
            have hwf0 := FSState.tickClock_wf hwf
            have hts := Timestamp.tick_valid s.clock
            have hcts := (hwf.inodes_wf ino node hino).2.1
            exact FSState.setInodeMeta_wf hwf0 hino _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts
      exact hstep _ h
  | fsync _ => have := fsync_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | fdatasync _ => have := fdatasync_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | stat _ => have := stat_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | lstat _ => have := lstat_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | fstat _ => have := fstat_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | fstatat _ _ _ => have := fstatat_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | chmod path mode =>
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
          repeat (first | (simp at h; try (rcases h with ⟨hs', _⟩; subst hs')) | split at h)
          have hwf0 := FSState.tickClock_wf hwf
          have hts := Timestamp.tick_valid s.clock
          have hcts := (hwf.inodes_wf ino node hi).2.1
          exact FSState.setInodeMeta_wf hwf0 hi _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts
  | fchmod fd mode =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      cases hf : lookupFd s proc fd with
      | error _ => simp [hf] at h
      | ok q =>
        rcases q with ⟨_, ofd, node⟩
        have hino := (lookupFd_ok_spec hf).2
        simp only [hf] at h
        repeat (first | (simp at h; try (rcases h with ⟨hs', _⟩; subst hs')) | split at h)
        have hwf0 := FSState.tickClock_wf hwf
        have hts := Timestamp.tick_valid s.clock
        have hcts := (hwf.inodes_wf ofd.ino node hino).2.1
        exact FSState.setInodeMeta_wf hwf0 hino _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts
  | chown path uid gid =>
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
          repeat (first | (simp at h; try (rcases h with ⟨hs', _⟩; subst hs')) | split at h)
          have hwf0 := FSState.tickClock_wf hwf
          have hts := Timestamp.tick_valid s.clock
          have hcts := (hwf.inodes_wf ino node hi).2.1
          exact FSState.setInodeMeta_wf hwf0 hi _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts
  | fchown fd uid gid =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      cases hf : lookupFd s proc fd with
      | error _ => simp [hf] at h
      | ok q =>
        rcases q with ⟨_, ofd, node⟩
        have hino := (lookupFd_ok_spec hf).2
        simp only [hf] at h
        repeat (first | (simp at h; try (rcases h with ⟨hs', _⟩; subst hs')) | split at h)
        have hwf0 := FSState.tickClock_wf hwf
        have hts := Timestamp.tick_valid s.clock
        have hcts := (hwf.inodes_wf ofd.ino node hino).2.1
        exact FSState.setInodeMeta_wf hwf0 hino _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts
  | utimensat dirfd pathOpt atArg mtArg flags =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      split at h
      · simp at h
      · rename_i ino _
        cases hi : s.inodes.get ino with
        | none => simp [hi] at h
        | some node =>
          simp only [hi] at h
          split at h
          · simp at h
          · cases ha : resolveTimespec atArg node.atime s.tickClock.2 with
            | error _ => simp [ha] at h
            | ok a' =>
              cases hm : resolveTimespec mtArg node.mtime s.tickClock.2 with
              | error _ => simp [ha, hm] at h
              | ok m' =>
                simp only [ha, hm, List.mem_singleton, Outcome.ok.injEq] at h
                rcases h with ⟨hs', _⟩; subst hs'
                have hwf0 := FSState.tickClock_wf hwf
                have hts := Timestamp.tick_valid s.clock
                have hcts := (hwf.inodes_wf ino node hi).2.1
                have hav : a'.valid := by
                  cases atArg <;> simp [resolveTimespec] at ha
                  · subst ha; exact hcts.1
                  · subst ha; exact hts
                  · split at ha
                    · cases ha; assumption
                    · cases ha
                have hmv : m'.valid := by
                  cases mtArg <;> simp [resolveTimespec] at hm
                  · subst hm; exact hcts.2.1
                  · subst hm; exact hts
                  · split at hm
                    · cases hm; assumption
                    · cases hm
                exact FSState.setInodeMeta_wf hwf0 hi _ _ _ _ _ _ _ hav hmv hts
  | access _ _ => have := access_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | faccessat _ _ _ _ => have := faccessat_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | mkdir path mode => dsimp only [evalOp] at h; exact evalMkdirAt_preserves_wf hwf h
  | mkdirat dirfd path mode => exact evalMkdirAt_preserves_wf hwf h
  | rmdir path => dsimp only [evalOp] at h; exact evalRmdirAt_preserves_wf hwf h
  | unlink path => exact evalUnlinkAt_preserves_wf hwf h
  | unlinkat dirfd path flags => exact evalUnlinkAt_preserves_wf hwf h
  | link oldP newP =>
    dsimp only [evalOp] at h
    cases hfl : prof.traits.linkFollowsSymlinkDefault with
    | some _ => rw [hfl] at h; exact evalLinkAt_preserves_wf hwf h
    | none =>
      rw [hfl] at h
      simp only [List.mem_append] at h
      rcases h with h1 | h2
      · exact evalLinkAt_preserves_wf hwf h1
      · exact evalLinkAt_preserves_wf hwf h2
  | linkat odfd oldP ndfd newP flags => exact evalLinkAt_preserves_wf hwf h
  | symlink tgt lp => dsimp only [evalOp] at h; exact evalSymlinkAt_preserves_wf hwf h
  | symlinkat tgt ndfd lp => exact evalSymlinkAt_preserves_wf hwf h
  | readlink _ => have := readlink_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | readlinkat _ _ => have := readlinkat_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | rename _ _ => dsimp only [evalOp] at h; exact evalRenameAt2_preserves_wf hwf h
  | renameat _ _ _ _ => dsimp only [evalOp] at h; exact evalRenameAt2_preserves_wf hwf h
  | renameat2 _ _ _ _ _ => dsimp only [evalOp] at h; exact evalRenameAt2_preserves_wf hwf h
  | readdir fd =>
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
          | file _ => simp [hd] at h
          | symlink _ => simp [hd] at h
          | dir _ _ =>
            simp only [hd, List.mem_singleton, Outcome.ok.injEq] at h
            rcases h with ⟨hs', _⟩; subst hs'
            exact setOfd_wf_of_get hwf hofd rfl
  | rewinddir fd =>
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
        cases hd : node.data with
        | file _ => simp [hd] at h
        | symlink _ => simp [hd] at h
        | dir _ _ =>
          simp only [hd, List.mem_singleton, Outcome.ok.injEq] at h
          rcases h with ⟨hs', _⟩; subst hs'
          exact setOfd_wf_of_get hwf hofd rfl
  | setLock fd lt rng | setOfdLock fd lt rng =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      cases hf : lookupFd s proc fd with
      | error _ => simp [hf] at h
      | ok q =>
        rcases q with ⟨_, ofd, node⟩
        have hino := (lookupFd_ok_spec hf).2
        simp only [hf] at h
        exact setLock_wf hwf (by simp [hino]) h
  | getLock _ _ _ => have := getLock_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | getOfdLock _ _ _ => have := getOfdLock_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | setxattr path name val flags =>
    dsimp only [evalOp] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      split at h
      · simp at h
      · cases hr : resolveAt prof.traits s proc proc.cwd path true with
        | error _ => simp [hr] at h
        | ok ino =>
          simp only [hr] at h
          cases hi : s.inodes.get ino with
          | none => simp [hi] at h
          | some node =>
            simp only [hi] at h
            split at h
            · simp at h
            · have hwf0 := FSState.tickClock_wf hwf
              have hts := Timestamp.tick_valid s.clock
              have hcts := (hwf.inodes_wf ino node hi).2.1
              cases flags with
              | default =>
                simp only [List.mem_singleton, Outcome.ok.injEq] at h
                rcases h with ⟨hs', _⟩; subst hs'
                exact FSState.setInodeMeta_wf hwf0 hi _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts
              | create =>
                dsimp only at h; split at h
                · simp at h
                · simp only [List.mem_singleton, Outcome.ok.injEq] at h
                  rcases h with ⟨hs', _⟩; subst hs'
                  exact FSState.setInodeMeta_wf hwf0 hi _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts
              | replace =>
                dsimp only at h; split at h
                · simp at h
                · simp only [List.mem_singleton, Outcome.ok.injEq] at h
                  rcases h with ⟨hs', _⟩; subst hs'
                  exact FSState.setInodeMeta_wf hwf0 hi _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts
  | getxattr _ _ => have := getxattr_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | listxattr _ => have := listxattr_preserves_state h; dsimp only [OutcomePreservesState] at this; rw [this]; exact hwf
  | removexattr path name =>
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
          repeat (first | (simp at h; try (rcases h with ⟨hs', _⟩; subst hs')) | split at h)
          have hwf0 := FSState.tickClock_wf hwf
          have hts := Timestamp.tick_valid s.clock
          have hcts := (hwf.inodes_wf ino node hi).2.1
          exact FSState.setInodeMeta_wf hwf0 hi _ _ _ _ _ _ _ hcts.1 hcts.2.1 hts

theorem stepPosix_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {op : PosixOp} {res : PosixResult}
    (hwf : s.WF) (h : StepPosix prof s pid op res s') : s'.WF := by
  cases h with
  | okFSM hmem => exact evalOp_preserves_wf hwf hmem
  | errFSM hmem => rw [evalOp_err_preserves_state hmem]; exact hwf
  | shortRead _ _ _ hofd _ _ => exact setOfd_wf_of_get hwf hofd rfl
  | shortWrite _ _ _ hofd hino hfile _ htick _ _ =>
    have hst : _ = s.tickClock.1 := (Prod.mk.inj htick).1.symm
    have hts_eq : _ = s.tickClock.2 := (Prod.mk.inj htick).2.symm
    subst hst; subst hts_eq
    have hwf0 : s.tickClock.1.WF := FSState.tickClock_wf hwf
    have hts : s.tickClock.2.valid := Timestamp.tick_valid s.clock
    have hkind := kind_eq_file_of_data (hwf.inodes_wf _ _ hino).1 hfile
    have hcts := (hwf.inodes_wf _ _ hino).2.1
    refine setOfd_wf_of_get (FSState.setNonDirInode_wf hwf0 hino ?_ ?_ ?_ ?_) hofd rfl
    · simp [hkind]
    · simp [hkind]
    · simp [Inode.kindMatchesData, hkind]
    · exact ⟨hcts.1, hts, hts⟩
  | readdirPerm hmem _ => exact evalOp_preserves_wf hwf hmem

end BashLean.PosixFS.Proofs
