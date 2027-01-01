-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Ops
import BashLean.PosixFS.Proofs.Hoare
import BashLean.PosixFS.Proofs.Invariants.Locks
import BashLean.PosixFS.Proofs.Invariants.Rename

/-!
# Per-Operation & Top-Level Well-Formedness Preservation

Split out from `BashLean.PosixFS.Proofs.Invariants` for faster incremental compilation.
-/

namespace BashLean.PosixFS.Proofs

/-! ## Helpers for `procs_wf` Preservation -/

theorem kind_eq_file_of_data {n : Inode} {bs : List UInt8}
    (hkm : n.kindMatchesData) (hd : n.data = .file bs) : n.kind = .file := by
  cases n with | mk k _ _ _ d _ _ _ _ => cases k <;> simp_all [Inode.kindMatchesData]

theorem kind_ne_dir_of_data_file {n : Inode} {bs : List UInt8}
    (hkm : n.kindMatchesData) (hd : n.data = .file bs) : n.kind ≠ .dir := by
  rw [kind_eq_file_of_data hkm hd]; decide

theorem kind_ne_dir_of_data_symlink {n : Inode} {t : String}
    (hkm : n.kindMatchesData) (hd : n.data = .symlink t) : n.kind ≠ .dir := by
  cases n with | mk k _ _ _ d _ _ _ _ => cases k <;> simp_all [Inode.kindMatchesData]

/-! ## Per-Operation Preservation Lemmas -/

theorem openExisting_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {proc : ProcState} {ino : InodeId} {flags : OpenFlags} {skipPerm : Bool} {res : PosixResult}
    (hwf : s.WF) (hproc : s.procs.get pid = some proc)
    (h : Outcome.ok s' res ∈ openExisting prof pid proc ino flags skipPerm s) : s'.WF := by
  unfold openExisting at h
  cases hi : s.inodes.get ino with
  | none => simp [hi] at h
  | some node =>
    simp only [hi] at h
    split at h
    · simp at h
    · have hro : FSM.ReadOnly (FSM.checkErrors prof
        [(.ENOTDIR, flags.directory && node.kind != .dir),
         (.EISDIR, node.kind == .dir && (flags.wantsWrite || flags.trunc)),
         (.EACCES, !skipPerm && !checkPerm proc node flags.wantsRead (flags.wantsWrite || flags.trunc) false)]) :=
        FSM.checkErrors_readOnly _ _
      rcases List.mem_flatMap.mp h with ⟨o, ho, hmem⟩
      cases o with
      | err _ _ => simp at hmem
      | unspecified _ => simp at hmem
      | ok st _ =>
        rw [hro s _ ho] at hmem
        simp only [Bind.bind, FSM.bind, FSM.get, FSM.put, FSM.pure,
                   List.flatMap_cons, List.flatMap_nil, List.append_nil,
                   List.mem_singleton, Outcome.ok.injEq] at hmem
        rcases hmem with ⟨hs', _⟩
        subst hs'
        dsimp only [allocFd]
        let s1 : FSState :=
          if flags.trunc then
            match node.data with
            | .file _ =>
              let (st0, ts) := s.tickClock
              st0.setInode ino { node with mode := clearSetidOnWrite proc node, data := .file [], mtime := ts, ctime := ts }
            | _ => s
          else s
        have hs1_wf : s1.WF := by
          dsimp only [s1]
          split
          · cases hd : node.data with
            | file _ =>
              have hwf0 := FSState.tickClock_wf hwf
              have hi0 : s.tickClock.1.inodes.get ino = some node := hi
              have hkind := kind_eq_file_of_data (hwf.inodes_wf ino node hi).1 hd
              have hts0 := (hwf.inodes_wf ino node hi).2.1
              have htv : Timestamp.valid s.tickClock.2 := Timestamp.tick_valid _
              exact FSState.setNonDirInode_wf hwf0 hi0 (by rw [hkind]; decide) (by rw [hkind]; decide)
                (by simp [Inode.kindMatchesData, hkind]) ⟨hts0.1, htv, htv⟩
            | dir _ _ => exact hwf
            | symlink _ => exact hwf
          · exact hwf
        have hino_s1 : (s1.inodes.get ino).isSome = true := by
          dsimp only [s1]; split
          · cases node.data with
            | file _ => simp [FSState.setInode, AssocMap.get_set_eq]
            | dir _ _ => simp [hi]
            | symlink _ => simp [hi]
          · simp [hi]
        have hproc_s1 : s1.procs.get pid = some proc := by
          dsimp only [s1]; split
          · cases node.data <;> exact hproc
          · exact hproc
        let ofd : OpenFileDesc := ⟨ino, 0, flags.wantsRead, flags.wantsWrite, flags.append, 0, flags.nonblock, flags.sync⟩
        have hs2_wf := FSState.allocOfd_wf hs1_wf ofd hino_s1
        have hoid_s2 : (({ s1 with openFiles := s1.openFiles.set s1.nextOfd ofd, nextOfd := s1.nextOfd + 1 } : FSState).openFiles.get s1.nextOfd).isSome = true := by
          simp [AssocMap.get_set_eq]
        exact FSState.allocFd_wf (slot := lowestFreeFdFrom proc.fds 0 (proc.fds.length + 1)) hs2_wf (oid := s1.nextOfd) flags.cloexec hproc_s1 hoid_s2

theorem createAndOpen_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {proc : ProcState} {parent : InodeId} {name : String} {flags : OpenFlags}
    {mode : UInt32} {res : PosixResult}
    (hwf : s.WF) (hproc : s.procs.get pid = some proc)
    (h : Outcome.ok s' res ∈ createAndOpen prof pid proc parent name flags mode s) : s'.WF := by
  unfold createAndOpen at h
  split at h
  · simp at h
  · rename_i hval
    have hvalid : isValidComponent name = true := by simpa using hval
    split at h
    · simp at h
    · cases hp : s.inodes.get parent with
      | none => simp [hp] at h
      | some pnode =>
        have hkm := (hwf.inodes_wf parent pnode hp).1
        cases pnode with | mk pk pm pu pg pd pa pmt pct pxa =>
        cases pd with
        | file _ => simp [hp] at h
        | symlink _ => simp [hp] at h
        | dir pp es =>
          have hpk : pk = .dir := by cases pk <;> simp [Inode.kindMatchesData] at hkm ⊢
          subst hpk
          simp only [hp] at h
          split at h
          · simp at h
          · split at h
            · simp at h
            · simp only [List.mem_singleton, Outcome.ok.injEq] at h
              rcases h with ⟨hs', _⟩; subst hs'
              dsimp only [allocFd]
              let st := s.tickClock.1
              let ts := s.tickClock.2
              have hwf0 : st.WF := FSState.tickClock_wf hwf
              have hts : ts.valid := Timestamp.tick_valid _
              have hp0 : st.inodes.get parent = some ⟨.dir, pm, pu, pg, .dir pp es, pa, pmt, pct, pxa⟩ := hp
              let ng := inheritCreateGidAndMode prof.traits proc ⟨.dir, pm, pu, pg, .dir pp es, pa, pmt, pct, pxa⟩ false mode
              let newNode : Inode := ⟨.file, ng.2, proc.uid, ng.1, .file [], ts, ts, ts, []⟩
              have hs1_wf : ({ st with
                  inodes := (st.inodes.set st.nextIno newNode).set parent
                    ⟨.dir, pm, pu, pg, .dir pp (es.set name st.nextIno), pa, ts, ts, pxa⟩
                  nextIno := st.nextIno + 1 } : FSState).WF :=
                FSState.createInodeInDir_wf hwf0 newNode ts ts hp0 hvalid trivial ⟨hts, hts, hts⟩ hts hts
                  (fun _ hk => by simp [newNode] at hk) (fun _ _ _ _ _ _ _ _ _ heq => by simp [newNode] at heq)
              have hne : st.nextIno ≠ parent := (Nat.ne_of_lt (hwf0.inodes_wf parent _ hp0).2.2).symm
              let s1 : FSState := { st with
                  inodes := (st.inodes.set st.nextIno newNode).set parent
                    ⟨.dir, pm, pu, pg, .dir pp (es.set name st.nextIno), pa, ts, ts, pxa⟩
                  nextIno := st.nextIno + 1 }
              have hino_s1 : (s1.inodes.get st.nextIno).isSome = true := by
                simp [s1, AssocMap.get_set_ne _ _ hne, AssocMap.get_set_eq]
              let ofd : OpenFileDesc := ⟨st.nextIno, 0, flags.wantsRead, flags.wantsWrite, flags.append, 0, flags.nonblock, flags.sync⟩
              have hs2_wf := FSState.allocOfd_wf hs1_wf ofd hino_s1
              have hoid_s2 : (({ s1 with openFiles := s1.openFiles.set s1.nextOfd ofd, nextOfd := s1.nextOfd + 1 } : FSState).openFiles.get s1.nextOfd).isSome = true := by
                simp [AssocMap.get_set_eq]
              exact FSState.allocFd_wf (slot := lowestFreeFdFrom proc.fds 0 (proc.fds.length + 1)) hs2_wf (oid := s1.nextOfd) flags.cloexec hproc hoid_s2

theorem openCreatAux_preserves_wf (fuel : Nat) :
    ∀ {prof : OsProfile} {s s' : FSState}
      {pid : Pid} {proc : ProcState} {baseDir : InodeId} {raw : String}
      {flags : OpenFlags} {mode : UInt32} {res : PosixResult},
      s.WF → s.procs.get pid = some proc →
      Outcome.ok s' res ∈ openCreatAux prof pid proc baseDir raw flags mode fuel s →
      s'.WF := by
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    intro prof s s' pid proc baseDir raw flags mode res hwf hproc h
    cases n with
    | zero => simp [openCreatAux, FSM.raise] at h
    | succ f =>
      unfold openCreatAux at h
      cases hr : resolveParentAtFuel prof.traits s proc baseDir raw (f + 1) with
      | error err =>
        simp only [hr] at h
        cases err
        all_goals dsimp only at h
        all_goals first
          | (split at h
             · simp at h
             · exact openExisting_preserves_wf hwf hproc h)
          | simp at h
      | ok q =>
        rcases q with ⟨par, nm, ts, rf⟩
        simp only [hr] at h
        by_cases hts : ts = true
        · simp only [hts, ↓reduceIte] at h
          split at h
          · simp at h
          · cases hrv : resolveAtFuel prof.traits s proc baseDir raw true rf with
            | ok _ => simp only [hrv] at h; exact openExisting_preserves_wf hwf hproc h
            | error err =>
              simp only [hrv] at h
              cases err
              all_goals first
                | exact (not_ok_of_mem_map_err h).elim
                | simp at h
        · simp only [hts, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hdot : (nm == "." || nm == "..") = true
          · simp only [hdot, ↓reduceIte] at h
            split at h
            · simp at h
            · cases hrv : resolveAtFuel prof.traits s proc baseDir raw true rf with
              | error _ => simp [hrv] at h
              | ok _ => simp only [hrv] at h; exact openExisting_preserves_wf hwf hproc h
          · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at h
            cases hgp : s.inodes.get par with
            | none => simp [hgp] at h
            | some pn =>
              simp only [hgp] at h
              cases hpd : pn.data with
              | file _ => simp [hpd] at h
              | symlink _ => simp [hpd] at h
              | dir _ es =>
                simp only [hpd] at h
                split at h
                · simp at h
                · cases hes : es.get nm with
                  | none =>
                    simp only [hes] at h
                    split at h
                    · simp at h
                    · exact createAndOpen_preserves_wf hwf hproc h
                  | some ch =>
                    simp only [hes] at h
                    split at h
                    · simp at h
                    · cases hch : s.inodes.get ch with
                      | none => simp only [hch] at h; exact createAndOpen_preserves_wf hwf hproc h
                      | some cn =>
                        simp only [hch] at h
                        cases cn with
                        | mk ck cm cu cg cd ca cmt cc cx =>
                          cases ck <;> cases cd <;> simp only at h
                          all_goals first
                            | exact openExisting_preserves_wf hwf hproc h
                            | (split at h
                               · simp at h
                               · cases rf with
                                 | zero => simp at h
                                 | succ rf' =>
                                   exact ih (min rf' f) (Nat.lt_succ_of_le (Nat.min_le_right _ _)) hwf hproc h)

theorem evalOpenAt_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {flags : OpenFlags} {mode : UInt32} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalOpenAt prof pid dirfd path flags mode s) : s'.WF := by
  unfold evalOpenAt at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    have hproc : s.procs.get pid = some proc := by
      unfold lookupProc at hp; cases hg : s.procs.get pid <;> simp_all
    simp only [hp] at h
    cases hd : resolveDirfd s proc dirfd with
    | error _ => simp [hd] at h
    | ok base =>
      simp only [hd] at h
      by_cases hc : flags.creat = true
      · simp only [hc, ↓reduceIte] at h
        split at h
        · simp at h
        · split at h
          · simp only [List.mem_cons] at h
            rcases h with h0 | h1
            · cases h0
            · exact openCreatAux_preserves_wf SYMLOOP_MAX hwf hproc h1
          · exact openCreatAux_preserves_wf SYMLOOP_MAX hwf hproc h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : resolveAtFuel prof.traits s proc base path (!flags.noFollow) SYMLOOP_MAX with
        | error _ => simp [hr] at h
        | ok p =>
          simp only [hr] at h
          cases hi : s.inodes.get p.1 with
          | none => simp [hi] at h
          | some n =>
            simp only [hi] at h
            cases n with
            | mk k _ _ _ _ _ _ _ _ =>
              cases k <;> simp only at h
              all_goals first
                | exact openExisting_preserves_wf hwf hproc h
                | (split at h
                   · simp at h
                   · exact openExisting_preserves_wf hwf hproc h)

theorem evalMkdirAt_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {mode : UInt32} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalMkdirAt prof pid dirfd path mode s) : s'.WF := by
  unfold evalMkdirAt at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    cases hd : resolveDirfd s proc dirfd with
    | error _ => simp [hd] at h
    | ok base =>
      simp only [hd] at h
      cases hr : resolveParentAt prof.traits s proc base path with
      | error err =>
        simp only [hr] at h
        cases err
        all_goals dsimp only at h
        all_goals first
          | (repeat (first | simp at h | split at h))
          | simp at h
      | ok q =>
        rcases q with ⟨par, nm, _⟩
        simp only [hr] at h
        by_cases hdot : (nm == "." || nm == "..") = true
        · simp [hdot] at h
        · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hval : (!isValidComponent nm) = true
          · simp [hval] at h
          · have hvalid : isValidComponent nm = true := by simpa using hval
            simp only [hval, Bool.false_eq_true, ↓reduceIte] at h
            cases hpar : s.inodes.get par with
            | none => simp [hpar] at h
            | some pn =>
              have hkm := (hwf.inodes_wf par pn hpar).1
              cases pn with | mk pk pm pu pg pd pa pmt pct pxa =>
              cases pk <;> cases pd <;> simp_all [Inode.kindMatchesData]
              rename_i pp es
              split at h
              · simp at h
              · cases hes : es.get nm with
                | some _ => simp [hes] at h
                | none =>
                  simp only [hes] at h
                  split at h
                  · simp at h
                  · split at h
                    · simp at h
                    · simp only [List.mem_singleton, Outcome.ok.injEq] at h
                      rcases h with ⟨hs', _⟩; subst hs'
                      have hwf0 := FSState.tickClock_wf hwf
                      have hts := Timestamp.tick_valid s.clock
                      exact FSState.createInodeInDir_wf hwf0 _ _ _ hpar hvalid trivial ⟨hts, hts, hts⟩ hts hts
                        (fun _ _ ⟨_, _, _, _, _, _, _, _, heq⟩ => by cases heq; rfl)
                        (fun _ _ _ _ _ _ _ _ _ heq => by cases heq; rfl)

theorem evalRmdirAt_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalRmdirAt prof pid dirfd path s) : s'.WF := by
  unfold evalRmdirAt at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    cases hd : resolveDirfd s proc dirfd with
    | error _ => simp [hd] at h
    | ok base =>
      simp only [hd] at h
      cases hr : resolveParentAt prof.traits s proc base path with
      | error err => simp [hr] at h
      | ok q =>
        rcases q with ⟨par, nm, _⟩
        simp only [hr] at h
        by_cases hdot : (nm == ".") = true
        · simp [hdot] at h
        · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hdd : (nm == "..") = true
          · simp only [hdd, ↓reduceIte] at h
            by_cases hr0 : (par == FSState.rootIno) = true
            · simp [hr0] at h
            · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at h
              cases hpar : s.inodes.get par with
              | none => simp [hpar] at h
              | some n =>
                have hkm := (hwf.inodes_wf par n hpar).1
                cases n with | mk k _ _ _ d _ _ _ _ =>
                  cases k <;> cases d <;> simp_all [Inode.kindMatchesData]
                  all_goals (try (split at h))
                  all_goals first | exact (not_ok_of_mem_map_err h).elim | simp at h
          · simp only [hdd, Bool.false_eq_true, ↓reduceIte] at h
            cases hpar : s.inodes.get par with
            | none => simp [hpar] at h
            | some pn =>
              have hkm := (hwf.inodes_wf par pn hpar).1
              cases pn with | mk pk pm pu pg pd pa pmt pct pxa =>
              cases pk <;> cases pd <;> simp_all [Inode.kindMatchesData]
              rename_i pp es
              split at h
              · simp at h
              · cases hes : es.get nm with
                | none => simp [hes] at h
                | some ch =>
                  simp only [hes] at h
                  split at h
                  · simp at h
                  · cases hch : s.inodes.get ch with
                    | none => simp [hch] at h
                    | some cn =>
                      have hckm := (hwf.inodes_wf ch cn hch).1
                      cases cn with | mk ck cm cu cg cd ca cmt cct cxa =>
                        cases cd with
                        | file _ => simp [hch] at h
                        | symlink _ => simp [hch] at h
                        | dir cpp ces =>
                          have hck : ck = .dir := by cases ck <;> simp [Inode.kindMatchesData] at hckm ⊢
                          subst hck
                          simp only [hch] at h
                          split at h
                          · have hro : FSM.ReadOnly (FSM.checkErrors prof
                                [(.EACCES, !checkPerm proc ⟨.dir, pm, pu, pg, .dir pp es, pa, pmt, pct, pxa⟩ false true false),
                                 (.EPERM, !checkSticky prof.traits proc ⟨.dir, pm, pu, pg, .dir pp es, pa, pmt, pct, pxa⟩
                                            ⟨.dir, cm, cu, cg, .dir cpp ces, ca, cmt, cct, cxa⟩)]) :=
                              FSM.checkErrors_readOnly _ _
                            simp only [Bind.bind, FSM.bind, FSM.pure, List.mem_flatMap] at h
                            rcases h with ⟨o, ho, hm⟩
                            cases o with
                            | ok st _ =>
                              simp only [List.mem_singleton, Outcome.ok.injEq] at hm
                              rw [hm.1, hro s _ ho]; exact hwf
                            | err _ _ => simp at hm
                            | unspecified _ => exact nomatch hm
                          · by_cases hce : ces = []
                            · simp only [hce, ↓reduceIte, List.mem_singleton, Outcome.ok.injEq] at h
                              rcases h with ⟨hs', _⟩; subst hs'
                              have hwf0 := FSState.tickClock_wf hwf
                              have hts := Timestamp.tick_valid s.clock
                              exact FSState.removeDirEntry_wf hwf0 hpar nm _ _ hts hts
                            · simp only [hce, ↓reduceIte] at h
                              exact (not_ok_of_mem_map_err h).elim

theorem evalUnlinkAt_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {dirfd : Option Fd} {path : String} {flags : AtFlags} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalUnlinkAt prof pid dirfd path flags s) : s'.WF := by
  unfold evalUnlinkAt at h
  by_cases hr : flags.removeDir = true
  · simp only [hr, ↓reduceIte] at h; exact evalRmdirAt_preserves_wf hwf h
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
    cases hp : lookupProc s pid with
    | error _ => simp [hp] at h
    | ok proc =>
      simp only [hp] at h
      cases hd : resolveDirfd s proc dirfd with
      | error _ => simp [hd] at h
      | ok base =>
        simp only [hd] at h
        cases hres : resolveParentAt prof.traits s proc base path with
        | error err =>
          simp only [hres] at h
          cases err <;> first | exact (not_ok_of_mem_map_err h).elim | simp at h
        | ok q =>
          rcases q with ⟨par, nm, ts⟩
          simp only [hres] at h
          by_cases hdot : (nm == "." || nm == "..") = true
          · simp only [hdot, ↓reduceIte] at h; exact (not_ok_of_mem_map_err h).elim
          · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at h
            cases hpar : s.inodes.get par with
            | none => simp [hpar] at h
            | some pn =>
              have hkm := (hwf.inodes_wf par pn hpar).1
              cases pn with | mk pk pm pu pg pd pa pmt pct pxa =>
              cases pk <;> cases pd <;> simp_all [Inode.kindMatchesData]
              rename_i pp es
              split at h
              · simp at h
              · cases hes : es.get nm with
                | none => simp [hes] at h
                | some ch =>
                  simp only [hes] at h
                  cases hch : s.inodes.get ch with
                  | none => simp [hch] at h
                  | some cn =>
                    simp only [hch] at h
                    split at h
                    · exact (not_ok_of_mem_map_err h).elim
                    · rename_i hnd
                      have hnd' : cn.kind ≠ .dir := by simpa using hnd
                      repeat (first | simp at h; try (rcases h with ⟨hs', _⟩; subst hs') | split at h)
                      have hwf0 := FSState.tickClock_wf hwf
                      have hts := Timestamp.tick_valid s.clock
                      have hwf1 := FSState.removeDirEntry_wf hwf0 hpar nm _ _ hts hts
                      have hne_c : ch ≠ par := by
                        intro heq; subst heq; rw [hpar] at hch; cases hch; exact hnd' rfl
                      have hc1 : ((s.tickClock.1).setInode par
                          ⟨.dir, pm, pu, pg, .dir pp (es.erase nm), pa, s.tickClock.2, s.tickClock.2, pxa⟩).inodes.get ch = some cn := by
                        simp [FSState.setInode, FSState.tickClock, AssocMap.get_set_ne _ _ hne_c, hch]
                      have hcts := (hwf.inodes_wf ch cn hch).2.1
                      exact FSState.setInodeMeta_wf hwf1 hc1 cn.mode cn.uid cn.gid cn.atime cn.mtime s.tickClock.2 cn.xattrs hcts.1 hcts.2.1 hts

theorem evalLinkAt_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {odfd : Option Fd} {oldP : String} {ndfd : Option Fd} {newP : String}
    {follow : Bool} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalLinkAt prof pid odfd oldP ndfd newP follow s) : s'.WF := by
  unfold evalLinkAt at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    cases h1 : resolveDirfd s proc odfd with
    | error _ => simp [h1] at h
    | ok ob =>
      cases h2 : resolveDirfd s proc ndfd with
      | error _ => simp [h1, h2] at h
      | ok nb =>
        simp only [h1, h2] at h
        cases hres : resolveAt prof.traits s proc ob oldP follow with
        | error _ => simp [hres] at h
        | ok tgt =>
          simp only [hres] at h
          cases ht : s.inodes.get tgt with
          | none => simp [ht] at h
          | some tn =>
            simp only [ht] at h
            cases hp2 : resolveParentAt prof.traits s proc nb newP with
            | error err => simp only [hp2] at h; cases err <;> simp at h
            | ok q =>
              rcases q with ⟨dp, dn, tsl⟩
              simp only [hp2] at h
              split at h
              · simp at h
              · rename_i hval
                have hvalid : isValidComponent dn = true := by simpa using hval
                cases hdp : s.inodes.get dp with
                | none => simp [hdp] at h
                | some dnode =>
                  have hkm := (hwf.inodes_wf dp dnode hdp).1
                  cases dnode with | mk dk dm du dg dd da dmt dct dxa =>
                  cases dk <;> cases dd <;> simp_all [Inode.kindMatchesData]
                  rename_i dpar des
                  split at h
                  · simp at h
                  · cases hdn : des.get dn with
                    | some _ => simp [hdn] at h
                    | none =>
                      simp only [hdn] at h
                      split at h
                      · simp at h
                      · split at h
                        · simp at h
                        · split at h
                          · simp at h
                          · split at h
                            · simp at h
                            · rename_i hnd
                              have hnotdir : tn.kind ≠ .dir := by simpa using hnd
                              simp only [List.mem_singleton, Outcome.ok.injEq] at h
                              rcases h with ⟨hs', _⟩; subst hs'
                              have hwf0 := FSState.tickClock_wf hwf
                              have hts := Timestamp.tick_valid s.clock
                              have hwf1 := FSState.addNonDirEntry_wf hwf0 hdp ht hnotdir hvalid s.tickClock.2 s.tickClock.2 hts hts
                              have hne_t : tgt ≠ dp := by
                                intro heq; subst heq; rw [hdp] at ht; cases ht; exact hnotdir rfl
                              have ht1 : (s.tickClock.1.setInode dp
                                  ⟨.dir, dm, du, dg, .dir dpar (des.set dn tgt), da, s.tickClock.2, s.tickClock.2, dxa⟩).inodes.get tgt = some tn := by
                                simp [FSState.setInode, FSState.tickClock, AssocMap.get_set_ne _ _ hne_t, ht]
                              have hcts := (hwf.inodes_wf tgt tn ht).2.1
                              exact FSState.setInodeMeta_wf hwf1 ht1 tn.mode tn.uid tn.gid tn.atime tn.mtime s.tickClock.2 tn.xattrs hcts.1 hcts.2.1 hts

theorem evalSymlinkAt_preserves_wf {prof : OsProfile} {s s' : FSState} {pid : Pid}
    {tgt : String} {ndfd : Option Fd} {lp : String} {res : PosixResult}
    (hwf : s.WF) (h : Outcome.ok s' res ∈ evalSymlinkAt prof pid tgt ndfd lp s) : s'.WF := by
  unfold evalSymlinkAt at h
  cases hp : lookupProc s pid with
  | error _ => simp [hp] at h
  | ok proc =>
    simp only [hp] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · cases hd : resolveDirfd s proc ndfd with
        | error _ => simp [hd] at h
        | ok base =>
          simp only [hd] at h
          cases hr : resolveParentAt prof.traits s proc base lp with
          | error err => simp only [hr] at h; cases err <;> simp at h
          | ok q =>
            rcases q with ⟨par, nm, _⟩
            simp only [hr] at h
            split at h
            · simp at h
            · rename_i hval
              have hvalid : isValidComponent nm = true := by simpa using hval
              cases hpar : s.inodes.get par with
              | none => simp [hpar] at h
              | some pnode =>
                have hkm := (hwf.inodes_wf par pnode hpar).1
                cases pnode with | mk pk pm pu pg pd pa pmt pct pxa =>
                cases pk <;> cases pd <;> simp_all [Inode.kindMatchesData]
                rename_i pp es
                repeat (first | (simp at h; try (rcases h with ⟨hs', _⟩; subst hs')) | split at h)
                have hwf0 := FSState.tickClock_wf hwf
                have hts := Timestamp.tick_valid s.clock
                exact FSState.createInodeInDir_wf hwf0 _ _ _ hpar hvalid trivial ⟨hts, hts, hts⟩ hts hts
                  (fun _ hk => by cases hk) (fun _ _ _ _ _ _ _ _ _ heq => by cases heq)


end BashLean.PosixFS.Proofs
