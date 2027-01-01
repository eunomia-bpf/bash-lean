-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Core.Filesystem

namespace BashLean.PosixFS

namespace FSState

/-! ## Reusable `WF` Preservation Lemmas -/

theorem tickClock_wf {s : FSState} (hwf : s.WF) : (s.tickClock).1.WF :=
  { hwf with clock_valid := Timestamp.tick_valid s.clock }

/-- Replacing a non-directory inode with another non-directory inode preserves `WF`. -/
theorem setNonDirInode_wf {s : FSState} (hwf : s.WF) {ino : InodeId} {old node : Inode}
    (hget : s.inodes.get ino = some old)
    (holdND : old.kind ≠ .dir)
    (hnewND : node.kind ≠ .dir)
    (hkm : node.kindMatchesData)
    (hts : node.timestampsValid) :
    (s.setInode ino node).WF := by
  have hlt : ino < s.nextIno := (hwf.inodes_wf ino old hget).2.2
  have hne_root : ino ≠ rootIno := by
    intro heq; subst heq
    rcases hwf.root_exists with ⟨_, _, _, _, _, _, _, _, hr⟩
    rw [hr] at hget; cases hget; exact holdND rfl
  have hEntry_iff : ∀ d n c, (s.setInode ino node).HasDirEntry d n c ↔ s.HasDirEntry d n c := by
    intro d n c; constructor
    · rintro ⟨m, u, g, p, es, at_, mt_, ct_, xa, hd, he⟩
      simp only [setInode, AssocMap.get_set_cases] at hd
      split at hd
      · simp only [Option.some.injEq] at hd; subst hd; exact absurd rfl hnewND
      · exact ⟨m, u, g, p, es, at_, mt_, ct_, xa, hd, he⟩
    · rintro ⟨m, u, g, p, es, at_, mt_, ct_, xa, hd, he⟩
      have hne : d ≠ ino := by
        intro heq; subst heq; rw [hget] at hd; cases hd; exact holdND rfl
      exact ⟨m, u, g, p, es, at_, mt_, ct_, xa, by simp [setInode, AssocMap.get_set_cases, hne, hd], he⟩
  have hDirP_iff : ∀ i p, (s.setInode ino node).IsDirWithParent i p ↔ s.IsDirWithParent i p := by
    intro i p; constructor
    · rintro ⟨m, u, g, es, at_, mt_, ct_, xa, hi⟩
      simp only [setInode, AssocMap.get_set_cases] at hi
      split at hi
      · simp only [Option.some.injEq] at hi; subst hi; exact absurd rfl hnewND
      · exact ⟨m, u, g, es, at_, mt_, ct_, xa, hi⟩
    · rintro ⟨m, u, g, es, at_, mt_, ct_, xa, hi⟩
      have hne : i ≠ ino := by
        intro heq; subst heq; rw [hget] at hi; cases hi; exact holdND rfl
      exact ⟨m, u, g, es, at_, mt_, ct_, xa, by simp [setInode, AssocMap.get_set_cases, hne, hi]⟩
  have hSome : ∀ i, (s.inodes.get i).isSome = true →
      ((s.setInode ino node).inodes.get i).isSome = true := by
    intro i hi; simp only [setInode, AssocMap.get_set_cases]; split <;> first | rfl | exact hi
  exact
    { clock_valid := hwf.clock_valid
      root_exists := by
        rcases hwf.root_exists with ⟨m, u, g, es, at_, mt_, ct_, xa, hr⟩
        exact ⟨m, u, g, es, at_, mt_, ct_, xa, by simp [setInode, AssocMap.get_set_cases, hne_root.symm, hr]⟩
      inodes_wf := by
        intro i n hi
        simp only [setInode, AssocMap.get_set_cases] at hi
        split at hi
        · rename_i heq; subst heq; simp only [Option.some.injEq] at hi; subst hi; exact ⟨hkm, hts, hlt⟩
        · exact hwf.inodes_wf i n hi
      entries_wf := fun d n c he =>
        let ⟨hv, hs⟩ := hwf.entries_wf d n c ((hEntry_iff d n c).mp he)
        ⟨hv, hSome c hs⟩
      dir_single_parent := fun d₁ n₁ d₂ n₂ c h1 h2 ⟨p, hp⟩ =>
        hwf.dir_single_parent d₁ n₁ d₂ n₂ c
          ((hEntry_iff _ _ _).mp h1) ((hEntry_iff _ _ _).mp h2) ⟨p, (hDirP_iff c p).mp hp⟩
      named_dir_parent_agrees := fun d n c p h1 hp =>
        hwf.named_dir_parent_agrees d n c p ((hEntry_iff _ _ _).mp h1) ((hDirP_iff c p).mp hp)
      dir_parent_exists := fun c p hp =>
        hSome p (hwf.dir_parent_exists c p ((hDirP_iff c (some p)).mp hp))
      dir_acyclic := by
        rcases hwf.dir_acyclic with ⟨depth, hdep⟩
        exact ⟨depth, fun c p hne hp => hdep c p hne ((hDirP_iff c (some p)).mp hp)⟩
      ofds_wf := fun oid ofd h =>
        let ⟨hl, hs⟩ := hwf.ofds_wf oid ofd h; ⟨hl, hSome ofd.ino hs⟩
      procs_wf := fun pid proc h =>
        let ⟨⟨p, hp⟩, hfd⟩ := hwf.procs_wf pid proc h
        ⟨⟨p, (hDirP_iff proc.cwd p).mpr hp⟩, hfd⟩
      locks_wf := fun entry he => hSome entry.1 (hwf.locks_wf entry he)
      locks_consistent := hwf.locks_consistent }

/-- Updating only metadata (`mode`, `uid`, `gid`, timestamps, `xattrs`) of any existing
inode (including directories) preserves `WF`. -/
theorem setInodeMeta_wf {s : FSState} (hwf : s.WF) {ino : InodeId} {old : Inode}
    (hget : s.inodes.get ino = some old)
    (m : UInt32) (u : Uid) (g : Gid)
    (at_ mt_ ct_ : Timestamp) (xa : AssocMap String (List UInt8))
    (hat : at_.valid) (hmt : mt_.valid) (hct : ct_.valid) :
    (s.setInode ino { old with mode := m, uid := u, gid := g, atime := at_, mtime := mt_, ctime := ct_, xattrs := xa }).WF := by
  let upd : Inode := { old with mode := m, uid := u, gid := g, atime := at_, mtime := mt_, ctime := ct_, xattrs := xa }
  have hlt : ino < s.nextIno := (hwf.inodes_wf ino old hget).2.2
  have hkm : upd.kindMatchesData := (hwf.inodes_wf ino old hget).1
  have hts : upd.timestampsValid := ⟨hat, hmt, hct⟩
  have hEntry_iff : ∀ d n c, (s.setInode ino upd).HasDirEntry d n c ↔ s.HasDirEntry d n c := by
    intro d n c; constructor
    · rintro ⟨m', u', g', p, es, a', m'', c', x', hd, he⟩
      simp only [setInode, AssocMap.get_set_cases] at hd
      split at hd
      · rename_i heq; subst heq; simp only [Option.some.injEq] at hd
        cases old; simp only [upd, Inode.mk.injEq] at hd
        rcases hd with ⟨rfl, _, _, _, rfl, _, _, _, _⟩
        exact ⟨_, _, _, p, es, _, _, _, _, hget, he⟩
      · exact ⟨m', u', g', p, es, a', m'', c', x', hd, he⟩
    · rintro ⟨m', u', g', p, es, a', m'', c', x', hd, he⟩
      by_cases heq : d = ino
      · subst heq; rw [hget] at hd; simp only [Option.some.injEq] at hd; subst hd
        exact ⟨m, u, g, p, es, at_, mt_, ct_, xa, by simp [setInode, upd], he⟩
      · exact ⟨m', u', g', p, es, a', m'', c', x', by simp [setInode, AssocMap.get_set_cases, heq, hd], he⟩
  have hDirP_iff : ∀ i p, (s.setInode ino upd).IsDirWithParent i p ↔ s.IsDirWithParent i p := by
    intro i p; constructor
    · rintro ⟨m', u', g', es, a', m'', c', x', hi⟩
      simp only [setInode, AssocMap.get_set_cases] at hi
      split at hi
      · rename_i heq; subst heq; simp only [Option.some.injEq] at hi
        cases old; simp only [upd, Inode.mk.injEq] at hi
        rcases hi with ⟨rfl, _, _, _, rfl, _, _, _, _⟩
        exact ⟨_, _, _, es, _, _, _, _, hget⟩
      · exact ⟨m', u', g', es, a', m'', c', x', hi⟩
    · rintro ⟨m', u', g', es, a', m'', c', x', hi⟩
      by_cases heq : i = ino
      · subst heq; rw [hget] at hi; simp only [Option.some.injEq] at hi; subst hi
        exact ⟨m, u, g, es, at_, mt_, ct_, xa, by simp [setInode, upd]⟩
      · exact ⟨m', u', g', es, a', m'', c', x', by simp [setInode, AssocMap.get_set_cases, heq, hi]⟩
  have hSome : ∀ i, (s.inodes.get i).isSome = true → ((s.setInode ino upd).inodes.get i).isSome = true := by
    intro i hi; simp only [setInode, AssocMap.get_set_cases]; split <;> first | rfl | exact hi
  exact
    { clock_valid := hwf.clock_valid
      root_exists := by
        rcases hwf.root_exists with ⟨mr, ur, gr, es, a', m'', c', x', hr⟩
        by_cases heq : rootIno = ino
        · subst heq; rw [hget] at hr; simp only [Option.some.injEq] at hr; subst hr
          exact ⟨m, u, g, es, at_, mt_, ct_, xa, by simp [setInode]⟩
        · exact ⟨mr, ur, gr, es, a', m'', c', x', by simp [setInode, AssocMap.get_set_cases, heq, hr]⟩
      inodes_wf := by
        intro i n hi
        simp only [setInode, AssocMap.get_set_cases] at hi
        split at hi
        · rename_i heq; subst heq; simp only [Option.some.injEq] at hi; subst hi; exact ⟨hkm, hts, hlt⟩
        · exact hwf.inodes_wf i n hi
      entries_wf := fun d n c he =>
        let ⟨hv, hs⟩ := hwf.entries_wf d n c ((hEntry_iff d n c).mp he)
        ⟨hv, hSome c hs⟩
      dir_single_parent := fun d₁ n₁ d₂ n₂ c h1 h2 ⟨p, hp⟩ =>
        hwf.dir_single_parent d₁ n₁ d₂ n₂ c
          ((hEntry_iff _ _ _).mp h1) ((hEntry_iff _ _ _).mp h2) ⟨p, (hDirP_iff c p).mp hp⟩
      named_dir_parent_agrees := fun d n c p h1 hp =>
        hwf.named_dir_parent_agrees d n c p ((hEntry_iff _ _ _).mp h1) ((hDirP_iff c p).mp hp)
      dir_parent_exists := fun c p hp =>
        hSome p (hwf.dir_parent_exists c p ((hDirP_iff c (some p)).mp hp))
      dir_acyclic := by
        rcases hwf.dir_acyclic with ⟨depth, hdep⟩
        exact ⟨depth, fun c p hne hp => hdep c p hne ((hDirP_iff c (some p)).mp hp)⟩
      ofds_wf := fun oid ofd h =>
        let ⟨hl, hs⟩ := hwf.ofds_wf oid ofd h; ⟨hl, hSome ofd.ino hs⟩
      procs_wf := fun pid proc h =>
        let ⟨⟨p, hp⟩, hfd⟩ := hwf.procs_wf pid proc h
        ⟨⟨p, (hDirP_iff proc.cwd p).mpr hp⟩, hfd⟩
      locks_wf := fun entry he => hSome entry.1 (hwf.locks_wf entry he)
      locks_consistent := hwf.locks_consistent }

/-- Removing an entry from an existing directory (with optional mtime/ctime update) preserves `WF`. -/
theorem removeDirEntry_wf {s : FSState} (hwf : s.WF) {d : InodeId}
    {m : UInt32} {u : Uid} {g : Gid} {p : Option InodeId} {es : AssocMap String InodeId}
    {at_ mt_ ct_ : Timestamp} {xa : AssocMap String (List UInt8)}
    (hd : s.inodes.get d = some ⟨.dir, m, u, g, .dir p es, at_, mt_, ct_, xa⟩)
    (name : String) (mt' ct' : Timestamp) (hmt : mt'.valid) (hct : ct'.valid) :
    (s.setInode d ⟨.dir, m, u, g, .dir p (es.erase name), at_, mt', ct', xa⟩).WF := by
  have hlt : d < s.nextIno := (hwf.inodes_wf d _ hd).2.2
  have hat : at_.valid := (hwf.inodes_wf d _ hd).2.1.1
  let upd : Inode := ⟨.dir, m, u, g, .dir p (es.erase name), at_, mt', ct', xa⟩
  have hEntry_imp : ∀ d' n c, (s.setInode d upd).HasDirEntry d' n c → s.HasDirEntry d' n c := by
    rintro d' n c ⟨m', u', g', p', es', a', m'', c', x', hget, he⟩
    simp only [setInode, AssocMap.get_set_cases] at hget
    split at hget
    · rename_i heq; subst heq
      simp only [Option.some.injEq, upd, Inode.mk.injEq, InodeData.dir.injEq] at hget
      rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
      simp only [AssocMap.get_erase_cases] at he
      split at he
      · cases he
      · exact ⟨m, u, g, p, es, at_, mt_, ct_, xa, hd, he⟩
    · exact ⟨m', u', g', p', es', a', m'', c', x', hget, he⟩
  have hDirP_iff : ∀ i q, (s.setInode d upd).IsDirWithParent i q ↔ s.IsDirWithParent i q := by
    intro i q; constructor
    · rintro ⟨m', u', g', es', a', m'', c', x', hi⟩
      simp only [setInode, AssocMap.get_set_cases] at hi
      split at hi
      · rename_i heq; subst heq
        simp only [Option.some.injEq, upd, Inode.mk.injEq, InodeData.dir.injEq] at hi
        rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
        exact ⟨m, u, g, es, at_, mt_, ct_, xa, hd⟩
      · exact ⟨m', u', g', es', a', m'', c', x', hi⟩
    · rintro ⟨m', u', g', es', a', m'', c', x', hi⟩
      by_cases heq : i = d
      · subst heq; rw [hd] at hi
        simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
        rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
        exact ⟨m, u, g, es.erase name, at_, mt', ct', xa, by simp [setInode, upd]⟩
      · exact ⟨m', u', g', es', a', m'', c', x', by simp [setInode, AssocMap.get_set_cases, heq, hi]⟩
  have hSome : ∀ i, (s.inodes.get i).isSome = true → ((s.setInode d upd).inodes.get i).isSome = true := by
    intro i hi; simp only [setInode, AssocMap.get_set_cases]; split <;> first | rfl | exact hi
  exact
    { clock_valid := hwf.clock_valid
      root_exists := by
        rcases hwf.root_exists with ⟨mr, ur, gr, esr, a', m'', c', x', hr⟩
        by_cases heq : rootIno = d
        · subst heq; rw [hd] at hr
          simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hr
          rcases hr with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
          exact ⟨m, u, g, es.erase name, at_, mt', ct', xa, by simp [setInode]⟩
        · exact ⟨mr, ur, gr, esr, a', m'', c', x', by simp [setInode, AssocMap.get_set_cases, heq, hr]⟩
      inodes_wf := by
        intro i n hi
        simp only [setInode, AssocMap.get_set_cases] at hi
        split at hi
        · rename_i heq; subst heq; simp only [Option.some.injEq] at hi; subst hi
          exact ⟨trivial, ⟨hat, hmt, hct⟩, hlt⟩
        · exact hwf.inodes_wf i n hi
      entries_wf := fun d' n c he =>
        let ⟨hv, hs⟩ := hwf.entries_wf d' n c (hEntry_imp d' n c he)
        ⟨hv, hSome c hs⟩
      dir_single_parent := fun d₁ n₁ d₂ n₂ c h1 h2 ⟨q, hq⟩ =>
        hwf.dir_single_parent d₁ n₁ d₂ n₂ c
          (hEntry_imp _ _ _ h1) (hEntry_imp _ _ _ h2) ⟨q, (hDirP_iff c q).mp hq⟩
      named_dir_parent_agrees := fun d' n c q h1 hq =>
        hwf.named_dir_parent_agrees d' n c q (hEntry_imp _ _ _ h1) ((hDirP_iff c q).mp hq)
      dir_parent_exists := fun c q hq =>
        hSome q (hwf.dir_parent_exists c q ((hDirP_iff c (some q)).mp hq))
      dir_acyclic := by
        rcases hwf.dir_acyclic with ⟨depth, hdep⟩
        exact ⟨depth, fun c q hne hq => hdep c q hne ((hDirP_iff c (some q)).mp hq)⟩
      ofds_wf := fun oid ofd h =>
        let ⟨hl, hs⟩ := hwf.ofds_wf oid ofd h; ⟨hl, hSome ofd.ino hs⟩
      procs_wf := fun pid proc h =>
        let ⟨⟨q, hq⟩, hfd⟩ := hwf.procs_wf pid proc h
        ⟨⟨q, (hDirP_iff proc.cwd q).mpr hq⟩, hfd⟩
      locks_wf := fun entry he => hSome entry.1 (hwf.locks_wf entry he)
      locks_consistent := hwf.locks_consistent }

/-- Updating an open file description for an existing inode preserves `WF`. -/
theorem setOfd_wf {s : FSState} (hwf : s.WF) {oid : OpenFileId} {ofd : OpenFileDesc}
    (hlt : oid < s.nextOfd) (hino : (s.inodes.get ofd.ino).isSome = true) :
    (s.setOfd oid ofd).WF where
  clock_valid := hwf.clock_valid
  root_exists := hwf.root_exists
  inodes_wf := hwf.inodes_wf
  entries_wf := hwf.entries_wf
  dir_single_parent := hwf.dir_single_parent
  named_dir_parent_agrees := hwf.named_dir_parent_agrees
  dir_parent_exists := hwf.dir_parent_exists
  dir_acyclic := hwf.dir_acyclic
  ofds_wf := by
    intro oid' ofd' h
    simp only [setOfd, AssocMap.get_set_cases] at h
    split at h
    · rename_i heq; subst heq; simp only [Option.some.injEq] at h; subst h; exact ⟨hlt, hino⟩
    · exact hwf.ofds_wf oid' ofd' h
  procs_wf := by
    intro pid proc h
    rcases hwf.procs_wf pid proc h with ⟨hcwd, hfds⟩
    refine ⟨hcwd, fun fd fe hf => ?_⟩
    rcases hfds fd fe hf with ⟨hl, hs⟩
    exact ⟨hl, by simp only [setOfd, AssocMap.get_set_cases]; split <;> first | rfl | exact hs⟩
  locks_wf := hwf.locks_wf
  locks_consistent := hwf.locks_consistent

/-- Allocating a new open file description (at `s.nextOfd`) preserves `WF`. -/
theorem allocOfd_wf {s : FSState} (hwf : s.WF) (ofd : OpenFileDesc)
    (hino : (s.inodes.get ofd.ino).isSome = true) :
    ({ s with
        openFiles := s.openFiles.set s.nextOfd ofd
        nextOfd   := s.nextOfd + 1 }).WF where
  clock_valid := hwf.clock_valid
  root_exists := hwf.root_exists
  inodes_wf := hwf.inodes_wf
  entries_wf := hwf.entries_wf
  dir_single_parent := hwf.dir_single_parent
  named_dir_parent_agrees := hwf.named_dir_parent_agrees
  dir_parent_exists := hwf.dir_parent_exists
  dir_acyclic := hwf.dir_acyclic
  ofds_wf := by
    intro oid' ofd' h
    simp only [AssocMap.get_set_cases] at h
    split at h
    · rename_i heq; subst heq; simp only [Option.some.injEq] at h; subst h
      exact ⟨Nat.lt_succ_self _, hino⟩
    · rcases hwf.ofds_wf oid' ofd' h with ⟨hl, hs⟩
      exact ⟨Nat.lt_trans hl (Nat.lt_succ_self _), hs⟩
  procs_wf := by
    intro pid proc h
    rcases hwf.procs_wf pid proc h with ⟨hcwd, hfds⟩
    refine ⟨hcwd, fun fd fe hf => ?_⟩
    rcases hfds fd fe hf with ⟨hl, hs⟩
    exact ⟨hl, by simp only [AssocMap.get_set_cases]; split <;> first | rfl | exact hs⟩
  locks_wf := hwf.locks_wf
  locks_consistent := hwf.locks_consistent

/-- Updating a process record with a valid `cwd` and valid fds preserves `WF`. -/
theorem setProc_wf {s : FSState} (hwf : s.WF) (pid : Pid) (proc : ProcState)
    (hcwd : ∃ p, s.IsDirWithParent proc.cwd p)
    (hfds : ∀ fd fe, proc.fds.get fd = some fe →
      fd < s.nextFd ∧ (s.openFiles.get fe.ofd).isSome = true) :
    (s.setProc pid proc).WF where
  clock_valid := hwf.clock_valid
  root_exists := hwf.root_exists
  inodes_wf := hwf.inodes_wf
  entries_wf := hwf.entries_wf
  dir_single_parent := hwf.dir_single_parent
  named_dir_parent_agrees := hwf.named_dir_parent_agrees
  dir_parent_exists := hwf.dir_parent_exists
  dir_acyclic := hwf.dir_acyclic
  ofds_wf := hwf.ofds_wf
  procs_wf := by
    intro pid' proc' h
    simp only [setProc, AssocMap.get_set_cases] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨hcwd, hfds⟩
    · exact hwf.procs_wf pid' proc' h
  locks_wf := hwf.locks_wf
  locks_consistent := hwf.locks_consistent

/-- Updating the lock table preserves `WF` when every lock targets a live inode and no two conflict. -/
theorem setLocks_wf {s : FSState} (hwf : s.WF) (locks : List (InodeId × PosixLock))
    (hl : ∀ entry ∈ locks, (s.inodes.get entry.1).isSome = true)
    (hc : ∀ l₁ ∈ locks, ∀ l₂ ∈ locks, l₁.1 = l₂.1 → locksConflict l₁.2 l₂.2 = false) :
    (s.setLocks locks).WF where
  clock_valid := hwf.clock_valid
  root_exists := hwf.root_exists
  inodes_wf := hwf.inodes_wf
  entries_wf := hwf.entries_wf
  dir_single_parent := hwf.dir_single_parent
  named_dir_parent_agrees := hwf.named_dir_parent_agrees
  dir_parent_exists := hwf.dir_parent_exists
  dir_acyclic := hwf.dir_acyclic
  ofds_wf := hwf.ofds_wf
  procs_wf := hwf.procs_wf
  locks_wf := hl
  locks_consistent := hc

/-- Adding a new entry pointing to an existing non-directory inode preserves `WF`. -/
theorem addNonDirEntry_wf {s : FSState} (hwf : s.WF) {d child : InodeId}
    {m : UInt32} {u : Uid} {g : Gid} {p : Option InodeId} {es : AssocMap String InodeId}
    {at_ mt_ ct_ : Timestamp} {xa : AssocMap String (List UInt8)}
    {cnode : Inode} {name : String}
    (hd : s.inodes.get d = some ⟨.dir, m, u, g, .dir p es, at_, mt_, ct_, xa⟩)
    (hc : s.inodes.get child = some cnode)
    (hnd : cnode.kind ≠ .dir)
    (hvalid : isValidComponent name = true)
    (mt' ct' : Timestamp) (hmt : mt'.valid) (hct : ct'.valid) :
    (s.setInode d ⟨.dir, m, u, g, .dir p (es.set name child), at_, mt', ct', xa⟩).WF := by
  have hlt : d < s.nextIno := (hwf.inodes_wf d _ hd).2.2
  have hat : at_.valid := (hwf.inodes_wf d _ hd).2.1.1
  let upd : Inode := ⟨.dir, m, u, g, .dir p (es.set name child), at_, mt', ct', xa⟩
  have hEntry_cases : ∀ d' n c, (s.setInode d upd).HasDirEntry d' n c →
      (d' = d ∧ n = name ∧ c = child) ∨ s.HasDirEntry d' n c := by
    rintro d' n c ⟨m', u', g', p', es', a', m'', c', x', hget, he⟩
    simp only [setInode, AssocMap.get_set_cases] at hget
    split at hget
    · rename_i heq; subst heq
      simp only [Option.some.injEq, upd, Inode.mk.injEq, InodeData.dir.injEq] at hget
      rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
      simp only [AssocMap.get_set_cases] at he
      split at he
      · rename_i hn; subst hn; simp only [Option.some.injEq] at he; subst he
        left; exact ⟨rfl, rfl, rfl⟩
      · right; exact ⟨m, u, g, p, es, at_, mt_, ct_, xa, hd, he⟩
    · right; exact ⟨m', u', g', p', es', a', m'', c', x', hget, he⟩
  have hDirP_iff : ∀ i q, (s.setInode d upd).IsDirWithParent i q ↔ s.IsDirWithParent i q := by
    intro i q; constructor
    · rintro ⟨m', u', g', es', a', m'', c', x', hi⟩
      simp only [setInode, AssocMap.get_set_cases] at hi
      split at hi
      · rename_i heq; subst heq
        simp only [Option.some.injEq, upd, Inode.mk.injEq, InodeData.dir.injEq] at hi
        rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
        exact ⟨m, u, g, es, at_, mt_, ct_, xa, hd⟩
      · exact ⟨m', u', g', es', a', m'', c', x', hi⟩
    · rintro ⟨m', u', g', es', a', m'', c', x', hi⟩
      by_cases heq : i = d
      · subst heq; rw [hd] at hi
        simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hi
        rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
        exact ⟨m, u, g, es.set name child, at_, mt', ct', xa, by simp [setInode, upd]⟩
      · exact ⟨m', u', g', es', a', m'', c', x', by simp [setInode, AssocMap.get_set_cases, heq, hi]⟩
  have hNotDir : ∀ q, ¬ s.IsDirWithParent child q := by
    rintro q ⟨_, _, _, _, _, _, _, _, hi⟩; rw [hc] at hi; cases hi; exact hnd rfl
  have hSome : ∀ i, (s.inodes.get i).isSome = true → ((s.setInode d upd).inodes.get i).isSome = true := by
    intro i hi; simp only [setInode, AssocMap.get_set_cases]; split <;> first | rfl | exact hi
  exact
    { clock_valid := hwf.clock_valid
      root_exists := by
        rcases hwf.root_exists with ⟨mr, ur, gr, esr, a', m'', c', x', hr⟩
        by_cases heq : rootIno = d
        · subst heq; rw [hd] at hr
          simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hr
          rcases hr with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
          exact ⟨m, u, g, es.set name child, at_, mt', ct', xa, by simp [setInode]⟩
        · exact ⟨mr, ur, gr, esr, a', m'', c', x', by simp [setInode, AssocMap.get_set_cases, heq, hr]⟩
      inodes_wf := by
        intro i n hi
        simp only [setInode, AssocMap.get_set_cases] at hi
        split at hi
        · rename_i heq; subst heq; simp only [Option.some.injEq] at hi; subst hi
          exact ⟨trivial, ⟨hat, hmt, hct⟩, hlt⟩
        · exact hwf.inodes_wf i n hi
      entries_wf := fun d' n c he => by
        rcases hEntry_cases d' n c he with ⟨_, hn', hc'⟩ | hold
        · rw [hn', hc']; exact ⟨hvalid, hSome child (by simp [hc])⟩
        · rcases hwf.entries_wf d' n c hold with ⟨hv, hs⟩; exact ⟨hv, hSome c hs⟩
      dir_single_parent := fun d₁ n₁ d₂ n₂ c h1 h2 ⟨q, hq⟩ => by
        have hq' := (hDirP_iff c q).mp hq
        rcases hEntry_cases d₁ n₁ c h1 with ⟨_, _, hc1⟩ | hold1
        · rw [hc1] at hq'; exact absurd hq' (hNotDir q)
        · rcases hEntry_cases d₂ n₂ c h2 with ⟨_, _, hc2⟩ | hold2
          · rw [hc2] at hq'; exact absurd hq' (hNotDir q)
          · exact hwf.dir_single_parent d₁ n₁ d₂ n₂ c hold1 hold2 ⟨q, hq'⟩
      named_dir_parent_agrees := fun d' n c q h1 hq => by
        have hq' := (hDirP_iff c q).mp hq
        rcases hEntry_cases d' n c h1 with ⟨_, _, hc1⟩ | hold1
        · rw [hc1] at hq'; exact absurd hq' (hNotDir q)
        · exact hwf.named_dir_parent_agrees d' n c q hold1 hq'
      dir_parent_exists := fun c q hq =>
        hSome q (hwf.dir_parent_exists c q ((hDirP_iff c (some q)).mp hq))
      dir_acyclic := by
        rcases hwf.dir_acyclic with ⟨depth, hdep⟩
        exact ⟨depth, fun c q hne hq => hdep c q hne ((hDirP_iff c (some q)).mp hq)⟩
      ofds_wf := fun oid ofd h =>
        let ⟨hl, hs⟩ := hwf.ofds_wf oid ofd h; ⟨hl, hSome ofd.ino hs⟩
      procs_wf := fun pid proc h =>
        let ⟨⟨q, hq⟩, hfd⟩ := hwf.procs_wf pid proc h
        ⟨⟨q, (hDirP_iff proc.cwd q).mpr hq⟩, hfd⟩
      locks_wf := fun entry he => hSome entry.1 (hwf.locks_wf entry he)
      locks_consistent := hwf.locks_consistent }

theorem get_nextIno_none {s : FSState} (hwf : s.WF) : s.inodes.get s.nextIno = none := by
  cases h : s.inodes.get s.nextIno with
  | none => rfl
  | some n => exact absurd (hwf.inodes_wf s.nextIno n h).2.2 (Nat.lt_irrefl _)

/-- Allocating a brand-new inode (file, symlink, or directory with `parent = some d`)
at `s.nextIno` and linking it into existing directory `d` under `name` preserves `WF`. -/
theorem createInodeInDir_wf {s : FSState} (hwf : s.WF) {d : InodeId}
    {m : UInt32} {u : Uid} {g : Gid} {p : Option InodeId} {es : AssocMap String InodeId}
    {at_ mt_ ct_ : Timestamp} {xa : AssocMap String (List UInt8)}
    {name : String} (node : Inode) (mt' ct' : Timestamp)
    (hd : s.inodes.get d = some ⟨.dir, m, u, g, .dir p es, at_, mt_, ct_, xa⟩)
    (hvalid : isValidComponent name = true)
    (hkm : node.kindMatchesData)
    (hts : node.timestampsValid)
    (hmt : mt'.valid) (hct : ct'.valid)
    (hparent : ∀ q, node.kind = .dir →
      (∃ m' u' g' es' a' m'' c' x', node = ⟨.dir, m', u', g', .dir q es', a', m'', c', x'⟩) → q = some d)
    (hempty : ∀ m' u' g' q es' a' m'' c' x',
      node = ⟨.dir, m', u', g', .dir q es', a', m'', c', x'⟩ → es' = []) :
    ({ s with
        inodes  := (s.inodes.set s.nextIno node).set d
                     ⟨.dir, m, u, g, .dir p (es.set name s.nextIno), at_, mt', ct', xa⟩
        nextIno := s.nextIno + 1 }).WF := by
  have hd_lt : d < s.nextIno := (hwf.inodes_wf d _ hd).2.2
  have hat : at_.valid := (hwf.inodes_wf d _ hd).2.1.1
  have hd_ne : d ≠ s.nextIno := Nat.ne_of_lt hd_lt
  have hr_ne : rootIno ≠ s.nextIno := by
    rcases hwf.root_exists with ⟨_, _, _, _, _, _, _, _, hr⟩
    exact Nat.ne_of_lt (hwf.inodes_wf rootIno _ hr).2.2
  have hNone : s.inodes.get s.nextIno = none := get_nextIno_none hwf
  let dUpd : Inode := ⟨.dir, m, u, g, .dir p (es.set name s.nextIno), at_, mt', ct', xa⟩
  let s' : FSState :=
    { s with
        inodes  := (s.inodes.set s.nextIno node).set d dUpd
        nextIno := s.nextIno + 1 }
  have hEntry_cases : ∀ d' n c, s'.HasDirEntry d' n c →
      (d' = d ∧ n = name ∧ c = s.nextIno) ∨ s.HasDirEntry d' n c := by
    rintro d' n c ⟨m', u', g', p', es', a', m'', c', x', hget, he⟩
    simp only [s', AssocMap.get_set_cases] at hget
    by_cases h1 : d' = d
    · subst h1
      simp only [↓reduceIte, Option.some.injEq, dUpd, Inode.mk.injEq, InodeData.dir.injEq] at hget
      rcases hget with ⟨_, _, _, _, ⟨_, rfl⟩, _, _, _, _⟩
      simp only [AssocMap.get_set_cases] at he
      split at he
      · rename_i hn; subst hn; simp only [Option.some.injEq] at he; subst he
        left; exact ⟨rfl, rfl, rfl⟩
      · right; exact ⟨m, u, g, p, es, at_, mt_, ct_, xa, hd, he⟩
    · simp only [h1, ↓reduceIte] at hget
      by_cases h2 : d' = s.nextIno
      · subst h2
        simp only [↓reduceIte, Option.some.injEq] at hget
        have hes := hempty m' u' g' p' es' a' m'' c' x' hget
        subst hes; cases he
      · simp only [h2, ↓reduceIte] at hget
        right; exact ⟨m', u', g', p', es', a', m'', c', x', hget, he⟩
  have hDirP_cases : ∀ i q, s'.IsDirWithParent i q →
      (i = s.nextIno ∧ q = some d) ∨ (i ≠ s.nextIno ∧ s.IsDirWithParent i q) := by
    rintro i q ⟨m', u', g', es', a', m'', c', x', hi⟩
    simp only [s', AssocMap.get_set_cases] at hi
    by_cases h1 : i = d
    · subst h1
      simp only [↓reduceIte, Option.some.injEq, dUpd, Inode.mk.injEq, InodeData.dir.injEq] at hi
      rcases hi with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
      right; exact ⟨hd_ne, m, u, g, es, at_, mt_, ct_, xa, hd⟩
    · simp only [h1, ↓reduceIte] at hi
      by_cases h2 : i = s.nextIno
      · subst h2
        simp only [↓reduceIte, Option.some.injEq] at hi
        have hkind : node.kind = .dir := by rw [hi]
        have hq := hparent q hkind ⟨m', u', g', es', a', m'', c', x', hi⟩
        left; exact ⟨rfl, hq⟩
      · simp only [h2, ↓reduceIte] at hi
        right; exact ⟨h2, m', u', g', es', a', m'', c', x', hi⟩
  have hSome : ∀ i, (s.inodes.get i).isSome = true → (s'.inodes.get i).isSome = true := by
    intro i hi
    simp only [s', AssocMap.get_set_cases]
    split <;> first | rfl | (split <;> first | rfl | exact hi)
  have hNoOldEntryToFresh : ∀ d' n, ¬ s.HasDirEntry d' n s.nextIno := by
    intro d' n he
    have hs := (hwf.entries_wf d' n s.nextIno he).2
    rw [hNone] at hs; cases hs
  exact
    { clock_valid := hwf.clock_valid
      root_exists := by
        rcases hwf.root_exists with ⟨mr, ur, gr, esr, a', m'', c', x', hr⟩
        by_cases heq : rootIno = d
        · subst heq; rw [hd] at hr
          simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hr
          rcases hr with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
          exact ⟨m, u, g, es.set name s.nextIno, at_, mt', ct', xa, by simp⟩
        · exact ⟨mr, ur, gr, esr, a', m'', c', x', by simp [AssocMap.get_set_cases, heq, hr_ne, hr]⟩
      inodes_wf := by
        intro i n hi
        simp only [AssocMap.get_set_cases] at hi
        split at hi
        · rename_i heq; subst heq; simp only [Option.some.injEq] at hi; subst hi
          exact ⟨trivial, ⟨hat, hmt, hct⟩, Nat.lt_trans hd_lt (Nat.lt_succ_self _)⟩
        · split at hi
          · rename_i heq; subst heq; simp only [Option.some.injEq] at hi; subst hi
            exact ⟨hkm, hts, Nat.lt_succ_self _⟩
          · rcases hwf.inodes_wf i n hi with ⟨hk, htv, hl⟩
            exact ⟨hk, htv, Nat.lt_trans hl (Nat.lt_succ_self _)⟩
      entries_wf := fun d' n c he => by
        rcases hEntry_cases d' n c he with ⟨_, hn', hc'⟩ | hold
        · rw [hn', hc']; exact ⟨hvalid, by simp [AssocMap.get_set_cases, hd_ne.symm]⟩
        · rcases hwf.entries_wf d' n c hold with ⟨hv, hs⟩; exact ⟨hv, hSome c hs⟩
      dir_single_parent := fun d₁ n₁ d₂ n₂ c h1 h2 ⟨q, hq⟩ => by
        rcases hEntry_cases d₁ n₁ c h1 with ⟨hd1, hn1, hc1⟩ | hold1
        · rcases hEntry_cases d₂ n₂ c h2 with ⟨hd2, hn2, _⟩ | hold2
          · exact ⟨hd1.trans hd2.symm, hn1.trans hn2.symm⟩
          · rw [hc1] at hold2; exact absurd hold2 (hNoOldEntryToFresh d₂ n₂)
        · rcases hEntry_cases d₂ n₂ c h2 with ⟨_, _, hc2⟩ | hold2
          · rw [hc2] at hold1; exact absurd hold1 (hNoOldEntryToFresh d₁ n₁)
          · rcases hDirP_cases c q hq with ⟨hc_eq, _⟩ | ⟨_, hq'⟩
            · rw [hc_eq] at hold1; exact absurd hold1 (hNoOldEntryToFresh d₁ n₁)
            · exact hwf.dir_single_parent d₁ n₁ d₂ n₂ c hold1 hold2 ⟨q, hq'⟩
      named_dir_parent_agrees := fun d' n c q h1 hq => by
        rcases hDirP_cases c q hq with ⟨hc_eq, hq_eq⟩ | ⟨hne, hq'⟩
        · rw [hc_eq] at h1; rw [hq_eq]
          rcases hEntry_cases d' n s.nextIno h1 with ⟨hd', _, _⟩ | hold1
          · exact congrArg some hd'.symm
          · exact absurd hold1 (hNoOldEntryToFresh d' n)
        · rcases hEntry_cases d' n c h1 with ⟨_, _, hc_eq⟩ | hold1
          · exact absurd hc_eq hne
          · exact hwf.named_dir_parent_agrees d' n c q hold1 hq'
      dir_parent_exists := fun c q hq => by
        rcases hDirP_cases c (some q) hq with ⟨_, hqd⟩ | ⟨_, hq'⟩
        · simp only [Option.some.injEq] at hqd
          rw [hqd]; exact hSome d (by simp [hd])
        · exact hSome q (hwf.dir_parent_exists c q hq')
      dir_acyclic := by
        rcases hwf.dir_acyclic with ⟨depth, hdep⟩
        refine ⟨fun i => if i = s.nextIno then depth d + 1 else depth i, ?_⟩
        intro c q hne hq
        rcases hDirP_cases c (some q) hq with ⟨hc_eq, hqd⟩ | ⟨hc_ne, hq'⟩
        · simp only [Option.some.injEq] at hqd
          rw [hc_eq, hqd]
          simp only [hd_ne, ↓reduceIte]
          exact Nat.lt_succ_self (depth d)
        · have hq_some := hwf.dir_parent_exists c q hq'
          have hq_ne : q ≠ s.nextIno := by
            intro heq; subst heq; rw [hNone] at hq_some; cases hq_some
          simp only [hq_ne, hc_ne, ↓reduceIte]
          exact hdep c q hne hq'
      ofds_wf := fun oid ofd h =>
        let ⟨hl, hs⟩ := hwf.ofds_wf oid ofd h; ⟨hl, hSome ofd.ino hs⟩
      procs_wf := fun pid proc h =>
        let ⟨⟨q, m', u', g', es', a', m'', c', x', hcwd⟩, hfd⟩ := hwf.procs_wf pid proc h
        ⟨by
          by_cases heq : proc.cwd = d
          · rw [heq] at hcwd ⊢; rw [hd] at hcwd
            simp only [Option.some.injEq, Inode.mk.injEq, InodeData.dir.injEq] at hcwd
            rcases hcwd with ⟨_, _, _, _, ⟨rfl, _⟩, _, _, _, _⟩
            exact ⟨p, m, u, g, es.set name s.nextIno, at_, mt', ct', xa, by simp⟩
          · have hne : proc.cwd ≠ s.nextIno :=
              Nat.ne_of_lt (hwf.inodes_wf proc.cwd _ hcwd).2.2
            exact ⟨q, m', u', g', es', a', m'', c', x', by simp [AssocMap.get_set_cases, heq, hne, hcwd]⟩,
         hfd⟩
      locks_wf := fun entry he => hSome entry.1 (hwf.locks_wf entry he)
      locks_consistent := hwf.locks_consistent }

/-- Allocating a fresh per-process file descriptor at `slot` for a live `oid` preserves `WF`. -/
theorem allocFd_wf {s : FSState} (hwf : s.WF) {pid : Pid} {proc : ProcState}
    {oid : OpenFileId} {slot : Fd} (cloexec : Bool)
    (hproc : s.procs.get pid = some proc)
    (hoid : (s.openFiles.get oid).isSome = true) :
    ({ s.setProc pid { proc with fds := proc.fds.set slot ⟨oid, cloexec⟩ } with
        nextFd := max s.nextFd (slot + 1) }).WF where
  clock_valid := hwf.clock_valid
  root_exists := hwf.root_exists
  inodes_wf := hwf.inodes_wf
  entries_wf := hwf.entries_wf
  dir_single_parent := hwf.dir_single_parent
  named_dir_parent_agrees := hwf.named_dir_parent_agrees
  dir_parent_exists := hwf.dir_parent_exists
  dir_acyclic := hwf.dir_acyclic
  ofds_wf := hwf.ofds_wf
  procs_wf := by
    intro pid' proc' h
    simp only [setProc, AssocMap.get_set_cases] at h
    rcases hwf.procs_wf pid proc hproc with ⟨hcwd_p, hfds_p⟩
    split at h
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨hcwd_p, fun fd fe hf => ?_⟩
      simp only [AssocMap.get_set_cases] at hf
      split at hf
      · rename_i heq; subst heq; simp only [Option.some.injEq] at hf; subst hf
        exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _), hoid⟩
      · rcases hfds_p fd fe hf with ⟨hl, hs⟩
        exact ⟨Nat.lt_of_lt_of_le hl (Nat.le_max_left _ _), hs⟩
    · rcases hwf.procs_wf pid' proc' h with ⟨hcwd', hfds'⟩
      refine ⟨hcwd', fun fd fe hf => ?_⟩
      rcases hfds' fd fe hf with ⟨hl, hs⟩
      exact ⟨Nat.lt_of_lt_of_le hl (Nat.le_max_left _ _), hs⟩
  locks_wf := hwf.locks_wf
  locks_consistent := hwf.locks_consistent

end FSState

end BashLean.PosixFS
