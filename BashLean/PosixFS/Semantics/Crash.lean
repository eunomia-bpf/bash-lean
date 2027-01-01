-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Ops

/-!
# POSIX Durability and Crash-Recovery Semantics

Represents volatile (`live`) vs durable (`durable`) filesystem state with real
directory-vs-inode durability semantics:
- `flushFileInode`: flushes a single regular `.file` inode (bytes + metadata) to
  `durable` without updating its parent directory entries — showing why POSIX
  requires `fsync(parent_dir_fd)` after `creat`/`rename`/`unlink`.
- `flushDir`: flushes a directory inode and its non-directory entries (or falls
  back to a full metadata-journal commit when directory hierarchy pointers change
  such as creating a subdirectory or cross-directory directory rename).
- `osyncWriteBarrier`: represents `O_SYNC`/`O_DSYNC` writes flushing the target file
  inode on every successful write.
- `syncAll`: flushes the entire live filesystem tree (resetting volatile tables).
- `crash`: drops volatile state, recovering `live` from `durable`.

Proves `CrashState.init_wf`, `CrashState.recover_wf`, `flushFileInode_wf`,
`flushDir_wf`, `fsync_persists_inode_across_crash`, and `syncAll_persists_inodes`.
`CrashStep_preserves_wf` and concrete witness theorems (`fsync_file_without_parent_dir_can_vanish`,
`fsync_dir_persists_created_entry_across_crash`, `osync_write_persists_inode_across_crash`)
live in `BashLean/PosixFS/Proofs/CrashProofs.lean` so `Crash.lean` stays free of proof-layer cycles.
-/

namespace BashLean.PosixFS

structure CrashState where
  live    : FSState
  durable : FSState
  deriving DecidableEq, Repr

namespace CrashState

/-- Strong crash-state invariant: both `live` and `durable` are well-formed,
    and `durable` contains no volatile open file descriptions or advisory locks. -/
def WF (cs : CrashState) : Prop :=
  cs.live.WF ∧ cs.durable.WF ∧ cs.durable.openFiles = [] ∧ cs.durable.locks = []

def init : CrashState :=
  { live := FSState.init, durable := FSState.init }

/-- Post-boot recovery state: preserves durable inodes, drops all volatile fds/locks/procs. -/
def recover (d : FSState) : FSState :=
  { inodes    := d.inodes
    openFiles := []
    procs     := [(1, ⟨0, 0, 0x0012, FSState.rootIno, [], []⟩)]
    locks     := []
    nextIno   := d.nextIno
    nextOfd   := 1
    nextFd    := 3
    clock     := d.clock }

theorem recover_wf {d : FSState} (hd : d.WF) : (recover d).WF where
  clock_valid := hd.clock_valid
  root_exists := hd.root_exists
  inodes_wf := hd.inodes_wf
  entries_wf := hd.entries_wf
  dir_single_parent := hd.dir_single_parent
  named_dir_parent_agrees := hd.named_dir_parent_agrees
  dir_parent_exists := hd.dir_parent_exists
  dir_acyclic := hd.dir_acyclic
  ofds_wf := by intro _ _ h; cases h
  procs_wf := by
    intro pid proc h
    simp only [recover, AssocMap.get] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      rcases hd.root_exists with ⟨m, u, g, es, a, mt, c, xa, hr⟩
      exact ⟨⟨some FSState.rootIno, m, u, g, es, a, mt, c, xa, hr⟩, by intro _ _ hf; cases hf⟩
    · cases h
  locks_wf := by intro _ h; cases h
  locks_consistent := by intro _ h; cases h

theorem init_wf : init.WF :=
  ⟨FSState.init_wf, FSState.init_wf, rfl, rfl⟩

/-- Flush a single regular `.file` inode from `live` into `durable` (representing
    `fsync`/`fdatasync` on a file fd). Does not touch parent directory entries. -/
def flushFileInode (cs : CrashState) (ino : InodeId) : CrashState :=
  match cs.live.inodes.get ino with
  | none => cs
  | some node =>
    let durableOk :=
      match cs.durable.inodes.get ino with
      | some old => old.kind == ObjKind.file
      | none     => true
    if node.kind == ObjKind.file && durableOk then
      { cs with
          durable :=
            { cs.durable with
                inodes  := cs.durable.inodes.set ino node
                nextIno := max cs.durable.nextIno cs.live.nextIno
                clock   := cs.live.clock } }
    else cs

/-- Helper predicate: every entry `(name, c)` in `les` is valid, and either `c` is a
    non-directory inode in `live` (and not a directory in `durable`), or `(name, c)` is
    already a directory entry in `des` pointing to a directory inode in `durable`. -/
def localFlushEntriesOk (liveInodes durableInodes : AssocMap InodeId Inode)
    (des : AssocMap String InodeId) (les : AssocMap String InodeId) : Bool :=
  les.all fun (name, c) =>
    isValidComponent name &&
    match liveInodes.get c with
    | some cn =>
      if cn.kind != ObjKind.dir then
        match durableInodes.get c with
        | some dn => dn.kind != ObjKind.dir
        | none    => true
      else
        match des.get name, durableInodes.get c with
        | some dc, some dn => dc == c && dn.kind == ObjKind.dir
        | _, _ => false
    | none => false

/-- Insert non-directory entries referenced by `les` from `liveInodes` into `acc`,
    never overwriting any directory inode in `acc`. -/
def flushNonDirEntries (liveInodes : AssocMap InodeId Inode)
    (acc : AssocMap InodeId Inode) : List (String × InodeId) → AssocMap InodeId Inode
  | [] => acc
  | (_, c) :: rest =>
    let acc' :=
      match liveInodes.get c with
      | some cn =>
        if cn.kind != ObjKind.dir then
          match acc.get c with
          | some dn => if dn.kind != ObjKind.dir then acc.set c cn else acc
          | none    => acc.set c cn
        else acc
      | none => acc
    flushNonDirEntries liveInodes acc' rest

/-- Guard selecting local single-directory flush vs full metadata-journal commit. -/
def canLocalFlushDir (cs : CrashState) (dirIno : InodeId) : Bool :=
  match cs.live.inodes.get dirIno, cs.durable.inodes.get dirIno with
  | some lnode, some dnode =>
    match lnode.data, dnode.data with
    | .dir lp les, .dir dp des =>
      lp == dp && localFlushEntriesOk cs.live.inodes cs.durable.inodes des les
    | _, _ => false
  | _, _ => false

/-- Flush a directory inode and its non-directory children from `live` into `durable`.
    When directory hierarchy pointers change (e.g. new subdirectory or cross-directory
    directory rename), falls back to a full metadata-journal commit (`recover cs.live`). -/
def flushDir (cs : CrashState) (dirIno : InodeId) : CrashState :=
  match cs.live.inodes.get dirIno, cs.durable.inodes.get dirIno with
  | some lnode, some dnode =>
    match lnode.data, dnode.data with
    | .dir lp les, .dir dp des =>
      if lp == dp && localFlushEntriesOk cs.live.inodes cs.durable.inodes des les then
        let inodes' := (flushNonDirEntries cs.live.inodes cs.durable.inodes les).set dirIno lnode
        { cs with
            durable :=
              { cs.durable with
                  inodes  := inodes'
                  nextIno := max cs.durable.nextIno cs.live.nextIno
                  clock   := cs.live.clock } }
      else
        { cs with durable := recover cs.live }
    | _, _ => { cs with durable := recover cs.live }
  | _, _ => { cs with durable := recover cs.live }

/-! ## Helper Lemmas for `flushFileInode_wf` and `flushDir_wf` -/

private theorem flushNonDirEntries_dir_get {liveInodes : AssocMap InodeId Inode} :
    ∀ (es : List (String × InodeId)) (acc : AssocMap InodeId Inode) (i : InodeId) (n : Inode),
      n.kind = .dir → (acc.get i = some n ↔ (flushNonDirEntries liveInodes acc es).get i = some n)
  | [], _, _, _, _ => Iff.rfl
  | (_, c) :: rest, acc, i, n, hdir => by
    simp only [flushNonDirEntries]
    have hstep :
        acc.get i = some n ↔
          (match liveInodes.get c with
           | some cn =>
             if cn.kind != ObjKind.dir then
               match acc.get c with
               | some dn => if dn.kind != ObjKind.dir then acc.set c cn else acc
               | none    => acc.set c cn
             else acc
           | none => acc).get i = some n := by
      cases hlc : liveInodes.get c with
      | none => exact Iff.rfl
      | some cn =>
        by_cases hcn : (cn.kind != ObjKind.dir) = true
        · simp only [hcn, ↓reduceIte]
          cases hdn : acc.get c with
          | none =>
            by_cases hic : i = c
            · subst hic
              simp only [AssocMap.get_set_eq, hdn]
              constructor
              · intro h; cases h
              · intro h; simp only [Option.some.injEq] at h; subst h
                simp [hdir] at hcn
            · simp [AssocMap.get_set_ne _ _ hic]
          | some dn =>
            by_cases hdnk : (dn.kind != ObjKind.dir) = true
            · simp only [hdnk, ↓reduceIte]
              by_cases hic : i = c
              · subst hic
                simp only [AssocMap.get_set_eq, hdn]
                constructor
                · intro h; simp only [Option.some.injEq] at h; subst h
                  simp [hdir] at hdnk
                · intro h; simp only [Option.some.injEq] at h; subst h
                  simp [hdir] at hcn
              · simp [AssocMap.get_set_ne _ _ hic]
            · simp only [hdnk, Bool.false_eq_true, ↓reduceIte]
        · simp only [hcn, Bool.false_eq_true, ↓reduceIte]
    exact hstep.trans (flushNonDirEntries_dir_get rest _ i n hdir)

private theorem flushNonDirEntries_inodes_wf {liveInodes : AssocMap InodeId Inode}
    {nextIno : Nat}
    (hlive : ∀ i node, liveInodes.get i = some node → node.kindMatchesData ∧ node.timestampsValid ∧ i < nextIno) :
    ∀ (es : List (String × InodeId)) (acc : AssocMap InodeId Inode),
      (∀ i node, acc.get i = some node → node.kindMatchesData ∧ node.timestampsValid ∧ i < nextIno) →
      ∀ i node, (flushNonDirEntries liveInodes acc es).get i = some node →
        node.kindMatchesData ∧ node.timestampsValid ∧ i < nextIno
  | [], _, hacc => hacc
  | (_, c) :: rest, acc, hacc => by
    simp only [flushNonDirEntries]
    apply flushNonDirEntries_inodes_wf hlive rest
    intro i node hget
    cases hlc : liveInodes.get c with
    | none => rw [hlc] at hget; exact hacc i node hget
    | some cn =>
      rw [hlc] at hget
      by_cases hcn : (cn.kind != ObjKind.dir) = true
      · simp only [hcn, ↓reduceIte] at hget
        cases hdn : acc.get c with
        | none =>
          rw [hdn] at hget
          by_cases hic : i = c
          · subst hic; rw [AssocMap.get_set_eq] at hget
            simp only [Option.some.injEq] at hget; subst hget
            exact hlive i cn hlc
          · rw [AssocMap.get_set_ne _ _ hic] at hget
            exact hacc i node hget
        | some dn =>
          rw [hdn] at hget
          by_cases hdnk : (dn.kind != ObjKind.dir) = true
          · simp only [hdnk, ↓reduceIte] at hget
            by_cases hic : i = c
            · subst hic; rw [AssocMap.get_set_eq] at hget
              simp only [Option.some.injEq] at hget; subst hget
              exact hlive i cn hlc
            · rw [AssocMap.get_set_ne _ _ hic] at hget
              exact hacc i node hget
          · simp only [hdnk, Bool.false_eq_true, ↓reduceIte] at hget
            exact hacc i node hget
      · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at hget
        exact hacc i node hget

private theorem flushNonDirEntries_isSome {liveInodes : AssocMap InodeId Inode} :
    ∀ (es : List (String × InodeId)) (acc : AssocMap InodeId Inode) (i : InodeId),
      (acc.get i).isSome = true → ((flushNonDirEntries liveInodes acc es).get i).isSome = true
  | [], _, _, h => h
  | (_, c) :: rest, acc, i, h => by
    simp only [flushNonDirEntries]
    apply flushNonDirEntries_isSome rest
    cases hlc : liveInodes.get c with
    | none => exact h
    | some cn =>
      by_cases hcn : (cn.kind != ObjKind.dir) = true
      · simp only [hcn, ↓reduceIte]
        cases hdn : acc.get c with
        | none =>
          by_cases hic : i = c
          · subst hic; simp [AssocMap.get_set_eq]
          · simpa [AssocMap.get_set_ne _ _ hic] using h
        | some dn =>
          by_cases hdnk : (dn.kind != ObjKind.dir) = true
          · simp only [hdnk, ↓reduceIte]
            by_cases hic : i = c
            · subst hic; simp [AssocMap.get_set_eq]
            · simpa [AssocMap.get_set_ne _ _ hic] using h
          · simpa [hdnk] using h
      · simpa [hcn] using h

private theorem flushNonDirEntries_mem_nonDir {liveInodes : AssocMap InodeId Inode}
    {name : String} {c : InodeId} {cn : Inode}
    (hlc : liveInodes.get c = some cn) (hcn : (cn.kind != ObjKind.dir) = true) :
    ∀ (es : List (String × InodeId)) (acc : AssocMap InodeId Inode),
      (name, c) ∈ es →
      (match acc.get c with | some dn => dn.kind != ObjKind.dir | none => true) = true →
      ((flushNonDirEntries liveInodes acc es).get c).isSome = true
  | [], _, hmem, _ => by cases hmem
  | (n', c') :: rest, acc, hmem, hacc => by
    simp only [flushNonDirEntries]
    by_cases hce : c' = c
    · subst hce
      apply flushNonDirEntries_isSome rest
      rw [hlc]
      simp only [hcn, ↓reduceIte]
      cases hdn : acc.get c' with
      | none => simp [AssocMap.get_set_eq]
      | some dn =>
        rw [hdn] at hacc
        simp only [hacc, ↓reduceIte, AssocMap.get_set_eq]
        rfl
    · rcases List.mem_cons.mp hmem with heq | htail
      · exact absurd (congrArg Prod.snd heq).symm hce
      · apply flushNonDirEntries_mem_nonDir hlc hcn rest _ htail
        cases hlc' : liveInodes.get c' with
        | none => exact hacc
        | some cn' =>
          by_cases hcn' : (cn'.kind != ObjKind.dir) = true
          · simp only [hcn', ↓reduceIte]
            cases hdn' : acc.get c' with
            | none => simpa [AssocMap.get_set_ne _ _ (Ne.symm hce)] using hacc
            | some dn' =>
              by_cases hdnk' : (dn'.kind != ObjKind.dir) = true
              · simp only [hdnk', ↓reduceIte]
                simpa [AssocMap.get_set_ne _ _ (Ne.symm hce)] using hacc
              · simpa [hdnk'] using hacc
          · simpa [hcn'] using hacc

theorem flushFileInode_wf {cs : CrashState} (hwf : cs.WF) (ino : InodeId) :
    (cs.flushFileInode ino).WF := by
  rcases hwf with ⟨hl, hd, hof, hlk⟩
  unfold flushFileInode
  cases hlive : cs.live.inodes.get ino with
  | none => exact ⟨hl, hd, hof, hlk⟩
  | some node =>
    dsimp only
    by_cases hcond : (node.kind == ObjKind.file &&
        match cs.durable.inodes.get ino with
        | some old => old.kind == ObjKind.file
        | none => true) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨hnk, hdurOk⟩
      have hnd := hl.inodes_wf ino node hlive
      have hdataFile : ∃ bs, node.data = .file bs := by
        have km := hnd.1
        unfold Inode.kindMatchesData at km
        rw [hnk] at km
        cases hdt : node.data <;> simp [hdt] at km
        exact ⟨_, rfl⟩
      rcases hdataFile with ⟨bs, hbs⟩
      have hnotDir_old : ∀ d, cs.durable.inodes.get ino = some d → d.kind ≠ .dir := by
        intro d hget hd_dir
        rw [hget] at hdurOk
        simp only [beq_iff_eq] at hdurOk
        rw [hdurOk] at hd_dir; cases hd_dir
      have hnot_root : ino ≠ FSState.rootIno := by
        intro hEq; subst hEq
        rcases hd.root_exists with ⟨m, u, g, es, a, mt, c, xa, hr⟩
        exact hnotDir_old _ hr rfl
      have hdir_eq : ∀ d p,
          ({ cs.durable with
              inodes := cs.durable.inodes.set ino node
              nextIno := max cs.durable.nextIno cs.live.nextIno
              clock := cs.live.clock } : FSState).IsDirWithParent d p ↔
          cs.durable.IsDirWithParent d p := by
        intro d p
        constructor
        · rintro ⟨m, u, g, es, a, mt, c, xa, hg⟩
          by_cases he : d = ino
          · subst he; rw [AssocMap.get_set_eq] at hg
            simp only [Option.some.injEq] at hg
            have : node.data = .dir p es := congrArg Inode.data hg
            rw [hbs] at this; cases this
          · rw [AssocMap.get_set_ne _ _ he] at hg
            exact ⟨m, u, g, es, a, mt, c, xa, hg⟩
        · rintro ⟨m, u, g, es, a, mt, c, xa, hg⟩
          by_cases he : d = ino
          · subst he; exact absurd rfl (hnotDir_old _ hg)
          · exact ⟨m, u, g, es, a, mt, c, xa, by rw [AssocMap.get_set_ne _ _ he]; exact hg⟩
      have hent_eq : ∀ d name child,
          ({ cs.durable with
              inodes := cs.durable.inodes.set ino node
              nextIno := max cs.durable.nextIno cs.live.nextIno
              clock := cs.live.clock } : FSState).HasDirEntry d name child ↔
          cs.durable.HasDirEntry d name child := by
        intro d name child
        constructor
        · rintro ⟨m, u, g, p, es, a, mt, c, xa, hg, hmem⟩
          by_cases he : d = ino
          · subst he; rw [AssocMap.get_set_eq] at hg
            simp only [Option.some.injEq] at hg
            have : node.data = .dir p es := congrArg Inode.data hg
            rw [hbs] at this; cases this
          · rw [AssocMap.get_set_ne _ _ he] at hg
            exact ⟨m, u, g, p, es, a, mt, c, xa, hg, hmem⟩
        · rintro ⟨m, u, g, p, es, a, mt, c, xa, hg, hmem⟩
          by_cases he : d = ino
          · subst he; exact absurd rfl (hnotDir_old _ hg)
          · exact ⟨m, u, g, p, es, a, mt, c, xa, by rw [AssocMap.get_set_ne _ _ he]; exact hg, hmem⟩
      refine ⟨hl, ?_, hof, hlk⟩
      refine
        { clock_valid := hl.clock_valid
          root_exists := by
            rcases hd.root_exists with ⟨m, u, g, es, a, mt, c, xa, hr⟩
            exact ⟨m, u, g, es, a, mt, c, xa, by rw [AssocMap.get_set_ne _ _ (Ne.symm hnot_root)]; exact hr⟩
          inodes_wf := by
            intro i n hg
            by_cases he : i = ino
            · subst he; rw [AssocMap.get_set_eq] at hg
              simp only [Option.some.injEq] at hg; subst hg
              exact ⟨hnd.1, hnd.2.1, Nat.lt_of_lt_of_le hnd.2.2 (Nat.le_max_right _ _)⟩
            · rw [AssocMap.get_set_ne _ _ he] at hg
              have hdn := hd.inodes_wf i n hg
              exact ⟨hdn.1, hdn.2.1, Nat.lt_of_lt_of_le hdn.2.2 (Nat.le_max_left _ _)⟩
          entries_wf := by
            intro d name child hent
            have hdent := (hent_eq d name child).mp hent
            rcases hd.entries_wf d name child hdent with ⟨hv, hs⟩
            refine ⟨hv, ?_⟩
            by_cases he : child = ino
            · subst he; simp [AssocMap.get_set_eq]
            · simpa [AssocMap.get_set_ne _ _ he] using hs
          dir_single_parent := fun d₁ n₁ d₂ n₂ c h1 h2 hp =>
            hd.dir_single_parent d₁ n₁ d₂ n₂ c
              ((hent_eq _ _ _).mp h1) ((hent_eq _ _ _).mp h2)
              (let ⟨p, hp'⟩ := hp; ⟨p, (hdir_eq _ _).mp hp'⟩)
          named_dir_parent_agrees := fun d name c p h1 h2 =>
            hd.named_dir_parent_agrees d name c p ((hent_eq _ _ _).mp h1) ((hdir_eq _ _).mp h2)
          dir_parent_exists := by
            intro c p hp
            have hs := hd.dir_parent_exists c p ((hdir_eq _ _).mp hp)
            by_cases he : p = ino
            · subst he; simp [AssocMap.get_set_eq]
            · simpa [AssocMap.get_set_ne _ _ he] using hs
          dir_acyclic := by
            rcases hd.dir_acyclic with ⟨depth, hdep⟩
            exact ⟨depth, fun c p hne hp => hdep c p hne ((hdir_eq _ _).mp hp)⟩
          ofds_wf := by intro _ _ hg; simp [hof, AssocMap.get] at hg
          procs_wf := by
            intro pid proc hg
            rcases hd.procs_wf pid proc hg with ⟨⟨p, hp⟩, hfds⟩
            exact ⟨⟨p, (hdir_eq _ _).mpr hp⟩, fun fd fe hf => by have := (hfds fd fe hf).2; simp [hof, AssocMap.get] at this⟩
          locks_wf := by intro _ hg; simp [hlk] at hg
          locks_consistent := by intro _ hg; simp [hlk] at hg }
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hl, hd, hof, hlk⟩

theorem flushDir_wf {cs : CrashState} (hwf : cs.WF) (dirIno : InodeId) :
    (cs.flushDir dirIno).WF := by
  rcases hwf with ⟨hl, hd, hof, hlk⟩
  have hrec : ({ cs with durable := recover cs.live } : CrashState).WF :=
    ⟨hl, recover_wf hl, rfl, rfl⟩
  unfold flushDir
  split
  · rename_i lnode dnode hlive hdur
    split
    · rename_i lp les dp des hld hdd
      by_cases hcond : (lp == dp && localFlushEntriesOk cs.live.inodes cs.durable.inodes des les) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hlp, hloc⟩
        subst hlp
        let acc := flushNonDirEntries cs.live.inodes cs.durable.inodes les
        let inodes' := acc.set dirIno lnode
        have hdir_get_eq : ∀ i (n : Inode), n.kind = .dir →
            (cs.durable.inodes.get i = some n ↔ acc.get i = some n) :=
          fun i n hk => flushNonDirEntries_dir_get les cs.durable.inodes i n hk
        have hdir_eq : ∀ d p,
            ({ cs.durable with
                inodes := inodes'
                nextIno := max cs.durable.nextIno cs.live.nextIno
                clock := cs.live.clock } : FSState).IsDirWithParent d p ↔
            cs.durable.IsDirWithParent d p := by
          intro d p
          constructor
          · rintro ⟨m, u, g, es, a, mt, c, xa, hg⟩
            by_cases he : d = dirIno
            · subst he
              change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set d lnode).get d = _ at hg
              rw [AssocMap.get_set_eq] at hg
              simp only [Option.some.injEq] at hg
              have hd_eq : lnode.data = .dir p es := congrArg Inode.data hg
              rw [hld] at hd_eq; simp only [InodeData.dir.injEq] at hd_eq
              rcases hd_eq with ⟨rfl, _⟩
              have hdn_k : dnode.kind = .dir := by
                have km := (hd.inodes_wf d dnode hdur).1
                unfold Inode.kindMatchesData at km
                cases hk : dnode.kind <;> simp [hk, hdd] at km; rfl
              refine ⟨dnode.mode, dnode.uid, dnode.gid, des, dnode.atime, dnode.mtime, dnode.ctime, dnode.xattrs, ?_⟩
              have : dnode = ⟨.dir, dnode.mode, dnode.uid, dnode.gid, .dir lp des, dnode.atime, dnode.mtime, dnode.ctime, dnode.xattrs⟩ := by
                cases dnode; simp_all
              rw [← this]; exact hdur
            · change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set dirIno lnode).get d = _ at hg
              rw [AssocMap.get_set_ne _ _ he] at hg
              exact ⟨m, u, g, es, a, mt, c, xa, (hdir_get_eq d _ rfl).mpr hg⟩
          · rintro ⟨m, u, g, es, a, mt, c, xa, hg⟩
            by_cases he : d = dirIno
            · subst he
              rw [hdur] at hg; simp only [Option.some.injEq] at hg
              have hd_eq : dnode.data = .dir p es := congrArg Inode.data hg
              rw [hdd] at hd_eq; simp only [InodeData.dir.injEq] at hd_eq
              rcases hd_eq with ⟨rfl, _⟩
              have hln_k : lnode.kind = .dir := by
                have km := (hl.inodes_wf d lnode hlive).1
                unfold Inode.kindMatchesData at km
                cases hk : lnode.kind <;> simp [hk, hld] at km; rfl
              refine ⟨lnode.mode, lnode.uid, lnode.gid, les, lnode.atime, lnode.mtime, lnode.ctime, lnode.xattrs, ?_⟩
              change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set d lnode).get d = _
              rw [AssocMap.get_set_eq]
              have : lnode = ⟨.dir, lnode.mode, lnode.uid, lnode.gid, .dir lp les, lnode.atime, lnode.mtime, lnode.ctime, lnode.xattrs⟩ := by
                cases lnode; simp_all
              rw [this]
            · refine ⟨m, u, g, es, a, mt, c, xa, ?_⟩
              change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set dirIno lnode).get d = _
              rw [AssocMap.get_set_ne _ _ he]
              exact (hdir_get_eq d _ rfl).mp hg
        have hloc_mem : ∀ name c, les.get name = some c →
            isValidComponent name = true ∧
            (match cs.live.inodes.get c with
             | some cn =>
               if cn.kind != ObjKind.dir then
                 match cs.durable.inodes.get c with
                 | some dn => dn.kind != ObjKind.dir
                 | none => true
               else
                 match des.get name, cs.durable.inodes.get c with
                 | some dc, some dn => dc == c && dn.kind == ObjKind.dir
                 | _, _ => false
             | none => false) = true := by
          intro name c hg
          have hmem := AssocMap.mem_of_get_some hg
          have hall := List.all_eq_true.mp hloc (name, c) hmem
          simpa [Bool.and_eq_true] using hall
        have hent_dir : ∀ d name c,
            ({ cs.durable with
                inodes := inodes'
                nextIno := max cs.durable.nextIno cs.live.nextIno
                clock := cs.live.clock } : FSState).HasDirEntry d name c →
            (∃ p, cs.durable.IsDirWithParent c p) →
            cs.durable.HasDirEntry d name c := by
          intro d name c ⟨m, u, g, p, es, a, mt, ct, xa, hg, hmem⟩ ⟨cp, hcp⟩
          by_cases he : d = dirIno
          · subst he
            change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set d lnode).get d = _ at hg
            rw [AssocMap.get_set_eq] at hg
            simp only [Option.some.injEq] at hg
            have hd_eq : lnode.data = .dir p es := congrArg Inode.data hg
            rw [hld] at hd_eq; simp only [InodeData.dir.injEq] at hd_eq
            rcases hd_eq with ⟨_, rfl⟩
            rcases hloc_mem name c hmem with ⟨_, hcok⟩
            rcases hcp with ⟨cm, cu, cg, ces, ca, cmt, cct, cxa, hcg⟩
            cases hlc : cs.live.inodes.get c with
            | none => rw [hlc] at hcok; cases hcok
            | some cn =>
              rw [hlc] at hcok
              by_cases hcn : (cn.kind != ObjKind.dir) = true
              · simp only [hcn, ↓reduceIte, hcg] at hcok; cases hcok
              · simp only [hcn, Bool.false_eq_true, ↓reduceIte, hcg] at hcok
                cases hdes : des.get name with
                | none => rw [hdes] at hcok; cases hcok
                | some dc =>
                  rw [hdes] at hcok
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcok
                  rcases hcok with ⟨rfl, _⟩
                  have hdn_k : dnode.kind = .dir := by
                    have km := (hd.inodes_wf d dnode hdur).1
                    unfold Inode.kindMatchesData at km
                    cases hk : dnode.kind <;> simp [hk, hdd] at km; rfl
                  refine ⟨dnode.mode, dnode.uid, dnode.gid, lp, des, dnode.atime, dnode.mtime, dnode.ctime, dnode.xattrs, ?_, hdes⟩
                  have : dnode = ⟨.dir, dnode.mode, dnode.uid, dnode.gid, .dir lp des, dnode.atime, dnode.mtime, dnode.ctime, dnode.xattrs⟩ := by
                    cases dnode; simp_all
                  rw [← this]; exact hdur
          · change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set dirIno lnode).get d = _ at hg
            rw [AssocMap.get_set_ne _ _ he] at hg
            exact ⟨m, u, g, p, es, a, mt, ct, xa, (hdir_get_eq d _ rfl).mpr hg, hmem⟩
        have hnext_live : ∀ i n, cs.live.inodes.get i = some n →
            n.kindMatchesData ∧ n.timestampsValid ∧ i < max cs.durable.nextIno cs.live.nextIno := by
          intro i n h; have := hl.inodes_wf i n h
          exact ⟨this.1, this.2.1, Nat.lt_of_lt_of_le this.2.2 (Nat.le_max_right _ _)⟩
        have hnext_dur : ∀ i n, cs.durable.inodes.get i = some n →
            n.kindMatchesData ∧ n.timestampsValid ∧ i < max cs.durable.nextIno cs.live.nextIno := by
          intro i n h; have := hd.inodes_wf i n h
          exact ⟨this.1, this.2.1, Nat.lt_of_lt_of_le this.2.2 (Nat.le_max_left _ _)⟩
        refine ⟨hl, ?_, hof, hlk⟩
        refine
          { clock_valid := hl.clock_valid
            root_exists := by
              rcases hd.root_exists with ⟨m, u, g, es, a, mt, c, xa, hr⟩
              by_cases he : FSState.rootIno = dirIno
              · subst he
                rw [hdur] at hr; simp only [Option.some.injEq] at hr
                have hd_eq : dnode.data = .dir (some FSState.rootIno) es := congrArg Inode.data hr
                rw [hdd] at hd_eq; simp only [InodeData.dir.injEq] at hd_eq
                rcases hd_eq with ⟨rfl, _⟩
                have hln_k : lnode.kind = .dir := by
                  have km := (hl.inodes_wf FSState.rootIno lnode hlive).1
                  unfold Inode.kindMatchesData at km
                  cases hk : lnode.kind <;> simp [hk, hld] at km; rfl
                refine ⟨lnode.mode, lnode.uid, lnode.gid, les, lnode.atime, lnode.mtime, lnode.ctime, lnode.xattrs, ?_⟩
                change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set FSState.rootIno lnode).get FSState.rootIno = _
                rw [AssocMap.get_set_eq]
                have : lnode = ⟨.dir, lnode.mode, lnode.uid, lnode.gid, .dir (some FSState.rootIno) les, lnode.atime, lnode.mtime, lnode.ctime, lnode.xattrs⟩ := by
                  cases lnode; simp_all
                rw [this]
              · refine ⟨m, u, g, es, a, mt, c, xa, ?_⟩
                change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set dirIno lnode).get FSState.rootIno = _
                rw [AssocMap.get_set_ne _ _ he]
                exact (hdir_get_eq _ _ rfl).mp hr
            inodes_wf := by
              intro i n hg
              by_cases he : i = dirIno
              · subst he
                change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set i lnode).get i = some n at hg
                rw [AssocMap.get_set_eq] at hg
                simp only [Option.some.injEq] at hg; subst hg
                exact hnext_live i lnode hlive
              · change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set dirIno lnode).get i = some n at hg
                rw [AssocMap.get_set_ne _ _ he] at hg
                exact flushNonDirEntries_inodes_wf hnext_live les cs.durable.inodes hnext_dur i n hg
            entries_wf := by
              intro d name child ⟨m, u, g, p, es, a, mt, ct, xa, hg, hmem⟩
              by_cases he : d = dirIno
              · subst he
                change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set d lnode).get d = _ at hg
                rw [AssocMap.get_set_eq] at hg
                simp only [Option.some.injEq] at hg
                have hd_eq : lnode.data = .dir p es := congrArg Inode.data hg
                rw [hld] at hd_eq; simp only [InodeData.dir.injEq] at hd_eq
                rcases hd_eq with ⟨_, rfl⟩
                rcases hloc_mem name child hmem with ⟨hv, hcok⟩
                refine ⟨hv, ?_⟩
                cases hlc : cs.live.inodes.get child with
                | none => rw [hlc] at hcok; cases hcok
                | some cn =>
                  rw [hlc] at hcok
                  by_cases hcn : (cn.kind != ObjKind.dir) = true
                  · simp only [hcn, ↓reduceIte] at hcok
                    by_cases hc : child = d
                    · subst hc
                      change (((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set child lnode).get child).isSome = true
                      simp [AssocMap.get_set_eq]
                    · change (((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set d lnode).get child).isSome = true
                      rw [AssocMap.get_set_ne _ _ hc]
                      exact flushNonDirEntries_mem_nonDir hlc hcn les cs.durable.inodes
                        (AssocMap.mem_of_get_some hmem) hcok
                  · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at hcok
                    cases hdes : des.get name with
                    | none => rw [hdes] at hcok; cases hcok
                    | some dc =>
                      cases hcd : cs.durable.inodes.get child with
                      | none => rw [hdes, hcd] at hcok; cases hcok
                      | some dn =>
                        by_cases hc : child = d
                        · subst hc
                          change (((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set child lnode).get child).isSome = true
                          simp [AssocMap.get_set_eq]
                        · change (((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set d lnode).get child).isSome = true
                          rw [AssocMap.get_set_ne _ _ hc]
                          exact flushNonDirEntries_isSome les cs.durable.inodes child (by simp [hcd])
              · change ((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set dirIno lnode).get d = _ at hg
                rw [AssocMap.get_set_ne _ _ he] at hg
                have hdent : cs.durable.HasDirEntry d name child :=
                  ⟨m, u, g, p, es, a, mt, ct, xa, (hdir_get_eq d _ rfl).mpr hg, hmem⟩
                rcases hd.entries_wf d name child hdent with ⟨hv, hs⟩
                refine ⟨hv, ?_⟩
                by_cases hc : child = dirIno
                · subst hc
                  change (((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set child lnode).get child).isSome = true
                  simp [AssocMap.get_set_eq]
                · change (((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set dirIno lnode).get child).isSome = true
                  rw [AssocMap.get_set_ne _ _ hc]
                  exact flushNonDirEntries_isSome les cs.durable.inodes child hs
            dir_single_parent := by
              intro d₁ n₁ d₂ n₂ c h1 h2 hp
              have hdp : ∃ p, cs.durable.IsDirWithParent c p :=
                let ⟨p, hp'⟩ := hp; ⟨p, (hdir_eq _ _).mp hp'⟩
              exact hd.dir_single_parent d₁ n₁ d₂ n₂ c (hent_dir _ _ _ h1 hdp) (hent_dir _ _ _ h2 hdp) hdp
            named_dir_parent_agrees := by
              intro d name c p h1 h2
              have hp' := (hdir_eq _ _).mp h2
              exact hd.named_dir_parent_agrees d name c p (hent_dir _ _ _ h1 ⟨p, hp'⟩) hp'
            dir_parent_exists := by
              intro c p hp
              have hs := hd.dir_parent_exists c p ((hdir_eq _ _).mp hp)
              by_cases he : p = dirIno
              · subst he
                change (((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set p lnode).get p).isSome = true
                simp [AssocMap.get_set_eq]
              · change (((flushNonDirEntries cs.live.inodes cs.durable.inodes les).set dirIno lnode).get p).isSome = true
                rw [AssocMap.get_set_ne _ _ he]
                exact flushNonDirEntries_isSome les cs.durable.inodes p hs
            dir_acyclic := by
              rcases hd.dir_acyclic with ⟨depth, hdep⟩
              exact ⟨depth, fun c p hne hp => hdep c p hne ((hdir_eq _ _).mp hp)⟩
            ofds_wf := by intro _ _ hg; simp [hof, AssocMap.get] at hg
            procs_wf := by
              intro pid proc hg
              rcases hd.procs_wf pid proc hg with ⟨⟨p, hp⟩, hfds⟩
              exact ⟨⟨p, (hdir_eq _ _).mpr hp⟩,
                fun fd fe hf => by have := (hfds fd fe hf).2; simp [hof, AssocMap.get] at this⟩
            locks_wf := by intro _ hg; simp [hlk] at hg
            locks_consistent := by intro _ hg; simp [hlk] at hg }
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact hrec
    · exact hrec
  · exact hrec

end CrashState

/-- Crash-aware POSIX transition relation distinguishing volatile (`live`) and
    durable (`durable`) state, directory vs file `fsync`, `fdatasync`, and `O_SYNC`. -/
inductive CrashStep (prof : OsProfile) :
    CrashState → Pid → Option PosixOp → PosixResult → CrashState → Prop where
  | normal {cs : CrashState} {pid : Pid} {op : PosixOp} {res : PosixResult} {live' : FSState} :
      StepPosix prof cs.live pid op res live' →
      CrashStep prof cs pid (some op) res { cs with live := live' }

  | fsyncFileBarrier {cs : CrashState} {pid : Pid} {fd : Fd}
      {proc : ProcState} {fe : FdEntry} {ofd : OpenFileDesc} {node : Inode} :
      StepPosix prof cs.live pid (.fsync fd) .okUnit cs.live →
      cs.live.procs.get pid = some proc →
      proc.fds.get fd = some fe →
      cs.live.openFiles.get fe.ofd = some ofd →
      cs.live.inodes.get ofd.ino = some node →
      node.kind = .file →
      CrashStep prof cs pid (some (.fsync fd)) .okUnit (cs.flushFileInode ofd.ino)

  | fdatasyncBarrier {cs : CrashState} {pid : Pid} {fd : Fd}
      {proc : ProcState} {fe : FdEntry} {ofd : OpenFileDesc} {node : Inode} :
      StepPosix prof cs.live pid (.fdatasync fd) .okUnit cs.live →
      cs.live.procs.get pid = some proc →
      proc.fds.get fd = some fe →
      cs.live.openFiles.get fe.ofd = some ofd →
      cs.live.inodes.get ofd.ino = some node →
      node.kind = .file →
      CrashStep prof cs pid (some (.fdatasync fd)) .okUnit (cs.flushFileInode ofd.ino)

  | fsyncDirBarrier {cs : CrashState} {pid : Pid} {fd : Fd}
      {proc : ProcState} {fe : FdEntry} {ofd : OpenFileDesc} {node : Inode} :
      StepPosix prof cs.live pid (.fsync fd) .okUnit cs.live →
      cs.live.procs.get pid = some proc →
      proc.fds.get fd = some fe →
      cs.live.openFiles.get fe.ofd = some ofd →
      cs.live.inodes.get ofd.ino = some node →
      node.kind = .dir →
      CrashStep prof cs pid (some (.fsync fd)) .okUnit (cs.flushDir ofd.ino)

  | osyncWriteBarrier {cs : CrashState} {pid : Pid} {fd : Fd} {data : List UInt8}
      {n : Nat} {live' : FSState} {proc : ProcState} {fe : FdEntry} {ofd : OpenFileDesc} :
      StepPosix prof cs.live pid (.write fd data) (.okNat n) live' →
      cs.live.procs.get pid = some proc →
      proc.fds.get fd = some fe →
      cs.live.openFiles.get fe.ofd = some ofd →
      ofd.sync = true →
      CrashStep prof cs pid (some (.write fd data)) (.okNat n)
        { live := live', durable := ({ cs with live := live' }.flushFileInode ofd.ino).durable }

  | osyncPwriteBarrier {cs : CrashState} {pid : Pid} {fd : Fd} {off : Int} {data : List UInt8}
      {n : Nat} {live' : FSState} {proc : ProcState} {fe : FdEntry} {ofd : OpenFileDesc} :
      StepPosix prof cs.live pid (.pwrite fd off data) (.okNat n) live' →
      cs.live.procs.get pid = some proc →
      proc.fds.get fd = some fe →
      cs.live.openFiles.get fe.ofd = some ofd →
      ofd.sync = true →
      CrashStep prof cs pid (some (.pwrite fd off data)) (.okNat n)
        { live := live', durable := ({ cs with live := live' }.flushFileInode ofd.ino).durable }

  | syncAll {cs : CrashState} :
      CrashStep prof cs 0 none .okUnit { cs with durable := CrashState.recover cs.live }

  | crash {cs : CrashState} :
      CrashStep prof cs 0 none .okUnit
        { live := CrashState.recover cs.durable, durable := cs.durable }

/-- Flushing a regular file inode with `fsync`/`fdatasync` guarantees its bytes and
    metadata survive an immediate crash (provided durable state has no conflicting dir). -/
theorem fsync_persists_inode_across_crash (cs : CrashState) (ino : InodeId) (node : Inode)
    (hlive : cs.live.inodes.get ino = some node)
    (hfile : node.kind = .file)
    (hdur : (match cs.durable.inodes.get ino with | some old => old.kind == ObjKind.file | none => true) = true) :
    (CrashState.recover (cs.flushFileInode ino).durable).inodes.get ino = some node := by
  simp [CrashState.flushFileInode, hlive, hfile, hdur, CrashState.recover, AssocMap.get_set_eq]

/-- After `syncAll`, a crash recovers the exact durable inode map. -/
theorem syncAll_persists_inodes (cs : CrashState) :
    (CrashState.recover (CrashState.recover cs.live)).inodes = cs.live.inodes := rfl

end BashLean.PosixFS
