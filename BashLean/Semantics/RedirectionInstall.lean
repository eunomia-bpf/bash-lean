import BashLean.Semantics.Redirection

/-!
# Execution-level facts for multi-target `open` steps

The `dup2` step of a redirection plan has execution-level facts
(`runOp_dup2_replace`, `runOp_dup2_self`, `runOp_dup2_bad_source` in
`BashLean.Semantics.Redirection`), and the single-target `open` and
`close` steps have theirs in `BashLean.Semantics.RedirectionExecution`.
This module supplies the multi-target case: the `&>` / `&>>` plans
(`planBoth`) and the word-operand file plans in `dupWord?` install one
fresh descriptor on both `1` and `2` through `installFd w fd [1, 2]`.

Lifting `runOp_dup2_replace` through the fold in `installFd` shows
that, when the fresh descriptor is not itself a target, every target
acquires the opened description with a cleared CLOEXEC bit — so all
targets share one open file description and one offset — the fresh
descriptor is closed, and the process table, open-file table and
inodes are otherwise unchanged. Generic over worlds, descriptors and
target lists; no per-command cases.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- Filtering a target list by a descriptor that is not in it changes
nothing. -/
theorem filter_ne_self_of_not_mem {fd : Fd} :
    ∀ {targets : List Fd}, fd ∉ targets →
      targets.filter (· != fd) = targets
  | [], _ => rfl
  | x :: xs, h => by
      have hx : x ≠ fd := by
        intro e
        subst e
        exact h (List.Mem.head xs)
      have hr : fd ∉ xs := fun hx2 => h (List.mem_cons_of_mem _ hx2)
      have hcond : (x != fd) = true := by
        simp only [bne, beq_false_of_ne hx, Bool.not_false]
      rw [List.filter_cons, ite_eq_left hcond, filter_ne_self_of_not_mem hr]

/-- Closing an open descriptor through `runOp` succeeds. The calling
process's descriptor table loses exactly that entry; the process
table is updated in place and the open-file table and inodes are
unchanged. -/
theorem runOp_close_open' {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (hf : p.fds.get fd = some entry) :
    ∃ after : World, runOp w (.close fd) = (.ok (), after) ∧
      after.fs.procs.get after.pid = some { p with fds := p.fds.erase fd } ∧
      after.fdEntry fd = none ∧
      after.pid = w.pid ∧ after.fs.openFiles = w.fs.openFiles ∧
      after.fs.inodes = w.fs.inodes := by
  have plain : w.pipeOp? (.close fd) = none := rfl
  have hclose : ∃ s' : FSState, closeFdInState w.fs w.pid p fd = some s' := by
    unfold closeFdInState
    rw [hf]
    exact ⟨_, rfl⟩
  obtain ⟨s', hclose⟩ := hclose
  have hprocs : s'.procs = w.fs.procs.set w.pid { p with fds := p.fds.erase fd } := by
    simp only [closeFdInState, hf] at hclose
    cases hclose
    rfl
  have hof : s'.openFiles = w.fs.openFiles := by
    simp only [closeFdInState, hf] at hclose
    cases hclose
    rfl
  have hin : s'.inodes = w.fs.inodes := by
    simp only [closeFdInState, hf] at hclose
    cases hclose
    rfl
  refine ⟨{ w with fs := s' }, ?_, ?_, ?_, rfl, hof, hin⟩
  · simp [runOp, World.syscall, requiresProcessRequest, plain, World.linux, evalOp,
      lookupProc, hp, hclose]
  · simp [hprocs]
  · simp [World.fdEntry, hprocs, AssocMap.get_erase_eq]

/-- A `dup2` onto `dst` leaves every other descriptor's entry
unchanged. -/
theorem fdEntry_of_runOp_dup2_ne {w after : World} {p : ProcState}
    {src dst dst' : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (hsrc : p.fds.get src = some entry)
    (hne : src ≠ dst) (hdne : dst' ≠ dst)
    (hres : runOp w (.dup2 src dst) = (.ok (), after)) :
    after.fdEntry dst' = w.fdEntry dst' := by
  obtain ⟨after', hres', _, hpid, htable, _, _⟩ :=
    runOp_dup2_replace hp hsrc hne
  have heq : after = after' := ((Prod.mk.injEq ..).mp (hres.symm.trans hres')).2
  subst heq
  have hproc : after.fs.procs.get after.pid =
      some { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } := by
    rw [hpid, htable]
    exact AssocMap.get_set_eq _ _ _
  have hset : (p.fds.set dst ⟨entry.ofd, false⟩).get dst' = p.fds.get dst' :=
    AssocMap.get_set_ne _ _ hdne
  have hafter : after.fdEntry dst' = p.fds.get dst' := by
    simp [World.fdEntry, hproc, hset]
  rw [hafter]
  simp [World.fdEntry, hp]

/-- The duplication fold of `installFd`: installing `fd` on every
target in turn installs the source's description on each target with
a cleared CLOEXEC bit, leaves the source's own entry in place, and
leaves every descriptor that is neither a target nor the source
unchanged. -/
theorem installFd_fold {fd : Fd} {entry : FdEntry} (targets : List Fd) (w : World)
    (p : ProcState) :
      w.fs.procs.get w.pid = some p → p.fds.get fd = some entry →
      fd ∉ targets → targets.Nodup →
      ∃ after : World,
        targets.foldl (fun acc dst => andThen acc (runOp · (.dup2 fd dst))) (.ok (), w)
          = (.ok (), after) ∧
        (∀ dst ∈ targets, after.fdEntry dst = some ⟨entry.ofd, false⟩) ∧
        (∀ dst, dst ∉ targets → dst ≠ fd → after.fdEntry dst = w.fdEntry dst) ∧
        after.fdEntry fd = some entry ∧
        after.pid = w.pid ∧ after.fs.openFiles = w.fs.openFiles ∧
        after.fs.inodes = w.fs.inodes := by
  have key : ∀ (ts : List Fd) (w : World) (p : ProcState),
      w.fs.procs.get w.pid = some p → p.fds.get fd = some entry →
      fd ∉ ts → ts.Nodup →
      ∃ after : World,
        ts.foldl (fun acc dst => andThen acc (runOp · (.dup2 fd dst))) (.ok (), w)
          = (.ok (), after) ∧
        (∀ dst ∈ ts, after.fdEntry dst = some ⟨entry.ofd, false⟩) ∧
        (∀ dst, dst ∉ ts → dst ≠ fd → after.fdEntry dst = w.fdEntry dst) ∧
        after.fdEntry fd = some entry ∧
        after.pid = w.pid ∧ after.fs.openFiles = w.fs.openFiles ∧
        after.fs.inodes = w.fs.inodes := by
    intro ts
    induction ts with
    | nil =>
        intro w p hp hsrc _ _
        refine ⟨w, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
        · intro dst hmem
          exact absurd hmem (by simp)
        · intro dst _ _
          rfl
        · simp [World.fdEntry, hp, hsrc]
    | cons dst rest ih =>
        intro w p hp hsrc hnot hnodup
        have hdst_ne : fd ≠ dst := by
          intro e
          subst e
          exact hnot (List.Mem.head rest)
        have hnot_rest : fd ∉ rest := fun hx => hnot (List.mem_cons_of_mem _ hx)
        have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hnodup).2
        have hdst_not_rest : dst ∉ rest := (List.nodup_cons.mp hnodup).1
        obtain ⟨after1, hres1, hdst1, hpid1, htable1, hof1, hin1⟩ :=
          runOp_dup2_replace hp hsrc hdst_ne
        have hp1 : after1.fs.procs.get after1.pid =
            some { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } := by
          rw [hpid1, htable1]
          exact AssocMap.get_set_eq _ _ _
        have hentry1 : ({ p with fds := p.fds.set dst ⟨entry.ofd, false⟩ }.fds.get fd) =
            some entry := by
          show (p.fds.set dst ⟨entry.ofd, false⟩).get fd = some entry
          rw [AssocMap.get_set_ne _ _ hdst_ne]
          exact hsrc
        obtain ⟨after2, hfold2, hmain2, hpres2, hfd2, hpid2, hof2, hin2⟩ :=
          ih after1 { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } hp1 hentry1
            hnot_rest hnodup_rest
        refine ⟨after2, ?_, ?_, ?_, hfd2, hpid2.trans hpid1, hof2.trans hof1,
          hin2.trans hin1⟩
        · show List.foldl (fun acc dst => andThen acc (runOp · (.dup2 fd dst)))
              (andThen (.ok (), w) (runOp · (.dup2 fd dst))) rest = (.ok (), after2)
          rw [show andThen (.ok (), w) (runOp · (.dup2 fd dst)) =
              runOp w (.dup2 fd dst) from rfl, hres1]
          exact hfold2
        · intro dst' hmem
          rcases List.mem_cons.mp hmem with rfl | hrest
          · rw [hpres2 _ hdst_not_rest (Ne.symm hdst_ne)]
            exact hdst1
          · exact hmain2 dst' hrest
        · intro dst' hnot' hdne'
          have hnot_rest' : dst' ∉ rest := fun hx => hnot' (List.mem_cons_of_mem _ hx)
          have hdne_dst : dst' ≠ dst := by
            intro e
            subst e
            exact hnot' (List.Mem.head rest)
          rw [hpres2 dst' hnot_rest' hdne']
          exact fdEntry_of_runOp_dup2_ne hp hsrc hdst_ne hdne_dst hres1
  exact key targets w p

/-- Installing a fresh descriptor on a list of distinct targets that
does not contain it succeeds: every target acquires the fresh
descriptor's open file description with a cleared CLOEXEC bit, the
fresh descriptor is closed, and the process table, open-file table
and inodes are otherwise unchanged. -/
theorem installFd_targets {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    {targets : List Fd}
    (hp : w.fs.procs.get w.pid = some p)
    (hentry : p.fds.get fd = some entry)
    (hnot : fd ∉ targets) (hnodup : targets.Nodup) :
    ∃ after : World, installFd w fd targets = (.ok (), after) ∧
      (∀ dst ∈ targets, after.fdEntry dst = some ⟨entry.ofd, false⟩) ∧
      after.fdEntry fd = none ∧
      after.pid = w.pid ∧
      after.fs.openFiles = w.fs.openFiles ∧
      after.fs.inodes = w.fs.inodes := by
  obtain ⟨after1, hfold1, hmain1, hpres1, hfd1, hpid1, hof1, hin1⟩ :=
    installFd_fold targets w p hp hentry hnot hnodup
  have hfold : installFd w fd targets =
      andThen (targets.foldl (fun acc dst => andThen acc (runOp · (.dup2 fd dst)))
        (.ok (), w)) (runOp · (.close fd)) := by
    simp only [installFd, filter_ne_self_of_not_mem hnot, ite_eq_right hnot]
  rcases hproc1 : after1.fs.procs.get after1.pid with _ | p1
  · have hbind : (after1.fs.procs.get after1.pid).bind (·.fds.get fd) = some entry := hfd1
    rw [hproc1] at hbind
    simp at hbind
  · have hf1 : p1.fds.get fd = some entry := by
      have hbind : (after1.fs.procs.get after1.pid).bind (·.fds.get fd) = some entry := hfd1
      rw [hproc1] at hbind
      exact hbind
    obtain ⟨after2, hclose, hproc2, hnone2, hpid2, hof2, hin2⟩ :=
      runOp_close_open' hproc1 hf1
    refine ⟨after2, ?_, ?_, hnone2, hpid2.trans hpid1, hof2.trans hof1,
      hin2.trans hin1⟩
    · rw [hfold, hfold1]
      exact hclose
    · intro dst hmem
      have hdne : dst ≠ fd := by
        intro e
        subst e
        exact hnot hmem
      have hdst2 : after2.fdEntry dst = after1.fdEntry dst := by
        have hbind : ({ p1 with fds := p1.fds.erase fd }.fds.get dst) =
            p1.fds.get dst := AssocMap.get_erase_ne _ hdne
        simp only [World.fdEntry, hproc2, hproc1, hbind, Option.bind_some]
      rw [hdst2]
      exact hmain1 dst hmem

/-- An `open` step on any list of distinct targets that does not
contain the freshly returned descriptor installs the opened file on
every target and closes the temporary descriptor. -/
theorem runStep_open_targets {w after : World} {path : String} {flags : OpenFlags}
    {fd : Fd} {p : ProcState} {entry : FdEntry} {targets : List Fd}
    (h : w.syscall (.open path flags 0o666) = (.ok (.okFd fd), after))
    (hp : after.fs.procs.get after.pid = some p)
    (hentry : p.fds.get fd = some entry)
    (hnot : fd ∉ targets) (hnodup : targets.Nodup) :
    ∃ final : World, runStep w (.open path flags targets) = (.ok (), final) ∧
      (∀ dst ∈ targets, final.fdEntry dst = some ⟨entry.ofd, false⟩) ∧
      final.fdEntry fd = none ∧
      final.pid = after.pid ∧
      final.fs.openFiles = after.fs.openFiles ∧
      final.fs.inodes = after.fs.inodes := by
  obtain ⟨final, hres, hmain, hfd, hpid, hof, hin⟩ :=
    installFd_targets hp hentry hnot hnodup
  exact ⟨final, by simp [runStep, h, hres], hmain, hfd, hpid, hof, hin⟩

/-- The `&>` / `&>>` shape: an `open` step onto `[1, 2]` installs one
shared description on both descriptors and closes the fresh
descriptor. -/
theorem runStep_open_both {w after : World} {path : String} {flags : OpenFlags}
    {fd : Fd} {p : ProcState} {entry : FdEntry}
    (h : w.syscall (.open path flags 0o666) = (.ok (.okFd fd), after))
    (hp : after.fs.procs.get after.pid = some p)
    (hentry : p.fds.get fd = some entry)
    (hfd1 : fd ≠ 1) (hfd2 : fd ≠ 2) :
    ∃ final : World, runStep w (.open path flags [1, 2]) = (.ok (), final) ∧
      final.fdEntry 1 = some ⟨entry.ofd, false⟩ ∧
      final.fdEntry 2 = some ⟨entry.ofd, false⟩ ∧
      final.fdEntry fd = none ∧
      final.pid = after.pid ∧
      final.fs.openFiles = after.fs.openFiles ∧
      final.fs.inodes = after.fs.inodes := by
  have hnot : fd ∉ ([1, 2] : List Fd) := by simp [hfd1, hfd2]
  have hnodup : ([1, 2] : List Fd).Nodup := by decide
  obtain ⟨final, hres, hmain, hfd, hpid, hof, hin⟩ :=
    runStep_open_targets h hp hentry hnot hnodup
  exact ⟨final, hres, hmain 1 (by simp), hmain 2 (by simp), hfd, hpid, hof, hin⟩

end BashLean.Semantics
