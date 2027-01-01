import BashLean.Semantics.Redirection

/-!
# Execution-level facts for `close` and single-target `open` steps

The `dup2` step of a redirection plan has execution-level facts
(`planDup2_replace`, `planDup2_self`, `planDup2_bad_source` in
`BashLean.Semantics.Redirection`). This module supplies the same kind
of bridge for the other two step forms, using only the generic
`BashLean/OS` and `PosixFS` semantics.

Closing a descriptor that is already closed succeeds and leaves the
world unchanged, matching Bash. Closing an open descriptor removes
exactly that entry from the calling process's descriptor table; the
process table, open-file table and inodes are otherwise unchanged.

An `open` step on a single target is either the self case, where the
kernel returns the target itself and nothing is duplicated, or the
other case, where the fresh descriptor is duplicated onto the target
and then closed. In the other case the duplication is an
`OS.dup2_replace` step over the fresh descriptor, so the target
acquires the opened description with a cleared CLOEXEC bit.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- The `close` step of a plan on an absent descriptor is a no-op.
The raw syscall would return `EBADF`; the plan's step succeeds on an
already-closed descriptor, as Bash does, and leaves the world
unchanged. -/
theorem runStep_close_closed {w : World} {fd : Fd} (h : w.fdEntry fd = none) :
    runStep w (.close fd) = (.ok (), w) := by
  simp [runStep, h]

/-- Closing an open descriptor succeeds. The calling process's
descriptor table loses exactly that entry; the process table is
updated in place and the open-file table and inodes are unchanged. -/
theorem runOp_close_open {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (hf : p.fds.get fd = some entry) :
    ∃ after : World, runOp w (.close fd) = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid { p with fds := p.fds.erase fd } ∧
      after.fdEntry fd = none ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  have plain : w.pipeOp? (.close fd) = none := rfl
  have hclose : ∃ s' : FSState, closeFdInState w.fs w.pid p fd = some s' := by
    refine ⟨(w.fs.setProc w.pid { p with fds := p.fds.erase fd }).setLocks
      (if ((w.fs.setProc w.pid { p with fds := p.fds.erase fd }).ofdRefCount entry.ofd == 0) = true then
        releaseOfdLocks
          (match w.fs.openFiles.get entry.ofd with
           | some ofd => releasePidLocks (w.fs.setProc w.pid { p with fds := p.fds.erase fd }).locks ofd.ino w.pid
           | none => (w.fs.setProc w.pid { p with fds := p.fds.erase fd }).locks)
        entry.ofd
      else
        match w.fs.openFiles.get entry.ofd with
        | some ofd => releasePidLocks (w.fs.setProc w.pid { p with fds := p.fds.erase fd }).locks ofd.ino w.pid
        | none => (w.fs.setProc w.pid { p with fds := p.fds.erase fd }).locks), ?_⟩
    unfold closeFdInState
    rw [hf]
    rfl
  obtain ⟨s', hclose⟩ := hclose
  have hproc : s'.procs = w.fs.procs.set w.pid { p with fds := p.fds.erase fd } := by
    simp only [closeFdInState, hf] at hclose
    cases hclose
    rfl
  refine ⟨{ w with fs := s' }, ?_, rfl, hproc, ?_, ?_, ?_⟩
  · simp [runOp, World.syscall, requiresProcessRequest, plain, World.linux, evalOp,
      lookupProc, hp, hclose]
  · simp [World.fdEntry, hproc, AssocMap.get_set_eq, AssocMap.get_erase_eq]
  · have : s'.openFiles = w.fs.openFiles := by
      simp only [closeFdInState, hf] at hclose
      cases hclose
      rfl
    exact this
  · have : s'.inodes = w.fs.inodes := by
      simp only [closeFdInState, hf] at hclose
      cases hclose
      rfl
    exact this

/-- The `close` step of a plan on an open descriptor succeeds and
removes exactly that entry from the calling process's descriptor
table. -/
theorem runStep_close_open {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (hf : p.fds.get fd = some entry) :
    ∃ after : World, runStep w (.close fd) = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid { p with fds := p.fds.erase fd } ∧
      after.fdEntry fd = none ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  have hne : w.fdEntry fd ≠ none := by simp [World.fdEntry, hp, hf]
  obtain ⟨after, h, hpid, hprocs, hfd, hof, hin⟩ := runOp_close_open hp hf
  exact ⟨after, by simp [runStep, hne, h], hpid, hprocs, hfd, hof, hin⟩

/-- An `open` step on a single target that is the freshly returned
descriptor leaves the world the open produced. -/
theorem runStep_open_self {w after : World} {path : String} {flags : OpenFlags} {fd : Fd}
    (h : w.syscall (.open path flags 0o666) = (.ok (.okFd fd), after)) :
    runStep w (.open path flags [fd]) = (.ok (), after) := by
  simp [runStep, h, installFd_self]

/-- An `open` step on a single target distinct from the freshly
returned descriptor duplicates the fresh descriptor onto the target
and then closes the temporary descriptor. -/
theorem runStep_open_other {w after : World} {path : String} {flags : OpenFlags}
    {fd dst : Fd} (h : w.syscall (.open path flags 0o666) = (.ok (.okFd fd), after))
    (hne : fd ≠ dst) :
    runStep w (.open path flags [dst]) =
      andThen (runOp after (.dup2 fd dst)) (runOp · (.close fd)) := by
  simp only [runStep, h]
  exact installFd_other after hne

/-- In the other case, the duplication part of an `open` step is an
`OS.dup2_replace` step over the fresh descriptor: the target acquires
the opened description with a cleared CLOEXEC bit, and the process
table, open-file table and inodes are updated exactly as
`OS.dup2_replace` states. -/
theorem runStep_open_dup2 {w after : World} {path : String} {flags : OpenFlags}
    {fd dst : Fd} {p : ProcState} {entry : FdEntry}
    (_h : w.syscall (.open path flags 0o666) = (.ok (.okFd fd), after))
    (hp : after.fs.procs.get after.pid = some p)
    (hentry : p.fds.get fd = some entry) (hne : fd ≠ dst) :
    ∃ after' : World, OS.Dup2Step after fd dst after' ∧
      after'.pid = after.pid ∧
      after'.fs.procs = after.fs.procs.set after.pid { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } ∧
      after'.fs.openFiles = after.fs.openFiles ∧ after'.fs.inodes = after.fs.inodes :=
  OS.dup2_replace hp hentry hne

/-- Folding `set`s of one value over a list installs that value at
every listed descriptor and leaves every other entry as it was. -/
theorem foldl_set_get {ds : List Fd} {m : AssocMap Fd FdEntry} {dst : Fd} {v : FdEntry} :
    (List.foldl (fun m d => m.set d v) m ds).get dst =
      if dst ∈ ds then some v else m.get dst := by
  induction ds generalizing m with
  | nil => simp
  | cons d ds ih =>
      rw [List.foldl_cons, ih]
      by_cases hds : dst ∈ ds
      · simp [hds, List.mem_cons_of_mem _ hds]
      · by_cases hd : dst = d
        · subst hd; simp [hds]
        · have hnot : dst ∉ d :: ds := by simp [hds, hd]
          rw [ite_eq_right hnot, ite_eq_right hds]
          exact AssocMap.get_set_ne m v hd

/-- Install the open file description of `entry`, with a cleared
CLOEXEC bit, on each target in the list, in order. -/
def installFds (m : AssocMap Fd FdEntry) (entry : FdEntry) (targets : List Fd) :
    AssocMap Fd FdEntry :=
  targets.foldl (fun m dst => m.set dst ⟨entry.ofd, false⟩) m

/-- Folding `dup2` steps over a list of targets distinct from the
fresh descriptor installs the fresh descriptor's open file
description, with a cleared CLOEXEC bit, on every target, leaves the
fresh descriptor itself open, and preserves the process table,
open-file table and inodes apart from the target entries. -/
theorem installFold {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry} {ds : List Fd}
    (hp : w.fs.procs.get w.pid = some p) (hf : p.fds.get fd = some entry)
    (hds : ∀ dst ∈ ds, fd ≠ dst) :
    ∃ after : World,
      ds.foldl (fun acc dst => andThen acc (runOp · (.dup2 fd dst))) (.ok (), w) =
        (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs.get after.pid =
        some { p with fds := installFds p.fds entry ds } ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes ∧
      after.fdEntry fd = some entry ∧
      ∀ dst ∈ ds, after.fdEntry dst = some ⟨entry.ofd, false⟩ := by
  induction ds generalizing w p with
  | nil =>
      refine ⟨w, rfl, rfl, hp, rfl, rfl, ?_, by simp⟩
      simp [World.fdEntry, hp, hf]
  | cons dst ds ih =>
      obtain ⟨after1, hrun1, _, hpid1, htable1, hofhin1⟩ :=
        runOp_dup2_replace hp hf (hds dst List.mem_cons_self)
      have hp1 : after1.fs.procs.get after1.pid =
          some { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } := by
        rw [hpid1, htable1]; exact AssocMap.get_set_eq _ _ _
      have hf1 : ({ p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } : ProcState).fds.get fd =
          some entry := by
        show (p.fds.set dst ⟨entry.ofd, false⟩).get fd = some entry
        rw [AssocMap.get_set_ne p.fds ⟨entry.ofd, false⟩ (hds dst List.mem_cons_self), hf]
      obtain ⟨after2, hrun2, hpid2, htable2, hof2, hin2, hfd2, hd2⟩ :=
        ih hp1 hf1 (fun d hd => hds d (List.mem_cons_of_mem _ hd))
      refine ⟨after2, ?_, hpid2.trans hpid1, ?_, hof2.trans hofhin1.1, hin2.trans hofhin1.2, hfd2, ?_⟩
      · rw [List.foldl_cons]
        show List.foldl (fun acc dst => andThen acc (runOp · (.dup2 fd dst)))
            (runOp w (.dup2 fd dst)) ds = (.ok (), after2)
        rw [hrun1]
        exact hrun2
      · simp only [installFds, List.foldl_cons] at htable2 ⊢
        exact htable2
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · have hget : (List.foldl (fun m d => m.set d ⟨entry.ofd, false⟩)
              (p.fds.set d ⟨entry.ofd, false⟩) ds).get d = some ⟨entry.ofd, false⟩ := by
            rw [foldl_set_get]
            by_cases hd : d ∈ ds <;> simp [hd]
          simp only [installFds] at htable2
          rw [World.fdEntry, htable2]
          exact hget
        · exact hd2 d hd

/-- A multi-target `installFd` whose fresh descriptor is not itself a
target installs the fresh descriptor's open file description, with a
cleared CLOEXEC bit, on every target, closes the fresh descriptor,
and leaves the process table, open-file table and inodes otherwise
unchanged. The targets share one open file description, so they
share one offset. -/
theorem installFd_targets {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    {targets : List Fd}
    (hp : w.fs.procs.get w.pid = some p) (hf : p.fds.get fd = some entry)
    (hnot : fd ∉ targets) :
    ∃ after : World, installFd w fd targets = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs.get after.pid =
        some { p with fds := (targets.foldl (fun m dst => m.set dst ⟨entry.ofd, false⟩) p.fds).erase fd } ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes ∧
      after.fdEntry fd = none ∧
      ∀ dst ∈ targets, after.fdEntry dst = some ⟨entry.ofd, false⟩ := by
  have hfilter : targets.filter (· != fd) = targets := by
    induction targets with
    | nil => rfl
    | cons x xs ih =>
        have hx : fd ∉ xs := fun hx => hnot (List.mem_cons_of_mem _ hx)
        have hne : x ≠ fd := fun h => hnot (h ▸ List.mem_cons_self)
        have hcond : (x != fd) = true := by simp [hne]
        simp only [List.filter_cons, hcond, ih hx, ↓reduceIte]
  obtain ⟨w1, hfold, hpid1, htable1, hof1, hin1, hfd1, hd1⟩ :=
    installFold hp hf (fun dst hd h => hnot (h ▸ hd))
  have hp1 : w1.fs.procs.get w1.pid =
      some { p with fds := targets.foldl (fun m dst => m.set dst ⟨entry.ofd, false⟩) p.fds } := htable1
  have hf1 : ({ p with fds := targets.foldl (fun m dst => m.set dst ⟨entry.ofd, false⟩) p.fds } :
      ProcState).fds.get fd = some entry := by
    simpa [World.fdEntry, hp1] using hfd1
  obtain ⟨after, hclose, hpid2, hprocs2, hfdnone, hof2, hin2⟩ := runOp_close_open hp1 hf1
  refine ⟨after, ?_, hpid2.trans hpid1, ?_, hof2.trans hof1, hin2.trans hin1, hfdnone, ?_⟩
  · rw [installFd, hfilter]
    simp only [hnot, ite_false]
    rw [hfold]
    exact hclose
  · rw [hpid2, hprocs2]
    exact AssocMap.get_set_eq _ _ _
  · intro dst hd
    have hp2 : after.fs.procs.get after.pid =
        some { p with fds := (targets.foldl (fun m dst => m.set dst ⟨entry.ofd, false⟩) p.fds).erase fd } := by
      rw [hpid2, hprocs2]
      exact AssocMap.get_set_eq _ _ _
    have hget1 : (targets.foldl (fun m dst => m.set dst ⟨entry.ofd, false⟩) p.fds).get dst =
        some ⟨entry.ofd, false⟩ := by
      simpa [World.fdEntry, hp1] using hd1 dst hd
    have hget : ((targets.foldl (fun m dst => m.set dst ⟨entry.ofd, false⟩) p.fds).erase fd).get dst =
        some ⟨entry.ofd, false⟩ := by
      rw [AssocMap.get_erase_ne _ (fun h => hnot (h.subst hd)), hget1]
    simp [World.fdEntry, hp2, hget]

/-- A multi-target `installFd` whose fresh descriptor is itself a
target installs the fresh descriptor's open file description on every
other target and leaves the fresh descriptor open. -/
theorem installFd_targets_self {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    {targets : List Fd}
    (hp : w.fs.procs.get w.pid = some p) (hf : p.fds.get fd = some entry)
    (hin : fd ∈ targets) :
    ∃ after : World, installFd w fd targets = (.ok (), after) ∧
      after.pid = w.pid ∧
      after.fs.procs.get after.pid =
        some { p with fds := installFds p.fds entry (targets.filter (· != fd)) } ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes ∧
      after.fdEntry fd = some entry ∧
      ∀ dst ∈ targets, dst ≠ fd → after.fdEntry dst = some ⟨entry.ofd, false⟩ := by
  obtain ⟨after, hfold, hpid, htable, hof, hin', hfd, hd⟩ :=
    installFold hp hf (fun dst hd => by
      have h2 : (dst != fd) = true :=
        ((List.mem_filter (x := dst) (as := targets)).mp hd).2
      have hne : dst ≠ fd := by simpa using h2
      exact Ne.symm hne)
  refine ⟨after, ?_, hpid, htable, hof, hin', hfd, ?_⟩
  · simp only [installFd, hin, ite_true]
    exact hfold
  · intro dst hdst hne
    exact hd dst (List.mem_filter.mpr ⟨hdst, by simp [hne]⟩)

/-- The two-target form behind `&>` / `&>>` and `>&file`: both
descriptors acquire the opened description, and the temporary
descriptor is closed. -/
theorem installFd_both {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (hf : p.fds.get fd = some entry)
    (h1 : fd ≠ 1) (h2 : fd ≠ 2) :
    ∃ after : World, installFd w fd [1, 2] = (.ok (), after) ∧
      after.fdEntry 1 = some ⟨entry.ofd, false⟩ ∧
      after.fdEntry 2 = some ⟨entry.ofd, false⟩ ∧
      after.fdEntry fd = none := by
  have hnot : fd ∉ ([1, 2] : List Fd) := by simp [h1, h2]
  obtain ⟨after, hrun, _, _, _, _, hfd, hd⟩ := installFd_targets hp hf hnot
  exact ⟨after, hrun, hd 1 (by simp), hd 2 (by simp), hfd⟩

/-- The `open` step that produces a multi-target plan: when the
kernel returns a fresh descriptor distinct from every target, the
step installs the opened description on every target and closes the
fresh descriptor. -/
theorem runStep_open_targets {w after : World} {path : String} {flags : OpenFlags}
    {fd : Fd} {p : ProcState} {entry : FdEntry} {targets : List Fd}
    (h : w.syscall (.open path flags 0o666) = (.ok (.okFd fd), after))
    (hnot : fd ∉ targets)
    (hp : after.fs.procs.get after.pid = some p) (hf : p.fds.get fd = some entry) :
    ∃ after' : World, runStep w (.open path flags targets) = (.ok (), after') ∧
      after'.fdEntry fd = none ∧
      ∀ dst ∈ targets, after'.fdEntry dst = some ⟨entry.ofd, false⟩ := by
  obtain ⟨after', hrun, _, _, _, _, hfd, hd⟩ := installFd_targets hp hf hnot
  exact ⟨after', by rw [runStep, h]; exact hrun, hfd, hd⟩
/-- A successful `deliverBody` whose pipe read end is distinct from its
target installs the read end's open file description on `dst` with a
cleared CLOEXEC bit and closes both original pipe ends. The write end
is closed first; the read-end install then touches only `dst`, so the
read end survives to be duplicated. The descriptor premises are taken
in the world the successful write produced, which is the world the
following steps run in; the pipe write itself is the pipe layer's
fact, assumed here through `writeAll`. -/
theorem deliverBody_distinct {w w0 w1 : World} {bytes : List UInt8}
    {dst readFd writeFd : Fd} {p : ProcState} {rEntry wEntry : FdEntry}
    (hpipe : w.makePipe false false = (.ok (readFd, writeFd), w0))
    (hwrite : writeAll w0 writeFd bytes = (.ok (), w1))
    (hp : w1.fs.procs.get w1.pid = some p)
    (hr : p.fds.get readFd = some rEntry) (hw : p.fds.get writeFd = some wEntry)
    (hrdst : readFd ≠ dst) (hrw : readFd ≠ writeFd) (hwdst : writeFd ≠ dst) :
    ∃ after : World, deliverBody w bytes dst = (.ok (), after) ∧
      after.pid = w1.pid ∧
      after.fs.procs.get after.pid =
        some { p with fds :=
          (AssocMap.erase (AssocMap.set (AssocMap.erase p.fds writeFd) dst
            ⟨rEntry.ofd, false⟩) readFd) } ∧
      after.fdEntry dst = some ⟨rEntry.ofd, false⟩ ∧
      after.fdEntry readFd = none ∧ after.fdEntry writeFd = none ∧
      after.fs.openFiles = w1.fs.openFiles ∧ after.fs.inodes = w1.fs.inodes := by
  have hcond : (readFd == dst) = false := by simp [hrdst]
  -- Close the write end, after the successful write.
  obtain ⟨w2, h2, hpid2, hprocs2, _hfd2, hof2, hin2⟩ := runOp_close_open hp hw
  have hproc2 : w2.fs.procs.get w2.pid =
      some { p with fds := AssocMap.erase p.fds writeFd } := by
    rw [hpid2, hprocs2]; exact AssocMap.get_set_eq _ _ _
  have hread2 : (AssocMap.erase p.fds writeFd).get readFd = some rEntry := by
    rw [AssocMap.get_erase_ne _ hrw]; exact hr
  -- Install the read end on `dst`; the read end is still there.
  obtain ⟨w3, h3, _hfd3, hpid3, hprocs3, hof3, hin3⟩ :=
    runOp_dup2_replace hproc2 hread2 hrdst
  have hproc3 : w3.fs.procs.get w3.pid =
      some { p with fds := (AssocMap.erase p.fds writeFd).set dst ⟨rEntry.ofd, false⟩ } := by
    rw [hpid3, hprocs3]; exact AssocMap.get_set_eq _ _ _
  have hread3 : ((AssocMap.erase p.fds writeFd).set dst ⟨rEntry.ofd, false⟩).get readFd =
      some rEntry := by
    rw [AssocMap.get_set_ne _ _ hrdst]; exact hread2
  -- Close the original read end.
  obtain ⟨w4, h4, hpid4, hprocs4, hfd4, hof4, hin4⟩ := runOp_close_open hproc3 hread3
  have hproc4 : w4.fs.procs.get w4.pid =
      some { p with fds :=
        ((AssocMap.erase p.fds writeFd).set dst ⟨rEntry.ofd, false⟩).erase readFd } := by
    rw [hpid4, hprocs4]; exact AssocMap.get_set_eq _ _ _
  have hexec : deliverBody w bytes dst = (.ok (), w4) := by
    rw [deliverBody_pipe hpipe]
    simp [hcond, hwrite, h2, h3, h4, andThen]
  refine ⟨w4, hexec, hpid4.trans (hpid3.trans hpid2), hproc4, ?_, hfd4, ?_,
    hof4.trans (hof3.trans hof2), hin4.trans (hin3.trans hin2)⟩
  · simp only [World.fdEntry, hproc4, Option.bind_some]
    rw [AssocMap.get_erase_cases, ite_eq_right (Ne.symm hrdst)]
    exact AssocMap.get_set_eq _ _ _
  · simp only [World.fdEntry, hproc4, Option.bind_some]
    rw [AssocMap.get_erase_cases, ite_eq_right (Ne.symm hrw),
      AssocMap.get_set_ne _ _ hwdst, AssocMap.get_erase_eq]

/-- A successful `deliverBody` whose pipe read end already is its
target leaves the read end open on `dst` — the self-duplication is a
no-op, CLOEXEC bit included — and closes only the write end. -/
theorem deliverBody_self {w w0 w1 : World} {bytes : List UInt8}
    {dst readFd writeFd : Fd} {p : ProcState} {rEntry wEntry : FdEntry}
    (hpipe : w.makePipe false false = (.ok (readFd, writeFd), w0))
    (hwrite : writeAll w0 writeFd bytes = (.ok (), w1))
    (hp : w1.fs.procs.get w1.pid = some p)
    (hr : p.fds.get readFd = some rEntry) (hw : p.fds.get writeFd = some wEntry)
    (hdst : readFd = dst) (hrw : readFd ≠ writeFd) :
    ∃ after : World, deliverBody w bytes dst = (.ok (), after) ∧
      after.pid = w1.pid ∧
      after.fs.procs.get after.pid = some { p with fds := AssocMap.erase p.fds writeFd } ∧
      after.fdEntry dst = some rEntry ∧ after.fdEntry writeFd = none ∧
      after.fs.openFiles = w1.fs.openFiles ∧ after.fs.inodes = w1.fs.inodes := by
  subst hdst
  have hcond : (readFd == readFd) = true := by simp
  obtain ⟨w2, h2, hpid2, hprocs2, hfd2, hof2, hin2⟩ := runOp_close_open hp hw
  have hproc2 : w2.fs.procs.get w2.pid =
      some { p with fds := AssocMap.erase p.fds writeFd } := by
    rw [hpid2, hprocs2]; exact AssocMap.get_set_eq _ _ _
  have hread2 : (AssocMap.erase p.fds writeFd).get readFd = some rEntry := by
    rw [AssocMap.get_erase_ne _ hrw]; exact hr
  have hself : runOp w2 (.dup2 readFd readFd) = (.ok (), w2) :=
    runOp_dup2_self hproc2 hread2
  have hexec : deliverBody w bytes readFd = (.ok (), w2) := by
    rw [deliverBody_pipe hpipe]
    simp [hwrite, h2, hself, andThen]
  refine ⟨w2, hexec, hpid2, hproc2, ?_, hfd2, hof2, hin2⟩
  simp [World.fdEntry, hproc2, hread2]

end BashLean.Semantics
