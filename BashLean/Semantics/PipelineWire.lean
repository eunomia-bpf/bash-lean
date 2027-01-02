import BashLean.Semantics.StageWire

/-!
# Multi-stage pipeline wiring

`StageWire` proves that one stage's `planStageWire` installs a given
read end on descriptor `0` and a given write end on descriptor `1`.
This module supplies the missing half of a pipeline of two or more
stages: allocating one pipe per gap between consecutive stages, in
order, and closing in the parent the ends a stage has already wired.

A `PipeEnds` value is one allocated pipe per gap, in order. For a
pipeline of `n` stages there are `n - 1` gaps. The first stage writes
to the first pipe, the last stage reads from the last pipe, and every
middle stage `i` reads from gap `i - 1` and writes to gap `i`, so
`wireStage` composes directly with `runSteps_planStageWire` for each
stage.

All facts here are generic over the world and the allocation order:
no stage's command, no trace, and no descriptor number is assumed.
The allocation order (`wirePipes_order`) is what guarantees the
preconditions of `runSteps_planStageWire` for a middle stage: the
two ends a stage wires are distinct and the write end is not `0`,
because the read end of a pipe is allocated below its write end.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- The two ends of one pipe allocated for a gap between two
consecutive pipeline stages, in allocation order. -/
structure PipeEnds where
  readFd : Fd
  writeFd : Fd
  deriving Repr, DecidableEq

/-- Allocate one pipe per gap between consecutive pipeline stages, in
order, in the calling process. `count` is the number of gaps: a
pipeline of `n` stages has `n - 1`. Each allocation is a fresh
`pipe` request, so the next gap's ends are fresh descriptors above
every end allocated so far. A failed allocation stops the chain and
keeps the world it produced. -/
def wirePipes : Nat → World → Result (List PipeEnds) × World
  | 0, w => (.ok [], w)
  | count + 1, w =>
    match w.makePipe false false with
    | (.ok (r, f), w') =>
      match wirePipes count w' with
      | (.ok rest, w'') => (.ok (⟨r, f⟩ :: rest), w'')
      | (.error e, w'') => (.error e, w'')
      | (.blocked, w'') => (.blocked, w'')
      | (.unsupported why, w'') => (.unsupported why, w'')
    | (.error e, w') => (.error e, w')
    | (.blocked, w') => (.blocked, w')
    | (.unsupported why, w') => (.unsupported why, w')

/-- Close a list of descriptors in order, keeping the world of the
first failure. Closing a descriptor that is already closed succeeds,
as `runStep` does, so re-closing an end a stage already wired is a
no-op. -/
def closeEnds : List Fd → World → Result Unit × World
  | [], w => (.ok (), w)
  | fd :: rest, w => andThen (runStep w (.close fd)) (closeEnds rest)

/-- The read end of the gap feeding stage `stage`, for `stage ≥ 1`,
or `none` for the first stage. -/
def PipelineEnds.readFrom (gaps : List PipeEnds) (stage : Nat) : Option Fd :=
  if stage = 0 then none else gaps[stage - 1]? |>.map PipeEnds.readFd

/-- The write end of the gap stage `stage` feeds, or `none` for the
last stage. -/
def PipelineEnds.writeTo (gaps : List PipeEnds) (stage : Nat) : Option Fd :=
  gaps[stage]? |>.map PipeEnds.writeFd

/-- Wire one stage of a pipeline: install the read end of the
preceding gap on `0` and the write end of the following gap on `1`
with `planStageWire`, running the same steps the redirection layer
runs for a single stage. A first stage has only a write end and a
last stage only a read end, so they wire just that one end. A stage
with neither end is a single-stage pipeline and needs no wiring. -/
def wireStage (gaps : List PipeEnds) (stage : Nat) (w : World) :
    Result Unit × World :=
  match PipelineEnds.readFrom gaps stage, PipelineEnds.writeTo gaps stage with
  | some r, some f => runSteps w (planStageWire r f)
  | some r, none => runSteps w (if r == 0 then [] else [.dup2 r 0, .close r])
  | none, some f => runSteps w (if f == 1 then [] else [.dup2 f 1, .close f])
  | none, none => (.ok (), w)

/-- A successful `wirePipes` chain of length `n + 1` is the first
`makePipe` call followed by a successful chain of length `n`. -/
theorem wirePipes_succ_decomp {n : Nat} {w after : World} {gaps : List PipeEnds}
    (h : wirePipes (n + 1) w = (.ok gaps, after)) :
    ∃ r f w' rest, w.makePipe false false = (.ok (r, f), w') ∧
      wirePipes n w' = (.ok rest, after) ∧ gaps = ⟨r, f⟩ :: rest := by
  cases hpipe : w.makePipe false false with
  | mk res w' =>
    cases res with
    | ok rf =>
      obtain ⟨r, f⟩ := rf
      cases hrest : wirePipes n w' with
      | mk res2 w'' =>
        cases res2 with
        | ok rest =>
          have h' : wirePipes (n + 1) w = (.ok (⟨r, f⟩ :: rest), w'') := by
            simp only [wirePipes, hpipe, hrest]
          rw [h'] at h
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          injection h1 with h1
          rw [h2] at hrest
          exact ⟨r, f, w', rest, rfl, hrest, h1.symm⟩
        | error e =>
          have h' : wirePipes (n + 1) w = (.error e, w'') := by
            simp only [wirePipes, hpipe, hrest]
          rw [h'] at h; cases h
        | blocked =>
          have h' : wirePipes (n + 1) w = (.blocked, w'') := by
            simp only [wirePipes, hpipe, hrest]
          rw [h'] at h; cases h
        | unsupported why =>
          have h' : wirePipes (n + 1) w = (.unsupported why, w'') := by
            simp only [wirePipes, hpipe, hrest]
          rw [h'] at h; cases h
    | error e =>
      have h' : wirePipes (n + 1) w = (.error e, w') := by
        simp only [wirePipes, hpipe]
      rw [h'] at h; cases h
    | blocked =>
      have h' : wirePipes (n + 1) w = (.blocked, w') := by
        simp only [wirePipes, hpipe]
      rw [h'] at h; cases h
    | unsupported why =>
      have h' : wirePipes (n + 1) w = (.unsupported why, w') := by
        simp only [wirePipes, hpipe]
      rw [h'] at h; cases h

/-- A successful `wirePipes` chain allocates exactly `count` gaps and
keeps the calling process. -/
theorem wirePipes_ok {count : Nat} {w after : World} {gaps : List PipeEnds}
    (h : wirePipes count w = (.ok gaps, after)) :
    gaps.length = count ∧ after.pid = w.pid := by
  induction count generalizing w gaps after with
  | zero =>
    simp only [wirePipes] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    injection h1 with h1
    exact ⟨by simp [← h1], by rw [h2]⟩
  | succ n ih =>
    obtain ⟨r, f, w', rest, hpipe, hrest, hgaps⟩ := wirePipes_succ_decomp h
    obtain ⟨hlen, hpid_tail⟩ := ih hrest
    have hpid : after.pid = w.pid := by
      cases hp : w.fs.procs.get w.pid with
      | none => rw [World.makePipe_missing false false hp] at hpipe; cases hpipe
      | some p =>
        have alloc := World.makePipe_allocation hp hpipe
        exact hpid_tail.trans alloc.pid
    exact ⟨by rw [hgaps, List.length_cons, hlen], hpid⟩

/-- The same decomposition as `wirePipes_succ_decomp`, for a
nonempty successful chain of any length. -/
theorem wirePipes_succ_decomp_of {n : Nat} {w after : World} {gaps : List PipeEnds}
    (h : wirePipes n w = (.ok gaps, after)) (hne : gaps ≠ []) :
    ∃ r f w' rest, w.makePipe false false = (.ok (r, f), w') ∧
      wirePipes (n - 1) w' = (.ok rest, after) ∧ gaps = ⟨r, f⟩ :: rest := by
  cases n with
  | zero =>
    simp only [wirePipes] at h
    injection h with h1 _
    injection h1 with h1
    rw [← h1] at hne
    exact absurd rfl hne
  | succ n' =>
    have hd := wirePipes_succ_decomp (n := n') h
    obtain ⟨r, f, w', rest, hpipe, hrest, hgaps⟩ := hd
    exact ⟨r, f, w', rest, hpipe, by simpa using hrest, hgaps⟩

/-- After `wirePipes` allocates the gaps, every end of an earlier gap
is below every end of a later gap: the write end of an earlier gap is
below the read end of a later one. This is the allocation order
`PipeAllocation.before_next` proves for two consecutive pipes,
extended over the whole chain. -/
theorem wirePipes_order {count : Nat} {w after : World} {gaps : List PipeEnds}
    (h : wirePipes count w = (.ok gaps, after)) :
    ∀ (i : Nat) (hi : i < gaps.length) (j : Nat) (hj : j < gaps.length),
      i < j → (gaps[i]'hi).writeFd < (gaps[j]'hj).readFd := by
  induction count generalizing w gaps after with
  | zero =>
    intro i hi j hj _
    simp only [wirePipes] at h
    obtain ⟨h1, _⟩ := Prod.mk.inj h
    injection h1 with h1
    rw [← h1] at hj
    simp at hj
  | succ n ih =>
    intro i hi j hj hij
    obtain ⟨r, f, w', rest, hpipe, hrest, hgaps⟩ := wirePipes_succ_decomp h
    subst hgaps
    have hjr : j - 1 < rest.length := by
      simp only [List.length_cons] at hj; omega
    have hir : i - 1 < rest.length := by
      simp only [List.length_cons] at hi; omega
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        -- Goal: f < rest[j']'.readFd
        cases j' with
        | zero =>
          obtain ⟨r2, f2, w'', rest2, hpipe2, hrest2, hgaps2⟩ :=
            wirePipes_succ_decomp_of hrest (by
              intro hempty; rw [hempty] at hjr; simp at hjr)
          cases hp : w.fs.procs.get w.pid with
          | none => rw [World.makePipe_missing false false hp] at hpipe; cases hpipe
          | some p =>
            have alloc1 := World.makePipe_allocation hp hpipe
            cases hp2 : w'.fs.procs.get w'.pid with
            | none => rw [World.makePipe_missing false false hp2] at hpipe2; cases hpipe2
            | some q =>
              have alloc2 := World.makePipe_allocation hp2 hpipe2
              have hlt : f < r2 := alloc1.before_next alloc2
              subst hgaps2
              simp only [List.getElem_cons_zero]
              exact hlt
        | succ j'' =>
          have hlt2 := ih hrest 0 (by omega) (j'' + 1) hjr (by omega)
          obtain ⟨r2, f2, w'', rest2, hpipe2, hrest2, hgaps2⟩ :=
            wirePipes_succ_decomp_of hrest (by
              intro hempty; rw [hempty] at hjr; simp at hjr)
          cases hp : w.fs.procs.get w.pid with
          | none => rw [World.makePipe_missing false false hp] at hpipe; cases hpipe
          | some p =>
            have alloc1 := World.makePipe_allocation hp hpipe
            cases hp2 : w'.fs.procs.get w'.pid with
            | none => rw [World.makePipe_missing false false hp2] at hpipe2; cases hpipe2
            | some q =>
              have alloc2 := World.makePipe_allocation hp2 hpipe2
              have hlt : f < r2 := alloc1.before_next alloc2
              have hord : r2 < f2 := alloc2.ordered
              subst hgaps2
              have hlt2' : f2 < (rest2[j'']'(by simp only [List.length_cons] at hjr; omega)).readFd :=
                hlt2
              show f < (rest2[j'']'(by simp only [List.length_cons] at hjr; omega)).readFd
              exact Nat.lt_trans hlt (Nat.lt_trans hord hlt2')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hlt := ih hrest i' hir j' hjr (by omega)
        simp only [List.getElem_cons_succ]
        exact hlt

/-- Install `src` on `dst` and close `src`, with `src ≠ dst`.
Descriptor `dst` holds `src`'s open file description with a cleared
CLOEXEC bit, `src` is closed, and the process id, open-file table
and inodes are unchanged. This is the one-end install behind the
first and last stages of a pipeline. -/
theorem runSteps_dupTo {w : World} {src dst : Fd} {entry : FdEntry}
    (h : w.fdEntry src = some entry) (hne : src ≠ dst) :
    ∃ after : World,
      runSteps w [.dup2 src dst, .close src] = (.ok (), after) ∧
      after.fdEntry dst = some ⟨entry.ofd, false⟩ ∧
      after.fdEntry src = none ∧
      after.pid = w.pid ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  cases hp : w.fs.procs.get w.pid with
  | none => simp [World.fdEntry, hp] at h
  | some p =>
    have hsrc : p.fds.get src = some entry := by
      simp only [World.fdEntry, hp, Option.bind_some] at h
      exact h
    obtain ⟨w1, h1, _hfd1, hpid1, hprocs1, hof1, hin1⟩ :=
      runOp_dup2_replace hp hsrc hne
    have hp1 : w1.fs.procs.get w1.pid =
        some { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } := by
      rw [hpid1, hprocs1]; exact AssocMap.get_set_eq _ _ _
    have hsrc1 : (p.fds.set dst ⟨entry.ofd, false⟩).get src = some entry := by
      rw [AssocMap.get_set_ne p.fds ⟨entry.ofd, false⟩ (show src ≠ dst from hne)]
      exact hsrc
    have hsrc1_ne : w1.fdEntry src ≠ none := by
      have hL : w1.fdEntry src = some entry := by
        simp only [World.fdEntry, hp1, Option.bind_some, hsrc1]
      rw [hL]; exact Option.some_ne_none _
    obtain ⟨w2, h2, hpid2, hprocs2, _hfd2, hof2, hin2⟩ :=
      runOp_close_open hp1 hsrc1
    have hpid2' : w2.pid = w.pid := hpid2.trans hpid1
    have hprocs2' : w2.fs.procs = w.fs.procs.set w.pid
        { p with fds := AssocMap.erase (p.fds.set dst ⟨entry.ofd, false⟩) src } := by
      rw [hpid1, hprocs1] at hprocs2
      rwa [AssocMap.set_set_same] at hprocs2
    have hstep1 : runStep w (.dup2 src dst) = (.ok (), w1) := h1
    have hstep2 : runStep w1 (.close src) = (.ok (), w2) := by
      simp [runStep, hsrc1_ne, h2]
    have hproc2 : w2.fs.procs.get w2.pid =
        some { p with fds := AssocMap.erase (p.fds.set dst ⟨entry.ofd, false⟩) src } := by
      rw [hpid2', hprocs2']; exact AssocMap.get_set_eq _ _ _
    refine ⟨w2, ?_, ?_, ?_, hpid2', hof2.trans hof1, hin2.trans hin1⟩
    · rw [runSteps_ok_cons hstep1, runSteps_ok_cons hstep2]
      rfl
    · simp only [World.fdEntry, hproc2, Option.bind_some,
        AssocMap.get_erase_ne _ (Ne.symm hne), AssocMap.get_set_eq]
    · simp only [World.fdEntry, hproc2, Option.bind_some, AssocMap.get_erase_eq]

/-- One successful `close` step: the process id, open-file table and
inodes are unchanged, the closed descriptor is absent afterwards, and
every other descriptor keeps its entry. -/
theorem closeStep_ok {w after : World} {fd : Fd}
    (h : runStep w (.close fd) = (.ok (), after)) :
    after.pid = w.pid ∧ after.fs.openFiles = w.fs.openFiles ∧
      after.fs.inodes = w.fs.inodes ∧ after.fdEntry fd = none ∧
      (∀ k, k ≠ fd → after.fdEntry k = w.fdEntry k) := by
  cases he : w.fdEntry fd with
  | none =>
    have h' : runStep w (.close fd) = (.ok (), w) := runStep_close_closed he
    rw [h'] at h
    injection h with _ hww
    subst hww
    exact ⟨rfl, rfl, rfl, he, fun _ _ => rfl⟩
  | some entry =>
    cases hp : w.fs.procs.get w.pid with
    | none => simp [World.fdEntry, hp] at he
    | some p =>
      have hsrc : p.fds.get fd = some entry := by
        simp only [World.fdEntry, hp, Option.bind_some] at he
        exact he
      obtain ⟨w1, h1, hpid1, hprocs1, hfd1, hof1, hin1⟩ :=
        runOp_close_open hp hsrc
      have hstep : runStep w (.close fd) = runOp w (.close fd) := by
        simp [runStep, he]
      rw [hstep, h1] at h
      injection h with _ hww
      subst hww
      have hproc1 : w1.fs.procs.get w1.pid =
          some { p with fds := p.fds.erase fd } := by
        rw [hpid1, hprocs1]; exact AssocMap.get_set_eq _ _ _
      refine ⟨hpid1, hof1, hin1, hfd1, fun k hk => ?_⟩
      have hL : w1.fdEntry k = p.fds.get k := by
        simp only [World.fdEntry, hproc1, Option.bind_some,
          AssocMap.get_erase_ne _ hk]
      have hR : w.fdEntry k = p.fds.get k := by
        simp only [World.fdEntry, hp, Option.bind_some]
      rw [hL, hR]

/-- Closing a list of descriptors succeeds exactly when each close
succeeds, and preserves the process id, open-file table and inodes.
Every closed descriptor is absent afterwards, and every other
descriptor keeps its entry. -/
theorem closeEnds_ok {fds : List Fd} {w after : World}
    (h : closeEnds fds w = (.ok (), after)) :
    after.pid = w.pid ∧ after.fs.openFiles = w.fs.openFiles ∧
      after.fs.inodes = w.fs.inodes ∧
      (∀ fd ∈ fds, after.fdEntry fd = none) ∧
      (∀ k, k ∉ fds → after.fdEntry k = w.fdEntry k) := by
  induction fds generalizing w with
  | nil =>
    simp only [closeEnds] at h
    injection h with _ hww
    subst hww
    exact ⟨rfl, rfl, rfl, fun _ hx => by simp at hx, fun _ _ => rfl⟩
  | cons fd rest ih =>
    unfold closeEnds at h
    cases hstep : runStep w (.close fd) with
    | mk res w1 =>
      rw [hstep] at h
      cases res with
      | ok _u =>
        have hrest : closeEnds rest w1 = (.ok (), after) := h
        obtain ⟨hpid1, hof1, hin1, hclosed1, hkeep1⟩ := closeStep_ok hstep
        obtain ⟨hpid2, hof2, hin2, hclosed2, hkeep2⟩ := ih hrest
        refine ⟨hpid2.trans hpid1, hof2.trans hof1, hin2.trans hin1, ?_, ?_⟩
        · intro fd' hmem
          rw [List.mem_cons] at hmem
          cases hmem with
          | inl hfd =>
            rw [hfd]
            by_cases hmem2 : fd ∈ rest
            · exact hclosed2 fd hmem2
            · rw [hkeep2 fd hmem2]; exact hclosed1
          | inr hrest' => exact hclosed2 fd' hrest'
        · intro k hk
          rw [List.mem_cons] at hk
          obtain ⟨hk1, hk2⟩ := not_or.mp hk
          rw [hkeep2 k hk2, hkeep1 k hk1]
      | error _ => unfold andThen at h; cases h
      | blocked => unfold andThen at h; cases h
      | unsupported _ => unfold andThen at h; cases h

/-- A first stage wires only the write end of the first gap: on
descriptor `1` when it is not already there, and the original end is
closed. -/
theorem wireStage_first_ok {w : World} {g : PipeEnds} {entry : FdEntry}
    (hf : w.fdEntry g.writeFd = some entry) (hf1 : g.writeFd ≠ 1) :
    ∃ after : World, wireStage [g] 0 w = (.ok (), after) ∧
      after.fdEntry 1 = some ⟨entry.ofd, false⟩ ∧
      after.fdEntry g.writeFd = none ∧
      after.pid = w.pid ∧ after.fs.openFiles = w.fs.openFiles ∧
      after.fs.inodes = w.fs.inodes := by
  have hdisp : wireStage [g] 0 w =
      runSteps w (if g.writeFd == 1 then [] else [.dup2 g.writeFd 1, .close g.writeFd]) := by
    simp [wireStage, PipelineEnds.readFrom, PipelineEnds.writeTo]
  have hbeq : (g.writeFd == 1) = false := by simp [hf1]
  simp only [hdisp, hbeq, Bool.false_eq_true, if_false]
  obtain ⟨after, hrun, hdst, hsrc, hpid, hof, hin⟩ := runSteps_dupTo hf hf1
  exact ⟨after, hrun, hdst, hsrc, hpid, hof, hin⟩

/-- A last stage wires only the read end of the last gap: on
descriptor `0` when it is not already there, and the original end is
closed. -/
theorem wireStage_last_ok {w : World} {g : PipeEnds} {entry : FdEntry}
    (hr : w.fdEntry g.readFd = some entry) (hr0 : g.readFd ≠ 0) :
    ∃ after : World, wireStage [g] 1 w = (.ok (), after) ∧
      after.fdEntry 0 = some ⟨entry.ofd, false⟩ ∧
      after.fdEntry g.readFd = none ∧
      after.pid = w.pid ∧ after.fs.openFiles = w.fs.openFiles ∧
      after.fs.inodes = w.fs.inodes := by
  have hdisp : wireStage [g] 1 w =
      runSteps w (if g.readFd == 0 then [] else [.dup2 g.readFd 0, .close g.readFd]) := by
    simp [wireStage, PipelineEnds.readFrom, PipelineEnds.writeTo]
  have hbeq : (g.readFd == 0) = false := by simp [hr0]
  simp only [hdisp, hbeq, Bool.false_eq_true, if_false]
  obtain ⟨after, hrun, hdst, hsrc, hpid, hof, hin⟩ := runSteps_dupTo hr hr0
  exact ⟨after, hrun, hdst, hsrc, hpid, hof, hin⟩

/-- A middle stage wires the read end of the preceding gap and the
write end of the following gap through `planStageWire`. Given the
two ends and their entries in the stage's world, distinctness of the
ends and a write end other than `0` — both supplied by
`wirePipes_order` for ends allocated by `wirePipes` — the stage is
wired exactly as `runSteps_planStageWire` states. -/
theorem wireStage_middle_ok {w : World} {gaps : List PipeEnds} {stage : Nat}
    {r f : Fd} {input output : FdEntry}
    (hread : PipelineEnds.readFrom gaps stage = some r)
    (hwrite : PipelineEnds.writeTo gaps stage = some f)
    (hr : w.fdEntry r = some input) (hf : w.fdEntry f = some output)
    (hne : r ≠ f) (hf0 : f ≠ 0) :
    ∃ after : World,
      wireStage gaps stage w = (.ok (), after) ∧ StageWired w after r f input output := by
  obtain ⟨after, hwired⟩ := runSteps_planStageWire hr hf hne hf0
  refine ⟨after, ?_, hwired⟩
  have hdisp : wireStage gaps stage w = runSteps w (planStageWire r f) := by
    simp [wireStage, hread, hwrite]
  rw [hdisp]
  exact hwired.run

end BashLean.Semantics
