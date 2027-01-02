import BashLean.Semantics.PipelineWire

/-!
# Wiring a pipeline stage in a child process

Fork a copy of the current process and switch to it before installing
descriptors. The other processes keep their descriptor tables. Exiting at
this point restores the original process table, even when several other
processes were already present. The shared lock table can change.

For an arbitrary number of gaps, the allocator itself supplies the
source entries and their order for each stage of the pipeline.
-/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

private theorem erase_set {α : Type} (m : AssocMap Pid α) (k : Pid) (v : α) :
    (m.set k v).erase k = m.erase k := by
  simp only [AssocMap.set, AssocMap.erase, List.filter_cons, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  exact AssocMap.erase_erase m k

/-- A descriptor plan may update the current process record. Removing it
leaves exactly the original list of other processes, in the same order. -/
structure DescriptorFrame (w after : World) : Prop where
  pid : after.pid = w.pid
  image : after.toProcessImage = w.toProcessImage
  inactive : after.inactive = w.inactive
  path : after.defaultPath = w.defaultPath
  others : after.fs.procs.erase w.pid = w.fs.procs.erase w.pid
  live : (∃ p, w.fs.procs.get w.pid = some p) → ∃ q, after.fs.procs.get after.pid = some q
  files : after.fs.openFiles = w.fs.openFiles
  inodes : after.fs.inodes = w.fs.inodes
  pipes : after.pipes = w.pipes

private theorem DescriptorFrame.refl (w : World) : DescriptorFrame w w :=
  ⟨rfl, rfl, rfl, rfl, rfl, id, rfl, rfl, rfl⟩

private theorem DescriptorFrame.trans {w a b : World}
    (x : DescriptorFrame w a) (y : DescriptorFrame a b) : DescriptorFrame w b :=
  ⟨y.pid.trans x.pid, y.image.trans x.image, y.inactive.trans x.inactive,
    y.path.trans x.path, by rw [← x.pid, y.others, x.pid, x.others],
    fun h => y.live (x.live h), y.files.trans x.files, y.inodes.trans x.inodes,
    y.pipes.trans x.pipes⟩

private theorem runOp_frame {w v : World} {op : PosixOp} {p : ProcState}
    {res : Result Unit} (run : runOp w op = (res, v))
    (table : v.fs.procs = w.fs.procs.set w.pid p)
    (files : v.fs.openFiles = w.fs.openFiles) (inodes : v.fs.inodes = w.fs.inodes)
    (plain : w.pipeOp? op = none) : DescriptorFrame w v := by
  have ctx : (runOp w op).2 = { w with fs := (runOp w op).2.fs } := by
    change (w.syscall op).2 = { w with fs := (w.syscall op).2.fs }
    simp only [World.syscall, plain]
    split
    · rfl
    unfold World.linux
    split <;> rfl
  rw [run] at ctx
  change v = { w with fs := v.fs } at ctx
  rw [ctx]
  exact ⟨rfl, rfl, rfl, rfl, by simp only [table, erase_set],
    fun _ => ⟨p, by simp only [table, AssocMap.get_set_eq]⟩, files, inodes, rfl⟩

private theorem dup2_frame (w : World) (src dst : Fd) :
    DescriptorFrame w (runStep w (.dup2 src dst)).2 := by
  simp only [runStep]
  cases hs : w.fdEntry src with
  | none =>
    rw [runOp_dup2_bad_source hs]
    exact .refl w
  | some e =>
    cases hp : w.fs.procs.get w.pid with
    | none => simp [World.fdEntry, hp] at hs
    | some p =>
      simp only [World.fdEntry, hp, Option.bind_some] at hs
      by_cases eq : src = dst
      · subst dst
        rw [runOp_dup2_self hp hs]
        exact .refl w
      obtain ⟨v, run, _, _, table, files, inodes⟩ := runOp_dup2_replace hp hs eq
      rw [run]
      exact runOp_frame run table files inodes rfl

private theorem close_frame (w : World) (fd : Fd) :
    DescriptorFrame w (runStep w (.close fd)).2 := by
  cases hf : w.fdEntry fd with
  | none =>
    rw [runStep_close_closed hf]
    exact .refl w
  | some e =>
    simp only [runStep, hf, reduceCtorEq, ↓reduceIte]
    cases hp : w.fs.procs.get w.pid with
    | none => simp [World.fdEntry, hp] at hf
    | some p =>
      simp only [World.fdEntry, hp, Option.bind_some] at hf
      obtain ⟨v, run, _, table, _, files, inodes⟩ := runOp_close_open hp hf
      rw [run]
      exact runOp_frame run table files inodes rfl

/-- Within the process table, copies and closes can change only the
caller's record, even when the plan stops at a failed copy. Closing
or replacing a descriptor may release locks. -/
theorem runSteps_descriptorFrame (w : World) (steps : List RedirStep)
    (onlyFds : ∀ path flags targets, RedirStep.open path flags targets ∉ steps) :
    DescriptorFrame w (runSteps w steps).2 := by
  induction steps generalizing w with
  | nil => exact .refl w
  | cons s ss ih =>
    have first : DescriptorFrame w (runStep w s).2 := by
      cases s with
      | «open» path flags targets => exact False.elim (onlyFds path flags targets (.head _))
      | dup2 a b => exact dup2_frame w a b
      | close fd => exact close_frame w fd
    rw [runSteps_cons]
    cases h : runStep w s with
    | mk r v =>
      rw [h] at first
      cases r with
      | ok =>
        exact first.trans (ih v (fun path flags targets mem =>
          onlyFds path flags targets (List.mem_cons_of_mem _ mem)))
      | _ => exact first

theorem StageWired.frame {w after : World} {r f : Fd} {x y : FdEntry}
    (wired : StageWired w after r f x y) : DescriptorFrame w after := by
  have h := runSteps_descriptorFrame w (planStageWire r f) (by
    intro path flags targets
    unfold planStageWire
    split <;> split <;> simp)
  rw [wired.run] at h
  exact h

/-- Wiring preserves the frame at every stage, even for invalid
source descriptors. -/
theorem wireStage_frame (gaps : List PipeEnds) (i : Nat) (w : World) :
    DescriptorFrame w (wireStage gaps i w).2 := by
  unfold wireStage
  split
  · apply runSteps_descriptorFrame
    intro path flags targets
    unfold planStageWire
    split <;> split <;> simp
  · apply runSteps_descriptorFrame
    intro path flags targets
    split <;> simp
  · apply runSteps_descriptorFrame
    intro path flags targets
    split <;> simp
  · exact .refl w

private theorem le_foldl_max {a : Nat} (xs : List Nat) (z : Nat)
    (h : a ≤ z ∨ a ∈ xs) : a ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => exact h.resolve_right (List.not_mem_nil)
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    rw [List.mem_cons] at h
    rcases h with le | eq | mem
    · exact .inl (Nat.le_trans le (Nat.le_max_left _ _))
    · exact .inl (eq ▸ Nat.le_max_right _ _)
    · exact .inr mem

private theorem erase_unused {α : Type} {m : AssocMap Pid α} {k : Pid}
    (h : k ∉ m.keys) : m.erase k = m := by
  apply List.filter_eq_self.mpr
  intro x hx
  exact bne_iff_ne.mpr fun e => h (e ▸ List.mem_map_of_mem (f := Prod.fst) hx)

/-- A fresh child before its first descriptor operation. The parent
stays in the process table and its image is saved for a later switch. -/
structure StageFork (w child : World) : Prop where
  start : ∃ a, forkStage w = (.ok child.pid, a) ∧
    OS.step w .fork (.ok child.pid) [.fork w.pid (.ok child.pid)] a ∧
    OS.step a (.switchTo child.pid) (.ok ()) [.switchTo w.pid child.pid (.ok ())] child
  parent : ∃ p, w.fs.procs.get w.pid = some p
  fresh : ∀ k ∈ w.fs.procs.keys, k < child.pid
  copy : child.fs.procs.get child.pid = w.fs.procs.get w.pid
  others : child.fs.procs.erase child.pid = w.fs.procs
  image : child.toProcessImage = w.toProcessImage
  saved : child.inactive = (w.inactive.erase child.pid).set w.pid w.toProcessImage
  path : child.defaultPath = w.defaultPath
  files : child.fs.openFiles = w.fs.openFiles
  inodes : child.fs.inodes = w.fs.inodes
  pipes : child.pipes = w.pipes

/-- No premise about the allocator or suspended images is needed.
The new PID is greater than every existing process key. -/
theorem forkStage_start {w : World} {p : ProcState} (hp : w.fs.procs.get w.pid = some p) :
    ∃ child, StageFork w child := by
  let c := w.fs.procs.keys.foldl max 0 + 1
  have fresh (k : Pid) (hk : k ∈ w.fs.procs.keys) : k < c :=
    Nat.lt_succ_of_le (le_foldl_max _ _ (.inr hk))
  have unused : c ∉ w.fs.procs.keys := fun h => (Nat.lt_irrefl c) (fresh c h)
  have ne := Nat.ne_of_lt (fresh w.pid (AssocMap.mem_keys_of_get_some hp))
  let a := { w with fs := w.fs.setProc c p, inactive := w.inactive.set c w.toProcessImage }
  let child := { a with pid := c, inactive := (a.inactive.erase c).set w.pid w.toProcessImage }
  have fork : forkStage w = (.ok c, a) := by simp only [forkStage, World.fork, hp]; rfl
  have step : OS.step w .fork (.ok c) [.fork w.pid (.ok c)] a := by
    unfold forkStage at fork
    simp [OS.step, OS.run, observe, fork]
  obtain ⟨hc, hw, files, saved⟩ := forkStage_shares hp step
  have switch : OS.step a (.switchTo c) (.ok ()) [.switchTo w.pid c (.ok ())] child := by
    have active : a.pid = w.pid := rfl
    simp only [OS.step, OS.run, observe, World.resume, active, beq_eq_false_iff_ne.mpr ne.symm,
      Bool.false_eq_true, ↓reduceIte, hc, hw, saved]
    rfl
  refine ⟨child, ⟨a, fork, step, switch⟩, ⟨p, hp⟩, fresh, hc.trans hp.symm, ?_,
    rfl, ?_, rfl, files, rfl, rfl⟩
  · change (w.fs.procs.set c p).erase c = _
    rw [erase_set, erase_unused unused]
  · simp only [child, a, erase_set]

private theorem closeAll_tables (s : FSState) (pid : Pid) (fds : List Fd) :
    (closeAll s pid fds).procs.erase pid = s.procs.erase pid ∧
    (closeAll s pid fds).openFiles = s.openFiles ∧
    (closeAll s pid fds).inodes = s.inodes := by
  induction fds generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons fd fds ih =>
    let next := match s.procs.get pid with
      | some p => (closeFdInState s pid p fd).getD s
      | none => s
    have first : next.procs.erase pid = s.procs.erase pid ∧
        next.openFiles = s.openFiles ∧ next.inodes = s.inodes := by
      unfold next
      split
      · unfold closeFdInState
        split
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨erase_set _ _ _, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    obtain ⟨ps, ofds, inos⟩ := ih next
    exact ⟨ps.trans first.1, ofds.trans first.2.1, inos.trans first.2.2⟩

/-- After the child exits, all original process and descriptor records
are back. An arbitrary initial world may have stale suspended images
at either the new PID or the active parent's PID. -/
structure StageReturn (w back : World) (child : Pid) : Prop where
  pid : back.pid = w.pid
  image : back.toProcessImage = w.toProcessImage
  inactive : back.inactive = (w.inactive.erase child).erase w.pid
  path : back.defaultPath = w.defaultPath
  procs : back.fs.procs = w.fs.procs
  files : back.fs.openFiles = w.fs.openFiles
  inodes : back.fs.inodes = w.fs.inodes
  pipes : back.pipes = w.pipes

variable {w child after : World} {r f : Fd} {x y : FdEntry}

/-- The child cannot replace any existing process record, including
one belonging to an already suspended sibling. -/
theorem StageFork.keep_process (started : StageFork w child)
    (frame : DescriptorFrame child after) {k : Pid} {p : ProcState}
    (hp : w.fs.procs.get k = some p) : after.fs.procs.get k = some p := by
  have ne := Nat.ne_of_lt (started.fresh k (AssocMap.mem_keys_of_get_some hp))
  rw [← AssocMap.get_erase_ne _ ne, frame.others, started.others, hp]

/-- Exit to the parent after any sequence satisfying the descriptor
frame, including a plan that stopped after an unsuccessful copy. -/
theorem StageFork.exit_frame (started : StageFork w child)
    (frame : DescriptorFrame child after) (status : UInt8) :
    ∃ back, OS.step after (.exitTo w.pid status) (.ok ())
      [.exitTo child.pid w.pid status (.ok ())] back ∧ StageReturn w back child.pid := by
  obtain ⟨p, hp⟩ := started.parent
  have ne : w.pid ≠ child.pid :=
    Nat.ne_of_lt (started.fresh w.pid (AssocMap.mem_keys_of_get_some hp))
  have rest : after.fs.procs.erase child.pid = w.fs.procs :=
    frame.others.trans started.others
  have parent := started.keep_process frame hp
  have saved : after.inactive.get w.pid = some w.toProcessImage := by
    rw [frame.inactive, started.saved, AssocMap.get_set_eq]
  obtain ⟨q, live⟩ := frame.live ⟨p, started.copy.trans hp⟩
  rw [frame.pid] at live
  let s := closeAll after.fs child.pid q.fds.keys
  let back := { after with
    pid := w.pid
    toProcessImage := w.toProcessImage
    fs := { s with procs := s.procs.erase child.pid }
    inactive := after.inactive.erase w.pid }
  obtain ⟨ps, files, inos⟩ := closeAll_tables after.fs child.pid q.fds.keys
  refine ⟨back, ?_, rfl, rfl, ?_, frame.path.trans started.path,
    ps.trans rest, files.trans (frame.files.trans started.files),
    inos.trans (frame.inodes.trans started.inodes), frame.pipes.trans started.pipes⟩
  · simp only [OS.step, OS.run, observe, World.resume, frame.pid, beq_eq_false_iff_ne.mpr ne,
      Bool.false_eq_true, ↓reduceIte, saved, parent, live]
    rfl
  · change after.inactive.erase w.pid = _
    rw [frame.inactive, started.saved, erase_set]

theorem StageFork.exit_wired (started : StageFork w child)
    (wired : StageWired child after r f x y) (status : UInt8) :
    ∃ back, OS.step after (.exitTo w.pid status) (.ok ())
      [.exitTo child.pid w.pid status (.ok ())] back ∧ StageReturn w back child.pid :=
  started.exit_frame wired.frame status

/-- In a world where every suspended image refers to a live process
and the active process is absent from that map, even the list of
suspended images is restored exactly. -/
theorem StageFork.restore_inactive {back : World} (started : StageFork w child)
    (returned : StageReturn w back child.pid) (active : w.pid ∉ w.inactive.keys)
    (live : ∀ k ∈ w.inactive.keys, k ∈ w.fs.procs.keys) : back.inactive = w.inactive := by
  have absent : child.pid ∉ w.inactive.keys :=
    fun h => Nat.lt_irrefl _ (started.fresh _ (live _ h))
  rw [returned.inactive, erase_unused absent, erase_unused active]

theorem StageReturn.fdEntry {back : World} {c : Pid} (returned : StageReturn w back c)
    (fd : Fd) : back.fdEntry fd = w.fdEntry fd := by
  rw [World.fdEntry, returned.procs, returned.pid, World.fdEntry]

/-- Supply the source entries in the parent. Forking, scheduling
and setting up the child require no additional success premises. -/
theorem forkStage_wire (hr : w.fdEntry r = some x) (hf : w.fdEntry f = some y)
    (ne : r ≠ f) (safe : f ≠ 0) :
    ∃ c v, StageFork w c ∧ StageWired c v r f x y := by
  cases hp : w.fs.procs.get w.pid with
  | none => simp [World.fdEntry, hp] at hr
  | some p =>
    obtain ⟨c, started⟩ := forkStage_start hp
    have same (fd : Fd) : c.fdEntry fd = w.fdEntry fd := by
      rw [World.fdEntry, World.fdEntry, started.copy]
    obtain ⟨v, wired⟩ := runSteps_planStageWire ((same r).trans hr) ((same f).trans hf) ne safe
    exact ⟨c, v, started, wired⟩

/-- The model has no descriptor limit. A live caller can allocate all
gaps, including when its descriptor table already has holes. -/
theorem wirePipes_of_caller {p : ProcState} (hp : w.fs.procs.get w.pid = some p)
    (count : Nat) : ∃ gaps parent, wirePipes count w = (.ok gaps, parent) ∧
    ∃ q, parent.fs.procs.get parent.pid = some q := by
  induction count generalizing w p with
  | zero => exact ⟨[], w, rfl, p, hp⟩
  | succ n ih =>
    obtain ⟨a, r, f, step, _⟩ := World.makePipe_eq false false hp
    have alloc := World.makePipe_allocation hp step
    have live : ∃ q, a.fs.procs.get a.pid = some q := by
      rw [alloc.pid, alloc.procs, AssocMap.get_set_eq]
      exact ⟨_, rfl⟩
    obtain ⟨_, hq⟩ := live
    obtain ⟨gs, parent, rest, active⟩ := ih hq
    exact ⟨⟨r, f⟩ :: gs, parent, by simp only [wirePipes, step, rest], active⟩

/-- Later allocations preserve earlier descriptor entries. The descriptor
numbers need not be consecutive, but each gap allocates two successive
open-file description numbers. -/
theorem wirePipes_entries {count : Nat} {w parent : World} {gaps : List PipeEnds}
    (h : wirePipes count w = (.ok gaps, parent)) :
    (∀ k e, w.fdEntry k = some e → parent.fdEntry k = some e) ∧
    ∀ (i : Nat) (hi : i < gaps.length),
      (gaps[i]'hi).readFd < (gaps[i]'hi).writeFd ∧
      parent.fdEntry (gaps[i]'hi).readFd = some ⟨w.fs.nextOfd + 2 * i, false⟩ ∧
      parent.fdEntry (gaps[i]'hi).writeFd = some ⟨w.fs.nextOfd + 2 * i + 1, false⟩ := by
  induction count generalizing w gaps with
  | zero =>
    simp only [wirePipes] at h
    cases h
    simp
  | succ n ih =>
    obtain ⟨r, f, a, rest, first, later, rfl⟩ := wirePipes_succ_decomp h
    cases hp : w.fs.procs.get w.pid with
    | none => rw [World.makePipe_missing false false hp] at first; cases first
    | some p =>
      have alloc := World.makePipe_allocation hp first
      obtain ⟨keep, tail⟩ := ih later
      refine ⟨fun k e he => keep k e (alloc.keep_fd he), ?_⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
        refine ⟨alloc.ordered, keep _ _ ?_, keep _ _ ?_⟩
        · rw [alloc.fdEntry, ite_eq_right (Nat.ne_of_lt alloc.ordered), ite_eq_left rfl]
        · rw [alloc.fdEntry, ite_eq_left rfl]
      | succ i =>
        have lt : i < rest.length := Nat.lt_of_succ_lt_succ hi
        have shift : w.fs.nextOfd + 2 * (i + 1) = a.fs.nextOfd + 2 * i := by
          rw [alloc.ofd]; omega
        simpa only [List.getElem_cons_succ, shift] using tail i lt

/-- The two entries of gap `i` name the reader and writer of the same
empty pipe. Later allocations preserve this record. -/
theorem wirePipes_queues {count : Nat} {parent : World} {gaps : List PipeEnds}
    (h : wirePipes count w = (.ok gaps, parent)) :
    (∀ k, k < w.fs.nextIno → parent.pipes.get k = w.pipes.get k) ∧
    ∀ i, i < count → parent.pipes.get (w.fs.nextIno + i) =
      some ⟨w.fs.nextOfd + 2 * i, w.fs.nextOfd + 2 * i + 1, []⟩ := by
  induction count generalizing w gaps with
  | zero =>
    simp only [wirePipes] at h
    cases h
    simp
  | succ n ih =>
    obtain ⟨r, f, a, rest, first, later, rfl⟩ := wirePipes_succ_decomp h
    cases hp : w.fs.procs.get w.pid with
    | none => rw [World.makePipe_missing false false hp] at first; cases first
    | some p =>
      have alloc := World.makePipe_allocation hp first
      obtain ⟨keep, tail⟩ := ih later
      constructor
      · intro k lt
        rw [keep k (by rw [alloc.ino]; omega), alloc.pipes,
          AssocMap.get_set_ne _ _ (Nat.ne_of_lt lt)]
      intro i hi
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero]
        rw [keep _ (by rw [alloc.ino]; omega), alloc.pipes, AssocMap.get_set_eq]
      | succ i =>
        have q := tail i (Nat.lt_of_succ_lt_succ hi)
        rw [alloc.ino, alloc.ofd] at q
        rw [show w.fs.nextIno + (i + 1) = w.fs.nextIno + 1 + i by omega,
          show w.fs.nextOfd + 2 * (i + 1) = w.fs.nextOfd + 2 + 2 * i by omega]
        exact q

/-- The two sources selected by a middle stage are open, distinct,
and ordered. The write source is above both standard descriptors. -/
theorem wirePipes_middle {count : Nat} {w parent : World} {gaps : List PipeEnds}
    (h : wirePipes count w = (.ok gaps, parent)) {i : Nat}
    (pos : 0 < i) (lt : i < gaps.length) :
    ∃ r f, PipelineEnds.readFrom gaps i = some r ∧
      PipelineEnds.writeTo gaps i = some f ∧
      parent.fdEntry r = some ⟨w.fs.nextOfd + 2 * (i - 1), false⟩ ∧
      parent.fdEntry f = some ⟨w.fs.nextOfd + 2 * i + 1, false⟩ ∧ r < f ∧ 1 < f := by
  have prev : i - 1 < gaps.length := by omega
  have entries := (wirePipes_entries h).2
  obtain ⟨l, hr, _⟩ := entries (i - 1) prev
  obtain ⟨u, _, hf⟩ := entries i lt
  have mid := wirePipes_order h (i - 1) prev i lt (by omega)
  refine ⟨gaps[i - 1].readFd, gaps[i].writeFd, ?_, ?_, hr, hf, ?_, ?_⟩
  · simp [PipelineEnds.readFrom, Nat.ne_of_gt pos, List.getElem?_eq_getElem prev]
  · simp [PipelineEnds.writeTo, List.getElem?_eq_getElem lt]
  · exact Nat.lt_trans l (Nat.lt_trans mid u)
  · exact Nat.lt_of_le_of_lt (Nat.zero_lt_of_lt mid) u

private theorem installOne {fd : Fd} {o : OpenFileId}
    (h : w.fdEntry fd = some ⟨o, false⟩) (dst : Fd) :
    ∃ v, runSteps w (if fd == dst then [] else [.dup2 fd dst, .close fd]) = (.ok (), v) ∧
      v.fdEntry dst = some ⟨o, false⟩ := by
  by_cases ne : fd = dst
  · subst fd
    exact ⟨w, by simp [runSteps], h⟩
  obtain ⟨v, run, atDst, _⟩ := runSteps_dupTo h ne
  exact ⟨v, by simpa [ne] using run, atDst⟩

private theorem wireStage_allocated {count i : Nat} {gaps : List PipeEnds} {parent : World}
    (pipes : wirePipes count w = (.ok gaps, parent)) (start : StageFork parent child)
    (bound : i ≤ count) :
    ∃ v, wireStage gaps i child = (.ok (), v) ∧
      (0 < i → v.fdEntry 0 = some ⟨w.fs.nextOfd + 2 * (i - 1), false⟩) ∧
      (i < count → v.fdEntry 1 = some ⟨w.fs.nextOfd + 2 * i + 1, false⟩) := by
  have same (fd : Fd) : child.fdEntry fd = parent.fdEntry fd := by
    rw [World.fdEntry, World.fdEntry, start.copy]
  have len := (wirePipes_ok pipes).1
  have entries := (wirePipes_entries pipes).2
  by_cases last : i = count
  · subst i
    have noWrite : PipelineEnds.writeTo gaps count = none := by
      simp [PipelineEnds.writeTo, List.getElem?_eq_none (show gaps.length ≤ count by omega)]
    by_cases zero : count = 0
    · rw [zero] at noWrite ⊢
      exact ⟨child, by simp [wireStage, PipelineEnds.readFrom, noWrite], by simp, by simp⟩
    have prev : count - 1 < gaps.length := by omega
    have hr := (entries (count - 1) prev).2.1
    obtain ⟨v, run, atDst⟩ := installOne ((same _).trans hr) 0
    refine ⟨v, ?_, fun _ => atDst, by simp⟩
    simpa [wireStage, PipelineEnds.readFrom, zero, List.getElem?_eq_getElem prev,
      noWrite] using run
  have lt : i < gaps.length := by omega
  by_cases zero : i = 0
  · subst i
    have hf := (entries 0 lt).2.2
    obtain ⟨v, run, atDst⟩ := installOne ((same _).trans hf) 1
    refine ⟨v, ?_, by simp, fun _ => atDst⟩
    simpa [wireStage, PipelineEnds.readFrom, PipelineEnds.writeTo,
      List.getElem?_eq_getElem lt] using run
  obtain ⟨r, f, read, write, hr, hf, rf, high⟩ := wirePipes_middle pipes (by omega : 0 < i) lt
  obtain ⟨v, run, wired⟩ := wireStage_middle_ok read write ((same r).trans hr)
    ((same f).trans hf) (Nat.ne_of_lt rf) (Nat.ne_of_gt (Nat.zero_lt_of_lt high))
  exact ⟨v, run, fun _ => by simp [wired.stdin], fun _ => by simp [wired.stdout]⟩

/-- Allocate once. Each stage, considered separately, can be wired in a
fresh child of the allocating parent and exit back to it. For every
adjacent gap the stage gets exactly the corresponding description on
standard input or output. A single stage needs no moves. -/
theorem wirePipes_fork_stage {p : ProcState} (hp : w.fs.procs.get w.pid = some p)
    (count : Nat) :
    ∃ gaps parent c, wirePipes count w = (.ok gaps, parent) ∧ StageFork parent c ∧
      ∀ i, i ≤ count → ∃ v, wireStage gaps i c = (.ok (), v) ∧
        (0 < i → v.fdEntry 0 = some ⟨w.fs.nextOfd + 2 * (i - 1), false⟩) ∧
        (i < count → v.fdEntry 1 = some ⟨w.fs.nextOfd + 2 * i + 1, false⟩) ∧
        ∀ status : UInt8, ∃ back, OS.step v (.exitTo parent.pid status) (.ok ())
          [.exitTo c.pid parent.pid status (.ok ())] back ∧ StageReturn parent back c.pid := by
  obtain ⟨gaps, parent, pipes, q, hq⟩ := wirePipes_of_caller hp count
  obtain ⟨c, start⟩ := forkStage_start hq
  refine ⟨gaps, parent, c, pipes, start, ?_⟩
  intro i bound
  obtain ⟨v, run, input, output⟩ := wireStage_allocated pipes start bound
  have frame := wireStage_frame gaps i c
  rw [run] at frame
  exact ⟨v, run, input, output, start.exit_frame frame⟩

end BashLean.Semantics
