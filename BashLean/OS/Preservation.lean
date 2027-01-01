import BashLean.OS.Step
import BashLean.PosixFS.Proofs.Invariants

/-! # Filesystem preservation across shell-facing kernel transitions -/

namespace BashLean.OS

open PosixFS

theorem anonymousInode_wf {s : FSState} (h : s.WF) (p : ProcState) :
    (anonymousInode s p).WF := by
  let t := anonymousInode s p
  have keep : ∀ i n, s.inodes.get i = some n → t.inodes.get i = some n := by
    intro i n hi
    exact (AssocMap.get_set_ne _ _ (Nat.ne_of_lt (h.inodes_wf i n hi).2.2)).trans hi
  have live : ∀ i, (s.inodes.get i).isSome → (t.inodes.get i).isSome := by
    intro i hi
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hi
    exact Option.isSome_iff_exists.mpr ⟨n, keep i n hn⟩
  have dirs : ∀ i n, n.kind = ObjKind.dir → (t.inodes.get i = some n ↔ s.inodes.get i = some n) := by
    intro i n hd
    refine ⟨fun ht => ?_, keep i n⟩
    simp only [t, anonymousInode, AssocMap.get_set_cases] at ht
    split at ht
    · cases ht
      cases hd
    · exact ht
  have parent : ∀ i q, t.IsDirWithParent i q ↔ s.IsDirWithParent i q := by
    intro i q
    simp only [FSState.IsDirWithParent, dirs _ ⟨.dir,_,_,_,_,_,_,_,_⟩ rfl]
  have entry : ∀ d name c, t.HasDirEntry d name c → s.HasDirEntry d name c := by
    intro d name c
    simp only [FSState.HasDirEntry, dirs _ ⟨.dir,_,_,_,_,_,_,_,_⟩ rfl, imp_self]
  refine
    { clock_valid := h.clock_valid
      root_exists := ?_
      inodes_wf := ?_
      entries_wf := ?_
      dir_single_parent := ?_
      named_dir_parent_agrees := ?_
      dir_parent_exists := ?_
      dir_acyclic := ?_
      ofds_wf := ?_
      procs_wf := ?_
      locks_wf := fun e he => live _ (h.locks_wf e he)
      locks_consistent := h.locks_consistent }
  · obtain ⟨m,u,g,es,a,b,c,x,hr⟩ := h.root_exists
    exact ⟨m,u,g,es,a,b,c,x,keep _ _ hr⟩
  · intro i n hi
    simp only [anonymousInode, AssocMap.get_set_cases] at hi
    split at hi
    · rename_i he
      subst i
      cases hi
      have ht : Timestamp.valid ⟨1, 0⟩ := by unfold Timestamp.valid NSEC_PER_SEC; decide
      exact ⟨True.intro, ⟨ht, ht, ht⟩, Nat.lt_succ_self _⟩
    · obtain ⟨hk, ht, hl⟩ := h.inodes_wf i n hi
      exact ⟨hk, ht, Nat.lt_succ_of_lt hl⟩
  · intro d name c he
    obtain ⟨hv, hl⟩ := h.entries_wf d name c (entry _ _ _ he)
    exact ⟨hv, live c hl⟩
  · rintro a x b y c ha hb ⟨q, hq⟩
    exact h.dir_single_parent a x b y c (entry _ _ _ ha) (entry _ _ _ hb)
      ⟨q, (parent _ _).mp hq⟩
  · intro d n c q he hq
    exact h.named_dir_parent_agrees d n c q (entry _ _ _ he) ((parent _ _).mp hq)
  · intro c q hq
    exact live q (h.dir_parent_exists c q ((parent _ _).mp hq))
  · obtain ⟨depth, hd⟩ := h.dir_acyclic
    exact ⟨depth, fun c q hn hq => hd c q hn ((parent _ _).mp hq)⟩
  · intro id ofd ho
    obtain ⟨hl, hi⟩ := h.ofds_wf id ofd ho
    exact ⟨hl, live _ hi⟩
  · intro pid proc hp
    obtain ⟨⟨q, hq⟩, hfd⟩ := h.procs_wf pid proc hp
    exact ⟨⟨q, (parent _ _).mpr hq⟩, hfd⟩

theorem attachEnd_wf {s : FSState} {pid : Pid} {p : ProcState} (h : s.WF)
    (hp : s.procs.get pid = some p) (ofd : OpenFileDesc) (clo : Bool)
    (hi : (s.inodes.get ofd.ino).isSome) : (attachEnd s pid p ofd clo).1.WF := by
  have ho := FSState.allocOfd_wf h ofd hi
  exact FSState.allocFd_wf ho (oid := s.nextOfd)
    (slot := lowestFreeFdFrom p.fds 0 (p.fds.length + 1)) clo hp
    (by simp [AssocMap.get_set_eq])

theorem World.makePipe_wf {w : World} (h : w.fs.WF) (clo nb : Bool) :
    (w.makePipe clo nb).2.fs.WF := by
  unfold makePipe
  split
  · exact h
  · rename_i p hp
    let input : OpenFileDesc := ⟨w.fs.nextIno, 0, true, false, false, 0, nb, false⟩
    have hi : ((anonymousInode w.fs p).inodes.get w.fs.nextIno).isSome := by
      simp [anonymousInode]
    have hr := attachEnd_wf (anonymousInode_wf h p) (pid := w.pid) hp input clo hi
    dsimp only
    split
    · exact h
    · rename_i q hq
      exact attachEnd_wf hr (pid := w.pid) hq
        { input with canRead := false, canWrite := true } clo hi

theorem closeAll_wf (pid : Pid) (fds : List Fd) (s : FSState) (h : s.WF) :
    (closeAll s pid fds).WF := by
  induction fds generalizing s with
  | nil => exact h
  | cons fd rest ih =>
    unfold closeAll
    rw [List.foldl_cons]
    apply ih
    split
    · rename_i p hp
      cases hc : closeFdInState s pid p fd with
      | none => exact h
      | some _ => exact Proofs.closeFdInState_wf h hp hc
    · exact h

theorem eraseProcess_wf {s : FSState} (h : s.WF) (pid : Pid) :
    ({ s with procs := s.procs.erase pid }).WF := by
  refine { h with procs_wf := ?_ }
  intro i p hp
  simp only [AssocMap.get_erase_cases] at hp
  split at hp
  · contradiction
  · exact h.procs_wf _ _ hp

theorem World.resume_wf {w : World} (h : w.fs.WF) (pid : Pid) (exiting : Bool) :
    (w.resume pid exiting).2.fs.WF := by
  unfold resume
  split
  · split <;> exact h
  · split
    · cases exiting
      · exact h
      · exact eraseProcess_wf (closeAll_wf _ _ _ h) _
    · exact h

theorem World.linux_wf {w : World} (h : w.fs.WF) (op : PosixOp) :
    (w.linux op).2.fs.WF := by
  unfold linux
  split
  · rename_i s r tail he
    exact Proofs.evalOp_preserves_wf (prof := .linux) (pid := w.pid) (op := op)
      (res := r) h (by rw [he]; exact List.Mem.head _)
  all_goals exact h

theorem World.syscall_wf {w : World} (h : w.fs.WF) (op : PosixOp) :
    (w.syscall op).2.fs.WF := by
  unfold syscall
  split
  · exact h
  · exact h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact h
    · exact World.linux_wf h _

theorem OS.run_preserves_wf {α : Type} (w : World) (req : Request α) (h : w.fs.WF) :
    (OS.run w req).2.2.fs.WF := by
  cases req with
  | noop => exact h
  | syscall op => exact World.syscall_wf h op
  | fork =>
    change w.fork.2.fs.WF
    unfold World.fork
    split
    · exact h
    · rename_i p hp
      obtain ⟨hc, hf⟩ := h.procs_wf _ _ hp
      exact FSState.setProc_wf h _ p hc hf
  | switchTo pid => exact World.resume_wf h pid false
  | exitTo pid _ => exact World.resume_wf h pid true
  | pipe clo nb => exact World.makePipe_wf h clo nb
  | execve path argv env =>
    change (w.execve path argv env).2.fs.WF
    unfold World.execve
    split
    · exact h
    · exact Proofs.closeCloexecFds_wf h w.pid

theorem OS.step_preserves_wf {α : Type} {w w' : World} {req : Request α}
    {res : Result α} {events : List Event}
    (h : w.fs.WF) (hs : OS.step w req res events w') : w'.fs.WF := by
  have hr := OS.run_preserves_wf w req h
  unfold OS.step at hs
  rw [hs] at hr
  exact hr

end BashLean.OS
