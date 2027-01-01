-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Core.State
import BashLean.PosixFS.Semantics.Ops
import BashLean.PosixFS.Semantics.Crash
import BashLean.PosixFS.Proofs.Hoare
import BashLean.PosixFS.Proofs.Invariants

/-!
# Forward-Simulation Refinement, Crash Refinement, and Conformance Obligations

Provides the non-circular refinement interface so downstream filesystem
implementations (such as `false9`'s `MemFs`) can prove full conformance against
`BashLean.PosixFS.StepPosix` and `BashLean.PosixFS.CrashStep` without relying on runtime tests.
-/

namespace BashLean.PosixFS.Conformance

/-! ## Finite Trace Relations -/

structure TraceEvent where
  pid : Pid
  op  : PosixOp
  res : PosixResult
  deriving DecidableEq, Repr

inductive StepsPosix (prof : OsProfile) : FSState → List TraceEvent → FSState → Prop where
  | nil  (s : FSState) : StepsPosix prof s [] s
  | cons {s₁ s₂ s₃ : FSState} {ev : TraceEvent} {evs : List TraceEvent} :
      StepPosix prof s₁ ev.pid ev.op ev.res s₂ →
      StepsPosix prof s₂ evs s₃ →
      StepsPosix prof s₁ (ev :: evs) s₃

/-! ## Abstract Implementation Signature & Forward Simulation -/

structure ImplPosix (S : Type) where
  init : S
  step : S → Pid → PosixOp → PosixResult → S → Prop

inductive ImplStepsPosix {S : Type} (impl : ImplPosix S) :
    S → List TraceEvent → S → Prop where
  | nil  (s : S) : ImplStepsPosix impl s [] s
  | cons {s₁ s₂ s₃ : S} {ev : TraceEvent} {evs : List TraceEvent} :
      impl.step s₁ ev.pid ev.op ev.res s₂ →
      ImplStepsPosix impl s₂ evs s₃ →
      ImplStepsPosix impl s₁ (ev :: evs) s₃

structure RefinesPosix {S : Type} (prof : OsProfile) (impl : ImplPosix S) where
  rel      : S → FSState → Prop
  init_rel : rel impl.init FSState.init
  sim_step : ∀ {cs cs' : S} {as : FSState} {pid : Pid} {op : PosixOp} {res : PosixResult},
    rel cs as →
    impl.step cs pid op res cs' →
    ∃ as', StepPosix prof as pid op res as' ∧ rel cs' as'

theorem refinesPosix_steps {S : Type} {prof : OsProfile} {impl : ImplPosix S}
    (href : RefinesPosix prof impl)
    {cs cs' : S} {as : FSState} {tr : List TraceEvent}
    (hrel : href.rel cs as) (hsteps : ImplStepsPosix impl cs tr cs') :
    ∃ as', StepsPosix prof as tr as' ∧ href.rel cs' as' := by
  induction hsteps generalizing as with
  | nil _ => exact ⟨as, .nil as, hrel⟩
  | cons hstep _ ih =>
    rcases href.sim_step hrel hstep with ⟨as₂, hspec, hrel₂⟩
    rcases ih hrel₂ with ⟨as₃, hspecs, hrel₃⟩
    exact ⟨as₃, .cons hspec hspecs, hrel₃⟩

theorem refinesPosix_trace_inclusion {S : Type} {prof : OsProfile} {impl : ImplPosix S}
    (href : RefinesPosix prof impl) {cs' : S} {tr : List TraceEvent}
    (hsteps : ImplStepsPosix impl impl.init tr cs') :
    ∃ as', StepsPosix prof FSState.init tr as' ∧ href.rel cs' as' :=
  refinesPosix_steps href href.init_rel hsteps

/-! ## Crash-Recovery Refinement (`RefinesPosixCrash`) -/

structure ImplPosixCrash (S : Type) where
  init : S
  step : S → Pid → Option PosixOp → PosixResult → S → Prop

structure RefinesPosixCrash {S : Type} (prof : OsProfile) (impl : ImplPosixCrash S) where
  rel      : S → CrashState → Prop
  init_rel : rel impl.init CrashState.init
  sim_step : ∀ {cs cs' : S} {as : CrashState} {pid : Pid} {op : Option PosixOp} {res : PosixResult},
    rel cs as →
    impl.step cs pid op res cs' →
    ∃ as', CrashStep prof as pid op res as' ∧ rel cs' as'

/-! ## Non-Vacuity Witness for `StepPosix` -/

def NonVacuousPosix {S : Type} (impl : ImplPosix S) : Prop :=
  ∃ (tr : List TraceEvent) (cs' : S),
    ImplStepsPosix impl impl.init tr cs' ∧
    (∃ pid p m, ⟨pid, .mkdir p m, .okUnit⟩ ∈ tr) ∧
    (∃ pid p f m fd, ⟨pid, .open p f m, .okFd fd⟩ ∈ tr) ∧
    (∃ pid fd bs n, ⟨pid, .write fd bs, .okNat n⟩ ∈ tr) ∧
    (∃ pid fd len bs, ⟨pid, .read fd len, .okBytes bs⟩ ∈ tr) ∧
    (∃ pid p, ⟨pid, .unlink p, .okUnit⟩ ∈ tr)

/-- Canonical `ImplPosix` instance backed directly by `StepPosix`. -/
def stepPosixImpl (prof : OsProfile) : ImplPosix FSState where
  init := FSState.init
  step := StepPosix prof

private def flW : OpenFlags := { access := .rdwr, creat := true }
private def hiW : List UInt8 := [104, 105]
private def rootProcW (fds : AssocMap Fd FdEntry) : ProcState :=
  { uid := 0, gid := 0, umask := 0o022, cwd := 0, fds := fds, groups := [] }

private def w0 : FSState := FSState.init
private def w1 : FSState :=
  let t1 : Timestamp := ⟨1, 1⟩
  let dNode : Inode := ⟨.dir, 0o755, 0, 0, .dir (some 0) [], t1, t1, t1, []⟩
  let rNode : Inode := ⟨.dir, 0o755, 0, 0, .dir (some 0) [("d", 1)], ⟨1, 0⟩, t1, t1, []⟩
  { w0 with inodes := (w0.inodes.set 1 dNode).set 0 rNode, nextIno := 2, clock := t1 }
private def w2 : FSState :=
  let t2 : Timestamp := ⟨1, 2⟩
  let fNode : Inode := ⟨.file, 0o644, 0, 0, .file [], t2, t2, t2, []⟩
  let rNode : Inode := ⟨.dir, 0o755, 0, 0, .dir (some 0) [("f", 2), ("d", 1)], ⟨1, 0⟩, t2, t2, []⟩
  let ofd : OpenFileDesc := ⟨2, 0, true, true, false, 0, false, false⟩
  { inodes := (w1.inodes.set 2 fNode).set 0 rNode
    openFiles := [(1, ofd)]
    procs := [(1, rootProcW [(3, ⟨1, false⟩)])]
    locks := [], nextIno := 3, nextOfd := 2, nextFd := 4, clock := t2 }
private def w3 : FSState :=
  let t3 : Timestamp := ⟨1, 3⟩
  let fNode : Inode := ⟨.file, 0o644, 0, 0, .file hiW, ⟨1, 2⟩, t3, t3, []⟩
  let ofd : OpenFileDesc := ⟨2, 2, true, true, false, 0, false, false⟩
  { w2 with inodes := w2.inodes.set 2 fNode, openFiles := [(1, ofd)], clock := t3 }
private def w4 : FSState :=
  let ofd : OpenFileDesc := ⟨2, 0, true, true, false, 0, false, false⟩
  { w3 with openFiles := [(1, ofd)] }
private def w5 : FSState :=
  let ofd : OpenFileDesc := ⟨2, 2, true, true, false, 0, false, false⟩
  { w4 with openFiles := [(1, ofd)] }
private def w6 : FSState :=
  let t4 : Timestamp := ⟨1, 4⟩
  let rNode : Inode := ⟨.dir, 0o755, 0, 0, .dir (some 0) [("d", 1)], ⟨1, 0⟩, t4, t4, []⟩
  let fNode : Inode := ⟨.file, 0o644, 0, 0, .file hiW, ⟨1, 2⟩, ⟨1, 3⟩, t4, []⟩
  { w5 with inodes := (w5.inodes.set 0 rNode).set 2 fNode, clock := t4 }

/-- Concrete end-to-end witness trace proving `StepPosix` itself is non-vacuous:
`mkdir /d`, `open /f O_RDWR|O_CREAT`, `write "hi"`, `lseek 0`, `read 2 -> "hi"`, `unlink /f`. -/
theorem stepPosix_non_vacuous (prof : OsProfile) : NonVacuousPosix (stepPosixImpl prof) := by
  have h1 : StepPosix prof w0 1 (.mkdir "/d" 0o755) .okUnit w1 := by
    apply StepPosix.okFSM; cases prof <;> exact List.Mem.head _
  have h2 : StepPosix prof w1 1 (.open "/f" flW 0o644) (.okFd 3) w2 := by
    apply StepPosix.okFSM; cases prof <;> (dsimp only [evalOp, evalOpenAt]; unfold openCreatAux; exact List.Mem.head _)
  have h3 : StepPosix prof w2 1 (.write 3 hiW) (.okNat 2) w3 := by
    apply StepPosix.okFSM; cases prof <;> exact List.Mem.head _
  have h4 : StepPosix prof w3 1 (.lseek 3 .set 0) (.okNat 0) w4 := by
    apply StepPosix.okFSM; cases prof <;> exact List.Mem.head _
  have h5 : StepPosix prof w4 1 (.read 3 2) (.okBytes hiW) w5 := by
    apply StepPosix.okFSM; cases prof <;> exact List.Mem.head _
  have h6 : StepPosix prof w5 1 (.unlink "/f") .okUnit w6 := by
    apply StepPosix.okFSM; cases prof <;> exact List.Mem.head _
  refine ⟨[ ⟨1, .mkdir "/d" 0o755, .okUnit⟩
          , ⟨1, .open "/f" flW 0o644, .okFd 3⟩
          , ⟨1, .write 3 hiW, .okNat 2⟩
          , ⟨1, .lseek 3 .set 0, .okNat 0⟩
          , ⟨1, .read 3 2, .okBytes hiW⟩
          , ⟨1, .unlink "/f", .okUnit⟩ ], w6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.nil _))))))
  · exact ⟨1, "/d", 0o755, by simp⟩
  · exact ⟨1, "/f", flW, 0o644, 3, by simp⟩
  · exact ⟨1, 3, hiW, 2, by simp⟩
  · exact ⟨1, 3, 2, hiW, by simp⟩
  · exact ⟨1, "/f", by simp⟩

/-! ## Comprehensive Core Obligations Package -/

structure PosixObligations (prof : OsProfile) : Prop where
  wf_preserved :
    ∀ s s' pid op res, s.WF → StepPosix prof s pid op res s' → s'.WF
  err_preserves_state :
    ∀ s s' pid op e, StepPosix prof s pid op (.err e) s' → s' = s
  lock_symm :
    ∀ a b, locksConflict a b = locksConflict b a
  lock_same_owner :
    ∀ a b, a.owner = b.owner → locksConflict a b = false
  lock_subtract_exact :
    ∀ (a b : LockRange) (x : Nat),
      (∃ r ∈ a.subtract b, r.containsByte x = true) ↔
      (a.containsByte x = true ∧ b.containsByte x = false)
  close_releases_pid_locks :
    ∀ s s' pid fd proc fe ofd,
      s.procs.get pid = some proc →
      proc.fds.get fd = some fe →
      s.openFiles.get fe.ofd = some ofd →
      Outcome.ok s' .okUnit ∈ evalOp prof pid (.close fd) s →
      ∀ lk, (ofd.ino, lk) ∈ s'.locks → lk.owner ≠ .pid pid
  pwrite_offset_framing :
    ∀ s s' pid fd (off : Int) data res,
      Outcome.ok s' res ∈ evalOp prof pid (.pwrite fd off data) s →
      s'.openFiles = s.openFiles
  pread_after_pwrite :
    ∀ s s' pid fd (off : Int) data proc fe ofd node bs,
      0 ≤ off →
      s.procs.get pid = some proc →
      proc.fds.get fd = some fe →
      s.openFiles.get fe.ofd = some ofd →
      s.inodes.get ofd.ino = some node →
      node.data = .file bs →
      ofd.canRead = true →
      ofd.canWrite = true →
      Outcome.ok s' (.okNat data.length) ∈ evalOp prof pid (.pwrite fd off data) s →
      Outcome.ok s' (.okBytes data) ∈ evalOp prof pid (.pread fd data.length off) s'
  creator_bypass :
    ∀ s pid proc parent name pnode pp es mode,
      isValidComponent name = true →
      s.inodes.get parent = some pnode →
      pnode.data = .dir pp es →
      s.isLinkedDir parent = true →
      checkPerm proc pnode false true false = true →
      let flags : OpenFlags := { access := .rdwr, creat := true }
      ∃ s' fd ofd,
        Outcome.ok s' (.okFd fd) ∈ createAndOpen prof pid proc parent name flags mode s ∧
        ∃ p' fe', s'.procs.get pid = some p' ∧ p'.fds.get fd = some fe' ∧
          s'.openFiles.get fe'.ofd = some ofd ∧ ofd.canRead = true ∧ ofd.canWrite = true
  fsync_durability :
    ∀ (cs : CrashState) (ino : InodeId) (node : Inode),
      cs.live.inodes.get ino = some node →
      node.kind = .file →
      (match cs.durable.inodes.get ino with | some old => old.kind == .file | none => true) = true →
      (CrashState.recover (cs.flushFileInode ino).durable).inodes.get ino = some node

theorem stepPosix_satisfies_obligations (prof : OsProfile) : PosixObligations prof where
  wf_preserved := fun _ _ _ _ _ hwf h => Proofs.stepPosix_preserves_wf hwf h
  err_preserves_state := fun _ _ _ _ _ h => Proofs.stepPosix_err_preserves_state h
  lock_symm := locksConflict_symm
  lock_same_owner := locksConflict_same_owner_false
  lock_subtract_exact := LockRange.subtract_containsByte_iff
  close_releases_pid_locks := fun _ _ _ _ _ _ _ hp hf ho hc =>
    Proofs.close_releases_all_pid_locks hp hf ho hc
  pwrite_offset_framing := fun _ _ _ _ _ _ _ h => Proofs.pwrite_preserves_openFiles h
  pread_after_pwrite := fun _ _ _ _ _ _ _ _ _ _ _ hnn hp hf ho hi hfl hr hw hpw =>
    Proofs.pread_after_pwrite hnn hp hf ho hi hfl hr hw hpw
  creator_bypass := fun _ _ _ _ _ _ _ _ _ hv hp hd hl hpe =>
    Proofs.open_create_creator_bypass hv hp hd hl hpe
  fsync_durability := fsync_persists_inode_across_crash

theorem refinesPosix_satisfies_obligations {S : Type} {prof : OsProfile} {impl : ImplPosix S}
    (href : RefinesPosix prof impl) :
    (∀ cs' tr, ImplStepsPosix impl impl.init tr cs' →
      ∃ as', StepsPosix prof FSState.init tr as' ∧ href.rel cs' as') ∧
    PosixObligations prof :=
  ⟨fun _ _ h => refinesPosix_trace_inclusion href h, stepPosix_satisfies_obligations prof⟩

end BashLean.PosixFS.Conformance
