import BashLean.Semantics.Redirection
import BashLean.OS.Preservation

/-!
# Well-formedness preservation for redirection setup

Every descriptor step a parsed redirection can plan — `open`, `dup2` and
`close` — goes through `World.syscall`, and every body delivery goes
through `World.makePipe`, both of which preserve `FSState.WF`
(`BashLean.OS.Preservation`). This module lifts that fact through the
sequencing combinators of `BashLean.Semantics.Redirection`: `andThen`,
`installFd`, `runSteps`, `writeAll`, `deliverBody`, `runRedir` and
`runRedirs`. The result is unconditional: a redirection run starting
from a well-formed filesystem ends in a well-formed filesystem,
regardless of whether the redirection itself succeeds.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- A failed step leaves the world it was given, and a successful one is
replaced by the step's own world; either way well-formedness is kept. -/
theorem andThen_wf {acc : Result Unit × World}
    {step : World → Result Unit × World} (h : acc.2.fs.WF)
    (hs : ∀ w : World, w.fs.WF → (step w).2.fs.WF) :
    (andThen acc step).2.fs.WF := by
  cases acc with
  | mk r w =>
    cases r with
    | ok _ => exact hs w h
    | error _ => exact h
    | blocked => exact h
    | unsupported _ => exact h

/-- One OS request preserves well-formedness, whatever it returns. -/
theorem runOp_wf (w : World) (op : PosixOp) (h : w.fs.WF) :
    (runOp w op).2.fs.WF :=
  World.syscall_wf h op

/-- A fold of `andThen`-sequenced single requests preserves
well-formedness, starting from any accumulator whose world is
well-formed. -/
theorem foldl_andThen_runOp_wf (opOf : Fd → PosixOp) :
    ∀ (targets : List Fd) (acc : Result Unit × World), acc.2.fs.WF →
      (targets.foldl (fun acc dst => andThen acc (runOp · (opOf dst))) acc).2.fs.WF
  | [], _acc, h => h
  | _dst :: targets, _acc, h =>
    foldl_andThen_runOp_wf opOf targets _
      (andThen_wf h fun _ hh => runOp_wf _ _ hh)

/-- Installing a freshly opened descriptor on any targets, then closing
the temporary descriptor when needed, preserves well-formedness. -/
theorem installFd_wf (w : World) (fd : Fd) (targets : List Fd) (h : w.fs.WF) :
    (installFd w fd targets).2.fs.WF := by
  unfold installFd
  by_cases hmem : fd ∈ targets
  · rw [ite_eq_left hmem]
    exact foldl_andThen_runOp_wf (fun dst => .dup2 fd dst)
      (targets.filter (· != fd)) (.ok (), w) h
  · rw [ite_eq_right hmem]
    exact andThen_wf
      (foldl_andThen_runOp_wf (fun dst => .dup2 fd dst)
        (targets.filter (· != fd)) (.ok (), w) h)
      fun _ hh => runOp_wf _ _ hh

/-- A write attempt, successful or not, preserves well-formedness. -/
theorem writeAll_wf (w : World) (fd : Fd) (bytes : List UInt8) (h : w.fs.WF) :
    (writeAll w fd bytes).2.fs.WF := by
  have hw := World.syscall_wf (op := .write fd bytes) h
  cases hsys : w.syscall (.write fd bytes) with
  | mk res w' =>
    rw [hsys] at hw
    cases res with
    | ok pr =>
      cases pr with
      | okNat n =>
        simp only [writeAll, hsys]
        split <;> exact hw
      | _ => simp only [writeAll, hsys]; exact hw
    | _ => simp only [writeAll, hsys]; exact hw

/-- A single planned step, successful or not, preserves well-formedness. -/
theorem runStep_wf (w : World) : ∀ (step : RedirStep), w.fs.WF →
    (runStep w step).2.fs.WF
  | .open path flags targets, h => by
      have hw := World.syscall_wf (op := .open path flags 0o666) h
      cases hsys : w.syscall (.open path flags 0o666) with
      | mk res w' =>
        rw [hsys] at hw
        cases res with
        | ok pr =>
          cases pr with
          | okFd fd => simp only [runStep, hsys]; exact installFd_wf w' fd targets hw
          | _ => simp only [runStep, hsys]; exact hw
        | _ => simp only [runStep, hsys]; exact hw
  | .dup2 src dst, h => runOp_wf w _ h
  | .close fd, h => by
      have : runStep w (.close fd) =
          if w.fdEntry fd = none then (.ok (), w) else runOp w (.close fd) := rfl
      rw [this]
      by_cases hclosed : w.fdEntry fd = none
      · rw [ite_eq_left hclosed]; exact h
      · rw [ite_eq_right hclosed]; exact runOp_wf w _ h

/-- Running a whole plan preserves well-formedness, stopping early on
the first failure included. -/
theorem runSteps_fold_wf :
    ∀ (steps : List RedirStep) (acc : Result Unit × World), acc.2.fs.WF →
      (steps.foldl (fun acc step => andThen acc (runStep · step)) acc).2.fs.WF
  | [], _acc, h => h
  | step :: rest, _acc, h =>
    runSteps_fold_wf rest _
      (andThen_wf h fun _ hh => runStep_wf _ step hh)

theorem runSteps_wf (w : World) (steps : List RedirStep) (h : w.fs.WF) :
    (runSteps w steps).2.fs.WF :=
  runSteps_fold_wf steps (.ok (), w) h

/-- Delivering a heredoc or here-string body preserves well-formedness,
including the failure branches of the pipe, write and wiring steps. -/
theorem deliverBody_wf (w : World) (bytes : List UInt8) (dst : Fd) (h : w.fs.WF) :
    (deliverBody w bytes dst).2.fs.WF := by
  have hw := World.makePipe_wf h false false
  cases hpipe : w.makePipe false false with
  | mk res w' =>
    rw [hpipe] at hw
    cases res with
    | ok fds =>
      obtain ⟨readFd, writeFd⟩ := fds
      have hred : deliverBody w bytes dst =
          let wrote := andThen (writeAll w' writeFd bytes) (runOp · (.close writeFd))
          let wired := andThen wrote (runOp · (.dup2 readFd dst))
          if readFd == dst then wired else andThen wired (runOp · (.close readFd)) := by
        simp only [deliverBody, hpipe]
      rw [hred]
      have hwrite := writeAll_wf w' writeFd bytes hw
      have hclosed := andThen_wf (step := fun x => runOp x (.close writeFd))
        (acc := writeAll w' writeFd bytes) hwrite fun _ hh => runOp_wf _ _ hh
      have hwired := andThen_wf (step := fun x => runOp x (.dup2 readFd dst))
        (acc := andThen (writeAll w' writeFd bytes) (runOp · (.close writeFd)))
        hclosed fun _ hh => runOp_wf _ _ hh
      split
      · exact hwired
      · exact andThen_wf (step := fun x => runOp x (.close readFd))
          (acc := andThen (andThen (writeAll w' writeFd bytes)
            (runOp · (.close writeFd))) (runOp · (.dup2 readFd dst))) hwired
          fun _ hh => runOp_wf _ _ hh
    | _ => simp only [deliverBody, hpipe]; exact hw

/-- One redirection, successful or not, preserves well-formedness.
Dynamic operands fail before any step runs, so they keep the world. -/
theorem runRedir_wf (w : World) (env : Env) (r : Redirection) (h : w.fs.WF) :
    (runRedir w env r).2.fs.WF := by
  cases hop : r.op with
  | hereDoc doc =>
    have hred : runRedir w env r =
        match hereBodyBytes env doc with
        | none => (.unsupported "dynamic heredoc body", w)
        | some bytes =>
          match targetFd? .input r.source with
          | none => (.unsupported "dynamic descriptor", w)
          | some dst => deliverBody w bytes dst := by
      unfold runRedir; rw [hop]; rfl
    rw [hred]
    cases hbytes : hereBodyBytes env doc with
    | none => exact h
    | some bytes =>
      cases hdst : targetFd? .input r.source with
      | none => exact h
      | some dst => exact deliverBody_wf w bytes dst h
  | hereString word =>
    have hred : runRedir w env r =
        match hereStringBytes env word with
        | none => (.unsupported "dynamic here-string operand", w)
        | some bytes =>
          match targetFd? .input r.source with
          | none => (.unsupported "dynamic descriptor", w)
          | some dst => deliverBody w bytes dst := by
      unfold runRedir; rw [hop]; rfl
    rw [hred]
    cases hbytes : hereStringBytes env word with
    | none => exact h
    | some bytes =>
      cases hdst : targetFd? .input r.source with
      | none => exact h
      | some dst => exact deliverBody_wf w bytes dst h
  | file _ _ =>
    have hred : runRedir w env r =
        match planRedir env r with
        | none => (.unsupported "dynamic redirection operand", w)
        | some steps => runSteps w steps := by
      unfold runRedir; rw [hop]; rfl
    rw [hred]
    cases hplan : planRedir env r with
    | none => exact h
    | some steps => exact runSteps_wf w steps h
  | dup _ _ =>
    have hred : runRedir w env r =
        match planRedir env r with
        | none => (.unsupported "dynamic redirection operand", w)
        | some steps => runSteps w steps := by
      unfold runRedir; rw [hop]; rfl
    rw [hred]
    cases hplan : planRedir env r with
    | none => exact h
    | some steps => exact runSteps_wf w steps h
  | both _ _ =>
    have hred : runRedir w env r =
        match planRedir env r with
        | none => (.unsupported "dynamic redirection operand", w)
        | some steps => runSteps w steps := by
      unfold runRedir; rw [hop]; rfl
    rw [hred]
    cases hplan : planRedir env r with
    | none => exact h
    | some steps => exact runSteps_wf w steps h

/-- Running a command's redirections in source order preserves
well-formedness, stopping at the first failing redirection included. -/
theorem runRedirs_fold_wf (env : Env) :
    ∀ (rs : List Redirection) (acc : Result Unit × World), acc.2.fs.WF →
      (rs.foldl (fun acc r => andThen acc (runRedir · env r)) acc).2.fs.WF
  | [], _acc, h => h
  | r :: rest, _acc, h =>
    runRedirs_fold_wf env rest _
      (andThen_wf h fun _ hh => runRedir_wf _ env r hh)

theorem runRedirs_wf (w : World) (env : Env) (rs : List Redirection) (h : w.fs.WF) :
    (runRedirs w env rs).2.fs.WF :=
  runRedirs_fold_wf env rs (.ok (), w) h

end BashLean.Semantics
