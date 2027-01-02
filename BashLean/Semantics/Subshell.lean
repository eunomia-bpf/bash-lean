import BashLean.Semantics.ExitFlow

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-! # Subshell fork, switch and exit

A `( … )` subshell runs in a forked child. The switch into the child
and the exit back to the caller both go through the OS model's
`World.resume`, the same request `OS.run` exposes as `switchTo` and
`exitTo`: `resume pid false` installs the child's suspended image and
`resume parent true` closes the child's descriptors, drops its
process record and restores the caller's image. Descriptor and
process effects the body makes therefore land in the child's record,
while filesystem effects stay in the shared inode table.

This module holds only the process switching; the body itself is
evaluated by the control-flow layer, which feeds `evalSubshell` the
already-evaluated child result. -/

/-- The child world after forking and switching into it, or `none`
when the fork or the switch fails. The first component is the
child's PID; the second is the world as the child sees it. -/
def switchToChild (state : ShellState) : Option (Pid × World) :=
  match state.1.fork with
  | (.ok childPid, wForked) =>
    match wForked.resume childPid false with
    | (.ok (), wChild) => some (childPid, wChild)
    | (.error _, _) => none
    | (.blocked, _) => none
    | (.unsupported _, _) => none
  | (.error _, _) => none
  | (.blocked, _) => none
  | (.unsupported _, _) => none

/-- Exit the child and restore the caller through `World.resume`
with `exiting = true`. On success the result keeps the body's
status, discards the child's environment and returns the restored
caller world paired with the pre-subshell environment. A failed
exit keeps the child state, still converting the flow to a normal
status, so the caller never observes an `exit` from the subshell. -/
def exitSubshell (parentPid : Pid) (parentEnv : Env) (child : FlowResult) :
    FlowResult :=
  match child.2.1.resume parentPid true with
  | (.ok (), wBack) => (.normal (flowStatus child.1), (wBack, parentEnv))
  | (.error _, _) => (.normal (flowStatus child.1), child.2)
  | (.blocked, _) => (.normal (flowStatus child.1), child.2)
  | (.unsupported _, _) => (.normal (flowStatus child.1), child.2)

/-- A successful child exit restores the caller PID and discards the
child's environment: the resulting state has the caller's PID and
the pre-subshell environment, whatever the body did. -/
theorem exitSubshell_ok {parentPid : Pid} {parentEnv childEnv : Env}
    {childWorld : World} {flow : ExitFlow} {wBack : World}
    (h : childWorld.resume parentPid true = (.ok (), wBack)) :
    exitSubshell parentPid parentEnv (flow, (childWorld, childEnv)) =
      (.normal (flowStatus flow), (wBack, parentEnv)) ∧
        (exitSubshell parentPid parentEnv (flow, (childWorld, childEnv))).2.1.pid =
          wBack.pid := by
  constructor
  · simp only [exitSubshell, h]
  · simp only [exitSubshell, h]

/-- The subshell boundary always converts an `exit` flow into a
normal status with the same status value. -/
theorem exitSubshell_status {parentPid : Pid} {parentEnv : Env}
    {child : FlowResult} :
    flowStatus (exitSubshell parentPid parentEnv child).1 = flowStatus child.1 := by
  unfold exitSubshell
  split <;> rfl

/-- The subshell boundary never propagates `exit`. -/
theorem exitSubshell_not_exit {parentPid : Pid} {parentEnv : Env}
    {child : FlowResult} :
    flowIsExit (exitSubshell parentPid parentEnv child).1 = false := by
  unfold exitSubshell
  split <;> rfl

end BashLean.Semantics
