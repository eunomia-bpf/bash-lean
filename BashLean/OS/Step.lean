import BashLean.OS.Pipes
import BashLean.OS.Precondition

/-! # Executable Linux transitions and image contracts -/

namespace BashLean.OS

open PosixFS

/-- Select the first Linux outcome. An unspecified operation or an empty
choice set stays visible at the execution boundary. -/
def World.linux (w : World) (op : PosixOp) : Action PosixResult :=
  match evalOp .linux w.pid op w.fs with
  | .ok s r :: _ => (.ok r, { w with fs := s })
  | .err _ e :: _ => (.error e, w)
  | .unspecified msg :: _ => (.unsupported msg, w)
  | [] => (.unsupported "empty syscall outcome", w)

def requiresProcessRequest (op : PosixOp) : Bool :=
  op matches .execve | .createProc ..

def World.syscall (w : World) (op : PosixOp) : Action PosixResult :=
  if requiresProcessRequest op then
    (.unsupported "use the execve or fork request", w)
  else
    match w.pipeOp? op with
    | some (r, pipes) => (r, { w with pipes })
    | none => w.linux op

/-- Fork copies the table entries, leaving the referenced descriptions shared. -/
def World.fork (w : World) : Action Pid :=
  match w.fs.procs.get w.pid with
  | none => (.error .EBADF, w)
  | some proc =>
    let pid := (w.fs.procs.keys.foldl max 0) + 1
    (.ok pid, { w with
      fs := w.fs.setProc pid proc
      inactive := w.inactive.set pid w.toProcessImage })

def closeAll (s : FSState) (pid : Pid) (fds : List Fd) : FSState :=
  fds.foldl (fun st fd =>
    match st.procs.get pid with
    | some p => (closeFdInState st pid p fd).getD st
    | none => st) s

def World.resume (w : World) (pid : Pid) (exiting : Bool) : Action Unit :=
  if pid == w.pid then
    if exiting then (.error .EINVAL, w) else (.ok (), w)
  else
    match w.inactive.get pid, w.fs.procs.get pid, w.fs.procs.get w.pid with
    | some ctx, some _, some p =>
      let other := w.inactive.erase pid
      let s := if exiting then
          let st := closeAll w.fs w.pid p.fds.keys
          { st with procs := st.procs.erase w.pid }
        else w.fs
      (.ok (), { w with
        toProcessImage := ctx, pid, fs := s
        inactive := if exiting then other else other.set w.pid w.toProcessImage })
    | _, _, _ => (.error .EINVAL, w)

/-- Commit the loaded image only after name resolution and permission checks. -/
def World.execve (w : World) (path : String) (argv : List String) (env : Env) :
    Action ImageIdentity :=
  match w.executable path with
  | .error e => (.error e, w)
  | .ok id =>
    (.ok id, { w with fs := closeCloexecFds w.fs w.pid, image := some id, argv, environ := env })

def observe {α : Type} (event : Result α → Event) (action : Action α) :
    Result α × List Event × World :=
  (action.1, [event action.1], action.2)

def OS.run {α : Type} (w : World) (req : Request α) : Result α × List Event × World :=
  match req with
  | .noop => (.ok (), [], w)
  | .syscall op => observe (.syscall w.pid op) (w.syscall op)
  | .fork => observe (.fork w.pid) w.fork
  | .switchTo pid => observe (.switchTo w.pid pid) (w.resume pid false)
  | .exitTo pid status => observe (.exitTo w.pid pid status) (w.resume pid true)
  | .pipe clo nb => observe (.pipe w.pid clo nb) (w.makePipe clo nb)
  | .execve path argv env => observe (.execve w.pid path argv env) (w.execve path argv env)

/-- The deterministic Linux selection. StepPosix also describes alternative
filesystem outcomes, including short reads, short writes and directory orders. -/
def OS.step {α : Type} (w : World) (req : Request α) (res : Result α)
    (evs : List Event) (w' : World) : Prop :=
  OS.run w req = (res, evs, w')

theorem OS.step_det {α : Type} {w : World} {req : Request α}
    {r₁ r₂ : Result α} {e₁ e₂ : List Event} {w₁ w₂ : World}
    (h₁ : OS.step w req r₁ e₁ w₁) (h₂ : OS.step w req r₂ e₂ w₂) :
    r₁ = r₂ ∧ e₁ = e₂ ∧ w₁ = w₂ := by
  exact Prod.mk.inj (h₁.symm.trans h₂) |>.imp_right Prod.mk.inj

/-- A finite execution prefix, with an optional exit status on termination.
The initial world includes the actual arguments, environment and descriptors. -/
structure ExternalSemantics where
  allows : World → List Event → World → Option UInt8 → Prop

abbrev Contracts := ImageIdentity → Option ExternalSemantics

def ExternalPrefix (k : Contracts) (id : ImageIdentity) (w : World)
    (events : List Event) (w' : World) (status : Option UInt8) : Prop :=
  match k id with
  | none => True
  | some semantics => semantics.allows w events w' status

theorem unknown_allows (k : Contracts) (id : ImageIdentity) (h : k id = none)
    (w : World) (events : List Event) (w' : World) (status : Option UInt8) :
    ExternalPrefix k id w events w' status := by
  simp [ExternalPrefix, h]

/-- Include failed attempts and intermediate startup observations. Only
successful loads consult the image contract, with the post-exec environment. -/
inductive ExecPrefix (k : Contracts) (p : Policy) (w : World) (path : String)
    (argv : List String) (env : Env) : List Event → World → Option UInt8 → Prop where
  | start : ExecPrefix k p w path argv env [] w none
  | failed {e events after}
      (load : OS.step w (.execve path argv env) (.error e) events after) :
      ExecPrefix k p w path argv env events after none
  | startup {id events loadedWorld observed}
      (load : OS.step w (.execve path argv env) (.ok id) events loadedWorld)
      (part : observed <+: evalWorldOS p loadedWorld) :
      ExecPrefix k p w path argv env (events ++ observed) loadedWorld none
  | run {id events loadedWorld effects finalWorld status}
      (load : OS.step w (.execve path argv env) (.ok id) events loadedWorld)
      (external : ExternalPrefix k id loadedWorld effects finalWorld status) :
      ExecPrefix k p w path argv env
        (events ++ evalWorldOS p loadedWorld ++ effects) finalWorld status

end BashLean.OS
