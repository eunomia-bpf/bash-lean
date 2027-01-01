import BashLean.Semantics.StaticWord
import BashLean.OS.Refinement

/-!
# Generic redirection and pipeline setup

Redirections are applied to the calling process's descriptor table, in
source order, through the existing `OS.run` requests — `open`, `dup2`,
`close` and `pipe` — over `BashLean/OS` and `PosixFS`. Nothing here is
specific to a command name: any parsed `Redirection` whose operands are
statically determined (see `BashLean.Semantics.StaticWord`) produces the
same plan, and any redirection whose operand needs expansion, substitution
or a dynamic descriptor is rejected with `none` rather than approximated.

`planRedir` is pure and deterministic: it maps one parsed redirection to
a list of primitive descriptor steps. `runSteps` executes those steps in
order, threading the world, and stops at the first non-successful step,
leaving the world as the last successful step produced it. A successful
file redirection ends with the opened descriptor installed on the target
descriptor; a successful `dup` step ends with the source description
installed on the target, which is exactly `OS.dup2_replace` and
`OS.dup2_self` (with `OS.dup2_bad_source` covering the failure case).

Pipelines are set up by forking a child per stage and wiring adjacent
stages with `pipe`, then `dup2`-ing each stage's read end onto `0` and
its write end onto `1`, and closing the stage's pipe ends. The child's
descriptor state is the parent's table after `fork` (see
`OS.fork_shares`), so the wiring is expressed only through the generic
descriptor steps above.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- The default descriptor a redirection targets when no explicit number
is given, by direction. -/
def defaultFd (dir : Direction) : Fd :=
  match dir with
  | .input => 0
  | .output => 1

/-- A primitive descriptor step, in the only forms redirection and
pipeline setup can need. -/
inductive RedirStep where
  | open (path : String) (flags : OpenFlags)
  | dup2 (src dst : Fd)
  | close (fd : Fd)
  | pipe
deriving DecidableEq, Repr

/-- `open` flags for a file redirection operator. `readWrite` is the
`<>` form. `clobber` (`>|`) opens with truncation and creation but
without `O_EXCL`, so it maps to the same flags as a plain write. -/
def fileFlags : FileOp → OpenFlags
  | .read => { access := .rdonly }
  | .write => { access := .wronly, creat := true, trunc := true }
  | .append => { access := .wronly, creat := true, append := true }
  | .clobber => { access := .wronly, creat := true, trunc := true }
  | .readWrite => { access := .rdwr, creat := true }

/-- The descriptor a redirection operates on: the explicit number, or
the default for the operator's direction. A named `{varname}` source is
dynamic — it is assigned by the shell at runtime — so it is rejected. -/
def targetFd? (dir : Direction) : FdSource → Option Fd
  | .implicitFd => some (defaultFd dir)
  | .number n => some n
  | .variable _ => none

/-- Placeholder descriptor used in a plan for the descriptor an `open`
or a `pipe` will return. `runStep` replaces every occurrence of
`freshFd` with the descriptor actually returned by the most recent
`open`. -/
def freshFd : Fd := 0

/-- Plan a file redirection: open the operand, install the fresh
descriptor on the target, then close the fresh descriptor. Closing it
is a no-op when the fresh descriptor already is the target. -/
def planFile (env : Env) (dir : Direction) (source : FdSource)
    (op : FileOp) (w : Word) : Option (List RedirStep) := do
  let dst ← targetFd? dir source
  let path ← staticString? env w
  pure [.open path (fileFlags op), .dup2 freshFd dst, .close freshFd]

/-- Plan a descriptor duplication. A numeric source duplicates onto the
target; a `-` target closes the source; a word target is dynamic and
rejected. -/
def planDup (_env : Env) (dir : Direction) (source : FdSource)
    (target : DupTarget Word) : Option (List RedirStep) := do
  let dst ← targetFd? dir source
  match target with
  | .copy src => pure [.dup2 src dst]
  | .move src => pure [.dup2 src dst, .close src]
  | .close => pure [.close dst]
  | .word _ => none

/-- Plan a `&>` / `&>>` redirection: open the operand, then install the
fresh descriptor on both `1` and `2`, in that order, so the two
descriptors share one open file description and one offset. -/
def planBoth (env : Env) (append : Bool) (w : Word) :
    Option (List RedirStep) := do
  let path ← staticString? env w
  pure [.open path (if append then fileFlags .append else fileFlags .write),
    .dup2 freshFd 1, .dup2 freshFd 2, .close freshFd]

/-- Plan one parsed redirection. Heredocs and here-strings are rejected
here: their bodies are read by the parser and bound in source order
(see `BashLean.Parser.enqueueHereDocs_collect`), but feeding a body
into a descriptor is a body-expansion step, not a descriptor step, and
is left to the evaluator that owns the body. -/
def planRedir (env : Env) (r : Redirection) : Option (List RedirStep) :=
  match r.op with
  | .file op w =>
    planFile env (match op with | .read => .input | _ => .output) r.source op w
  | .dup dir target => planDup env dir r.source target
  | .both append w => planBoth env append w
  | .hereDoc _ => none
  | .hereString _ => none

/-- Plan a list of redirections in source order. -/
def planRedirs (env : Env) : List Redirection → Option (List RedirStep)
  | [] => some []
  | r :: rs => (planRedir env r).bind fun steps =>
      (planRedirs env rs).map (steps ++ ·)

theorem planRedirs_nil (env : Env) : planRedirs env [] = some [] := rfl

theorem planRedirs_cons {env : Env} {r : Redirection} {rs : List Redirection}
    {steps : List RedirStep} {rest : List RedirStep}
    (hp : planRedir env r = some steps) (hr : planRedirs env rs = some rest) :
    planRedirs env (r :: rs) = some (steps ++ rest) := by
  simp only [planRedirs, hp, hr, Option.bind_some, Option.map_some]

/-- A file redirection plans to exactly an open, a `dup2` and a close. -/
theorem planFile_shape {env : Env} {dir : Direction} {source : FdSource}
    {op : FileOp} {w : Word} {dst : Fd} {path : String}
    (ht : targetFd? dir source = some dst)
    (hp : staticString? env w = some path) :
    planFile env dir source op w = some [.open path (fileFlags op), .dup2 freshFd dst, .close freshFd] := by
  simp [planFile, ht, hp]

/-- A numeric duplication plans to a single `dup2`. -/
theorem planDup_copy {env : Env} {dir : Direction} {source : FdSource}
    {src dst : Fd} (ht : targetFd? dir source = some dst) :
    planDup env dir source (.copy src) = some [.dup2 src dst] := by
  simp [planDup, ht]

/-- A dynamic `{varname}` source never plans. -/
theorem planRedir_variable_source_none {env : Env} {op : FileOp} {w : Word} :
    planRedir env ⟨⟨0, 0⟩, .variable "fd".toUTF8, .file op w⟩ = none := by
  simp [planRedir, planFile, targetFd?]

/-- A heredoc never plans as a descriptor step. -/
theorem planRedir_hereDoc_none {env : Env} {doc : HereDoc} :
    planRedir env ⟨⟨0, 0⟩, .implicitFd, .hereDoc doc⟩ = none := rfl

/-- A here-string never plans as a descriptor step. -/
theorem planRedir_hereString_none {env : Env} {w : Word} :
    planRedir env ⟨⟨0, 0⟩, .implicitFd, .hereString w⟩ = none := rfl

/-- Execute one planned step, substituting the descriptor returned by
the most recent `open` for `freshFd` in `dup2`/`close` steps. Returns
the result, the world, and the fresh descriptor to carry forward. -/
def runStep (w : World) (fresh : Option Fd) (step : RedirStep) :
    Result (Option Fd) × World :=
  match step with
  | .open path flags =>
    match w.syscall (.open path flags 0o666) with
    | (.ok (.okFd fd), w') => (.ok (some fd), w')
    | (res, w') => ((match res with | .ok _ => .ok none | .error e => .error e | .blocked => .blocked | .unsupported why => .unsupported why), w')
  | .dup2 src dst =>
    let src' := if src == freshFd then fresh.getD src else src
    let dst' := if dst == freshFd then fresh.getD dst else dst
    let (res, w') := w.syscall (.dup2 src' dst')
    ((match res with | .ok _ => .ok fresh | .error e => .error e | .blocked => .blocked | .unsupported why => .unsupported why), w')
  | .close fd =>
    let fd' := if fd == freshFd then fresh.getD fd else fd
    let (res, w') := w.syscall (.close fd')
    ((match res with | .ok _ => .ok fresh | .error e => .error e | .blocked => .blocked | .unsupported why => .unsupported why), w')
  | .pipe =>
    let (res, w') := w.makePipe false false
    ((match res with | .ok _ => .ok fresh | .error e => .error e | .blocked => .blocked | .unsupported why => .unsupported why), w')

/-- Execute a plan in order, threading the world and the most recent
fresh descriptor. The first non-`ok` step stops the run; the returned
world is the one produced by the last successful step (or the input
world when the first step fails). -/
def runSteps (w : World) (steps : List RedirStep) : Result (Option Fd) × World :=
  steps.foldl (fun acc step =>
    match acc with
    | (.error e, w') => (.error e, w')
    | (.unsupported why, w') => (.unsupported why, w')
    | (.blocked, w') => (.blocked, w')
    | (.ok fresh, w') => runStep w' fresh step) (.ok none, w)

/-- Plan and run the redirections of one command, in source order. -/
def runRedirs (w : World) (env : Env) (rs : List Redirection) :
    Result (Option Fd) × World :=
  match planRedirs env rs with
  | none => (.unsupported "dynamic redirection operand", w)
  | some steps => runSteps w steps

/-- A successful `dup2` step in a plan is exactly the `OS.dup2_replace`
shape: the target acquires the source's open file description and a
clear CLOEXEC bit. -/
theorem planDup2_replace {w : World} {p : ProcState} {src dst : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (source : p.fds.get src = some entry)
    (different : src ≠ dst) :
    ∃ after : World, OS.Dup2Step w src dst after ∧ after.fdEntry dst = some ⟨entry.ofd, false⟩ := by
  obtain ⟨after, step, hpid, table, _⟩ := OS.dup2_replace hp source different
  refine ⟨after, step, ?_⟩
  have hproc : after.fs.procs.get after.pid =
      some { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } := by
    rw [hpid, table]
    exact AssocMap.get_set_eq _ _ _
  simp [World.fdEntry, hproc, AssocMap.get_set_eq]

/-- A successful `dup2` of a descriptor onto itself leaves the world
unchanged, even its CLOEXEC bit. -/
theorem planDup2_self {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (source : p.fds.get fd = some entry) :
    OS.Dup2Step w fd fd w := OS.dup2_self hp source

/-- A missing source descriptor fails with `EBADF` and leaves the
world unchanged, even when source and target coincide. -/
theorem planDup2_bad_source {w : World} {src dst : Fd}
    (missing : w.fdEntry src = none) :
    OS.step w (.syscall (.dup2 src dst)) (.error .EBADF)
      [.syscall w.pid (.dup2 src dst) (.error .EBADF)] w :=
  OS.dup2_bad_source dst missing

/-- Pipeline wiring for one stage: install `readFd` on `0` and
`writeFd` on `1`, then close each pipe end unless it already is its
target. The stage's other pipe ends are closed by the caller in the
parent. -/
def planStageWire (readFd writeFd : Fd) : List RedirStep :=
  (if readFd == 0 then [] else [.dup2 readFd 0, .close readFd]) ++
    (if writeFd == 1 then [] else [.dup2 writeFd 1, .close writeFd])

theorem planStageWire_self (readFd writeFd : Fd)
    (hr : readFd = 0) (hw : writeFd = 1) : planStageWire readFd writeFd = [] := by
  simp [planStageWire, hr, hw]

theorem planStageWire_distinct (readFd writeFd : Fd)
    (hr : readFd ≠ 0) (hw : writeFd ≠ 1) :
    planStageWire readFd writeFd =
      [.dup2 readFd 0, .close readFd, .dup2 writeFd 1, .close writeFd] := by
  simp [planStageWire, hr, hw]

/-- Fork a child for a pipeline stage. -/
def forkStage (w : World) : Result Pid × World := w.fork

theorem forkStage_shares {w w' : World} {child : Pid} {events : List Event}
    {p : ProcState} (hp : w.fs.procs.get w.pid = some p)
    (hs : OS.step w .fork (.ok child) events w') :
    w'.fs.procs.get child = some p ∧ w'.fs.procs.get w.pid = some p ∧
    w'.fs.openFiles = w.fs.openFiles ∧ w'.inactive.get child = some w.toProcessImage :=
  OS.fork_shares hp hs

end BashLean.Semantics
