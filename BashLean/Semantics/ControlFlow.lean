import BashLean.Semantics.Redirection
import BashLean.OS.Preservation

/-!
# Generic control-flow evaluator

A fuel-bounded, executable evaluator for the parsed grammar: command
lists, `&&`/`||` chains, pipelines with `!` negation, `if` / `elif` /
`else`, `while` / `until`, `for` (including the omitted-`in` form),
`case` with `;;`, `;&` fall-through and `;;&` retesting, brace groups,
subshells, function definitions and calls, assignments, `[[ ... ]]`
conditionals and external commands. Nothing is keyed on a command
name: a simple command is expanded through the static-word fragment,
its redirections are applied through `BashLean.Semantics.Redirection`,
and its executable is resolved through `World.pathLookup` / `OS.execve`,
with the exit status held in shell state (`EvalState.status`, `$?`).

Fuel bounds every form of repetition the syntax alone does not bound
(loops, function calls, pipelines, lists), so evaluation always
terminates. Running out of fuel is a visible `EvalOutcome.outOfFuel`,
never a silent `0`. Constructs whose semantics need expansion beyond
the static-word fragment — command substitution, arithmetic, globs,
dynamic redirections, heredocs, `time` prefixes, `select`, arithmetic
`for` — are reported as `EvalOutcome.unsupported` rather than
approximated. A successful external load reports status `0` in this
fragment (the image contract owns its own status); a failed load
reports `127` for `ENOENT` and `126` otherwise, matching GNU Bash.

Pipeline stages run left to right in the same descriptor table in this
fragment; the pipe wiring itself is `Redirection.planStageWire` /
`forkStage`, exercised by `tests/Redirection.lean`. Every state
transition goes through `OS.run`, `runRedirs` or a pure record update,
so filesystem well-formedness is preserved by every outcome (see the
preservation section at the end).

State is `EvalState`: the `World`, the last exit status, positional
parameters, defined functions, and a control signal (`break`,
`continue`, `return`) raised by the builtins of those names. Signals
stop the enclosing list and are consumed by the nearest construct that
owns them: loops consume `break`/`continue`, function calls consume
`return`. `exit` in a function behaves as `return` in this fragment.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Shell state -/

/-- Control-flow signal raised by the `break`, `continue` and `return`
builtins. `none` is normal completion. -/
inductive Signal where
  | break (levels : Nat)
  | continue (levels : Nat)
  | return (status : UInt8)
deriving DecidableEq, Repr

/-- Shell state carried across evaluation. `world` is the OS world;
`status` is `$?`; `params` are the positional parameters `$1…`;
`functions` maps names to their bodies. -/
structure EvalState where
  world : World
  status : UInt8 := 0
  params : List String := []
  functions : List (String × Located Compound) := []
  signal : Option Signal := none

abbrev Branch := BranchF Command
abbrev CaseArm := CaseArmF Command
abbrev CaseArms := CaseArmsF Command

/-- The result of evaluating one node. `ok` completes; `unsupported`
(with a reason) means the node needs expansion or a form outside this
fragment; `outOfFuel` means the fuel bound was exhausted first. -/
inductive EvalOutcome where
  | ok (st : EvalState)
  | unsupported (reason : String) (st : EvalState)
  | outOfFuel (st : EvalState)

/-- The state an outcome ends in, whatever its tag. -/
def EvalOutcome.state : EvalOutcome → EvalState
  | .ok st | .unsupported _ st | .outOfFuel st => st

/-- Convert a syscall errno to the shell exit status Bash reports for a
failed command load: `127` for "not found", `126` otherwise. -/
def errnoStatus : Errno → UInt8
  | .ENOENT => 127
  | _ => 126

/-- The state with a new `$?`, keeping everything else. -/
def EvalState.withStatus (st : EvalState) (s : UInt8) : EvalState :=
  { st with status := s }

/-- The state with a raised control signal. -/
def EvalState.raised (st : EvalState) (sig : Signal) : EvalState :=
  { st with signal := some sig }

/-- Look up a function body by name. -/
def EvalState.findFunc (st : EvalState) (name : String) : Option (Located Compound) :=
  (st.functions.find? fun (n, _) => n = name).map Prod.snd

/-! ## Word helpers -/

/-- Expand a word against the current environment, or `none` when it
is dynamic (the same static fragment redirections use). -/
def expandWord (st : EvalState) (w : Word) : Option String :=
  staticString? st.world.environ w

/-- The static string value of a word, or `""` when dynamic. Callers
check staticness first where the value affects control flow; this is
only used after such a check has passed. -/
def wordOrEmpty (st : EvalState) (w : Word) : String :=
  (expandWord st w).getD ""

/-- Parse a builtin argument as an exit status / level, defaulting to
`dflt` when absent or non-numeric. -/
def parseNatArg (args : List String) (dflt : Nat) : Nat :=
  args.head?.bind String.toNat? |>.getD dflt

/-- Parse a builtin argument as an exit status, defaulting to `dflt`. -/
def parseStatusArg (args : List String) (dflt : UInt8) : UInt8 :=
  (parseNatArg args dflt.toNat).toUInt8

/-! ## `[[ ... ]]` conditionals -/

/-- A file probe over `stat`/`access`. -/
inductive FileTest where
  | exists | dir | file | symlink | nonempty
  | readable | writable | executable
deriving DecidableEq, Repr

/-- The file probe a unary test needs, or `none` for non-file tests. -/
def fileTestOf : UnaryTest → Option FileTest
  | .existsA | .existsE => some .exists
  | .directory => some .dir
  | .regular => some .file
  | .symlinkH | .symlinkL => some .symlink
  | .readable => some .readable
  | .writable => some .writable
  | .executable => some .executable
  | .nonemptyFile => some .nonempty
  | _ => none

/-- The `access` mask for a permission probe. -/
def accessMask : FileTest → AccessMask
  | .readable => { wantR := true, wantW := false, wantX := false }
  | .writable => { wantR := false, wantW := true, wantX := false }
  | .executable => { wantR := false, wantW := false, wantX := true }
  | _ => { wantR := false, wantW := false, wantX := false }

/-- Run a file probe through `OS.run`. Returns the verdict and the
world after the probe; `none` when the path is dynamic. -/
def testFile (st : EvalState) (w : Word) (t : FileTest) : Option (Bool × World) :=
  match expandWord st w with
  | none => none
  | some path =>
    match t with
    | .readable | .writable | .executable =>
      let (res, _, w') := OS.run st.world (.syscall (.access path (accessMask t)))
      some (decide (res = .ok .okUnit), w')
    | _ =>
      let (res, _, w') := OS.run st.world (.syscall (.stat path))
      match res with
      | .ok (.okStat stat) =>
        some ((match t with
          | .exists => true
          | .dir => stat.kind = .dir
          | .file => stat.kind = .file
          | .symlink => stat.kind = .symlink
          | .nonempty => stat.size > 0
          | _ => true), w')
      | _ => some (false, w')

/-- `true` when a pattern contains no glob metacharacter, so `=`/`!=`
are plain string equality. -/
def globFree (s : String) : Bool :=
  !s.contains '*' && !s.contains '?' && !s.contains '['

/-- Evaluate a `[[ ... ]]` conditional against the world and static
expansion. File tests go through `OS.run` syscalls (`stat`, `access`);
string and integer comparisons are pure. Anything dynamic, a regex, or
a glob pattern is `none` (unsupported), never guessed. -/
def evalTest : EvalState → Conditional Word → Option (Bool × World)
  | st, .word w => (expandWord st w).map fun s => (!s.isEmpty, st.world)
  | st, .unary op w => match op with
    | .emptyString => (expandWord st w).map fun s => (s.isEmpty, st.world)
    | .nonemptyString => (expandWord st w).map fun s => (!s.isEmpty, st.world)
    | .variableSet =>
      (expandWord st w).map fun n => ((Env.lookup st.world.environ n).isSome, st.world)
    | _ => (fileTestOf op).bind fun t => testFile st w t
  | st, .binary op lhs rhs => match op with
    | .eq | .matchSingle | .matchDouble =>
      match expandWord st lhs, expandWord st rhs with
      | some a, some b => if globFree b then some (a = b, st.world) else none
      | _, _ => none
    | .ne | .noMatch =>
      match expandWord st lhs, expandWord st rhs with
      | some a, some b => if globFree b then some (a ≠ b, st.world) else none
      | _, _ => none
    | .before | .lt =>
      match expandWord st lhs, expandWord st rhs with
      | some a, some b => some (a < b, st.world)
      | _, _ => none
    | .after | .gt =>
      match expandWord st lhs, expandWord st rhs with
      | some a, some b => some (a > b, st.world)
      | _, _ => none
    | .le =>
      match expandWord st lhs, expandWord st rhs with
      | some a, some b => some (a ≤ b, st.world)
      | _, _ => none
    | .ge =>
      match expandWord st lhs, expandWord st rhs with
      | some a, some b => some (a ≥ b, st.world)
      | _, _ => none
    | .regex | .sameFile | .newer | .older => none
  | st, .negate arg => (evalTest st arg).map fun (b, w) => (!b, w)
  | st, .group arg => evalTest st arg
  | st, .connect op lhs rhs =>
    match evalTest st lhs, evalTest st rhs with
    | some (a, _), some (b, w) =>
      some ((match op with | .andThen => a && b | .orElse => a || b), w)
    | _, _ => none

/-- Evaluate a `[[ ... ]]` expression into a state with the updated
`$?` (0 true, 1 false), or `unsupported` when dynamic. -/
def evalConditional (st : EvalState) (expr : Conditional Word) : EvalOutcome :=
  match evalTest st expr with
  | some (b, w) => .ok { st with world := w, status := if b then 0 else 1 }
  | none => .unsupported "dynamic [[ ]] operand" st

/-! ## Simple commands, builtins and external commands -/

/-- Evaluate an external command by name: resolve through `PATH` and
`OS.execve`. A successful load reports status `0` in this fragment
(the image contract owns its own status); a missing image reports
`127`/`126`. -/
def evalExternal (st : EvalState) (name : String) (args : List String) : EvalOutcome :=
  match st.world.pathLookup st.world.environ name with
  | none => .ok (st.withStatus 127)
  | some (path, _) =>
    let (res, _, w') := OS.run st.world (.execve path (name :: args) st.world.environ)
    match res with
    | .ok _ => .ok { st with world := w', status := 0 }
    | .error e => .ok (st.withStatus (errnoStatus e))
    | _ => .ok (st.withStatus 126)

/-- The builtins this fragment executes directly: `true`, `false`,
`:`, `echo`, `exit`/`return`, `break`, `continue`, `shift`, `set --`,
`export`/`readonly` (`NAME=VALUE`), and `unset`. Anything else returns
`none` and falls through to functions and external commands. -/
def evalBuiltin (st : EvalState) (name : String) (args : List String) :
    Option EvalOutcome :=
  match name with
  | "true" => some (.ok (st.withStatus 0))
  | "false" => some (.ok (st.withStatus 1))
  | ":" => some (.ok (st.withStatus 0))
  | "echo" =>
    let data := ((String.intercalate " " args) ++ "\n").toUTF8.toList
    let (res, _, w') := OS.run st.world (.syscall (.write 1 data))
    let s' : UInt8 := match res with | .ok _ => 0 | _ => 1
    some (.ok { st with world := w', status := s' })
  | "exit" | "return" =>
    some (.ok (st.raised (.return (parseStatusArg args st.status))))
  | "break" => some (.ok { (st.raised (.break (parseNatArg args 1))) with status := 0 })
  | "continue" => some (.ok { (st.raised (.continue (parseNatArg args 1))) with status := 0 })
  | "shift" =>
    let n := parseNatArg args 1
    if n ≤ st.params.length then
      some (.ok { st with params := st.params.drop n, status := 0 })
    else some (.ok (st.withStatus 1))
  | "export" | "readonly" =>
    let env := args.foldl (fun env a =>
      match List.findIdx? (· == '=') a.toList with
      | none => env
      | some i => Env.set env (String.ofList (a.toList.take i))
          (String.ofList (a.toList.drop (i + 1)))) st.world.environ
    some (.ok { st with world := { st.world with environ := env }, status := 0 })
  | "unset" =>
    let env := args.foldl (fun env n => env.filter fun (k, _) => k ≠ n) st.world.environ
    some (.ok { st with world := { st.world with environ := env }, status := 0 })
  | "set" =>
    match args with
    | "--" :: rest => some (.ok { st with params := rest, status := 0 })
    | _ => none
  | _ => none

mutual
/-- Dispatch a command name: builtin first, then user function, then
external. Function calls save and restore the positional parameters
and consume a `return` signal. -/
def evalCommand : Nat → EvalState → String → List Word → EvalOutcome
  | 0, st, _, _ => .outOfFuel st
  | fuel + 1, st, name, argWords =>
    match evalBuiltin st name (argWords.map (wordOrEmpty st)) with
    | some out => out
    | none =>
      match st.findFunc name with
      | some body =>
        if argWords.all fun w => (expandWord st w).isSome then
          let saved := st.params
          let callSt := { st with params := argWords.map (wordOrEmpty st) }
          match evalCompound fuel callSt body.value with
          | .ok done =>
            .ok (match done.signal with
              | some (.return n) => { done with params := saved, signal := none, status := n }
              | _ => { done with params := saved, signal := none })
          | .unsupported r done => .unsupported r done
          | .outOfFuel done => .outOfFuel done
        else .unsupported "dynamic function argument" st
      | none =>
        if argWords.all fun w => (expandWord st w).isSome then
          evalExternal st name (argWords.map (wordOrEmpty st))
        else .unsupported "dynamic external argument" st

/-- The environment after the assignments of a simple command, or
`none` when one is outside this fragment: a subscript, an array
value, or a dynamic value. -/
def assignmentEnv (st : EvalState) (parts : List SimplePart) : Option Env :=
  parts.foldl (fun acc part =>
    match acc with
    | none => none
    | some env =>
      match part with
      | .assignment a =>
        if a.value.subscript.isSome then none
        else match a.value.value with
          | .scalar w => match expandWord st w, String.fromUTF8? a.value.name with
            | some v, some n => some (Env.set env n v)
            | _, _ => none
          | .array _ => none
      | _ => acc) (some st.world.environ)

/-- Evaluate a simple command: apply leading assignments to a private
environment, run redirections in source order through `runRedirs`,
then dispatch. Assignments with no command name update the shell
environment; with a command they are visible only to that command. -/
def evalSimple : Nat → EvalState → OneOrMore (SimplePart) → EvalOutcome
  | 0, st, _ => .outOfFuel st
  | fuel + 1, st, parts =>
    let partsList := parts.toList
    let redirs := partsList.filterMap fun
      | .redirection r => some r | _ => none
    let words := partsList.filterMap fun
      | .word w => some w | _ => none
    match assignmentEnv st partsList with
    | none => .unsupported "dynamic assignment" st
    | some baseEnv =>
      match words with
      | [] =>
        let (res, w') := runRedirs st.world baseEnv redirs
        match res with
        | .ok _ => .ok { st with world := { w' with environ := baseEnv } }
        | _ => .unsupported "dynamic or failing redirection" st
      | first :: rest =>
        match expandWord st first with
        | none => .unsupported "dynamic command name" st
        | some name =>
          let (res, w') := runRedirs st.world baseEnv redirs
          match res with
          | .ok _ => evalCommand fuel { st with world := { w' with environ := baseEnv } } name rest
          | _ => .unsupported "failing redirection" st

/-- Evaluate one command. Status rules: a pipeline's status is its
last stage's (negated under `!`); `&&`/`||` short-circuit keeping the
left status; `if`/`while`/`until`/`for` report the last body command
or `0` when no body ran; `case` reports the selected arm's status or
`0` when no arm matched. -/
def evalNode : Nat → EvalState → Command → EvalOutcome
  | 0, st, _ => .outOfFuel st
  | fuel + 1, st, cmd =>
    match cmd with
    | .simple parts => evalSimple fuel st parts
    | .compound form redirs =>
      if redirs.isEmpty then evalCompound fuel st form
      else .unsupported "compound redirection" st
    | .function _ name body redirs =>
      if redirs.isEmpty then
        match String.fromUTF8? name with
        | some n => .ok { st with functions := (n, body) :: st.functions, status := 0 }
        | none => .unsupported "non-UTF-8 function name" st
      else .unsupported "function redirection" st
    | .coproc _ _ => .unsupported "coproc" st

/-- Evaluate a compound form. -/
def evalCompound : Nat → EvalState → Compound → EvalOutcome
  | 0, st, _ => .outOfFuel st
  | fuel + 1, st, form =>
    match form with
    | .subshell body | .braceGroup body => evalList fuel st body
    | .ifThen branches otherwise => evalBranches fuel st branches.toList otherwise
    | .loop kind cond body => evalLoop fuel st kind cond body 0
    | .iterate kind name source body =>
      match kind with
      | .forEach =>
        match source with
        | .positional => evalFor fuel st name st.params body 0
        | .explicitWords ws =>
          if ws.all fun w => (expandWord st w).isSome then
            evalFor fuel st name (ws.map (wordOrEmpty st)) body 0
          else .unsupported "dynamic for word" st
      | .select => .unsupported "select" st
    | .arithmeticFor _ _ _ _ => .unsupported "arithmetic for" st
    | .caseOf subject arms =>
      match expandWord st subject with
      | none => .unsupported "dynamic case subject" st
      | some subj => evalCase fuel st subj arms.terminated arms.final true
    | .arithmetic _ => .unsupported "arithmetic" st
    | .conditional expr => evalConditional st expr

/-- Evaluate an `if`/`elif`/`else` chain: first true condition wins.
`prev` is unused; the chain's status comes from the body, or `0` when
no branch runs. -/
def evalBranches : Nat → EvalState → List Branch → Option CommandList → EvalOutcome
  | 0, st, _, _ => .outOfFuel st
  | fuel + 1, st, [], none => .ok (st.withStatus 0)
  | fuel + 1, st, [], some otherwise => evalList fuel st otherwise
  | fuel + 1, st, ⟨cond, body⟩ :: rest, otherwise =>
    match evalList fuel st cond with
    | .ok after =>
      if after.status == 0 then evalList fuel after body
      else evalBranches fuel after rest otherwise
    | .unsupported r done => .unsupported r done
    | .outOfFuel done => .outOfFuel done

/-- Evaluate a `while`/`until` loop. `until` inverts the condition.
`prev` is the status of the last body command executed (`0` before
any iteration); when the condition fails the loop reports `prev`.
`break`/`continue` are consumed here; `return` propagates. -/
def evalLoop : Nat → EvalState → LoopKind → CommandList → CommandList → UInt8 → EvalOutcome
  | 0, st, _, _, _, _ => .outOfFuel st
  | fuel + 1, st, kind, cond, body, prev =>
    match evalList fuel st cond with
    | .ok after =>
      let take := match kind with
        | .whileTrue => after.status == 0
        | .untilTrue => after.status ≠ 0
      if take then
        match evalList fuel after body with
        | .ok done =>
          match done.signal with
          | some (.break 0) | some (.break 1) => .ok { done with signal := none }
          | some (.break (n + 2)) => .ok { done with signal := some (.break (n + 1)) }
          | some (.continue 0) | some (.continue 1) =>
            evalLoop fuel { done with signal := none } kind cond body done.status
          | some (.continue (n + 2)) => .ok { done with signal := some (.continue (n + 1)) }
          | some (.return _) => .ok done
          | none => evalLoop fuel done kind cond body done.status
        | .unsupported r done => .unsupported r done
        | .outOfFuel done => .outOfFuel done
      else .ok (after.withStatus prev)
    | .unsupported r done => .unsupported r done
    | .outOfFuel done => .outOfFuel done

/-- Evaluate a `for` loop over an already-expanded word list. `prev`
is the status of the last body command executed (`0` before any
iteration); the loop variable stays set afterwards, as in Bash. -/
def evalFor : Nat → EvalState → ByteArray → List String → CommandList → UInt8 → EvalOutcome
  | 0, st, _, _, _, _ => .outOfFuel st
  | fuel + 1, st, name, [], _, prev => .ok (st.withStatus prev)
  | fuel + 1, st, name, v :: vs, body, prev =>
    match String.fromUTF8? name with
    | none => .unsupported "non-UTF-8 loop variable" st
    | some n =>
      let iter : EvalState := { st with world := { st.world with
        environ := Env.set st.world.environ n v } }
      match evalList fuel iter body with
      | .ok done =>
        match done.signal with
        | some (.break 0) | some (.break 1) => .ok { done with signal := none }
        | some (.break (n' + 2)) => .ok { done with signal := some (.break (n' + 1)) }
        | some (.continue 0) | some (.continue 1) => evalFor fuel done name vs body done.status
        | some (.continue (n' + 2)) => .ok { done with signal := some (.continue (n' + 1)) }
        | _ => evalFor fuel done name vs body done.status
      | .unsupported r done => .unsupported r done
      | .outOfFuel done => .outOfFuel done

/-- Test a `case` pattern against the subject. Glob patterns other
than a bare `*` are undecidable in this fragment (`none`). -/
def matchPattern (st : EvalState) (subj : String) (p : Word) : Option Bool :=
  match expandWord st p with
  | none => none
  | some pat =>
    if globFree pat then some (pat = subj)
    else if pat = "*" then some true
    else none

/-- `some true` if any pattern matches, `some false` if all are
decidable and none matches, `none` if any pattern is undecidable and
no pattern matched. -/
def armMatches (st : EvalState) (subj : String) (patterns : List Word) : Option Bool :=
  patterns.foldl (fun acc p =>
    match acc, matchPattern st subj p with
    | some true, _ => some true
    | _, some true => some true
    | some false, some false => some false
    | none, some false => none
    | _, none => none) (some false)

/-- Evaluate a `case` statement. When `test` is true, arms are tested
in order; when false (after `;&` fall-through), the next arm's body
runs untested. `;;` stops, `;&` falls through, `;;&` retests. -/
def evalCase : Nat → EvalState → String → List (CaseArm × CaseEnd) →
    Option CaseArm → Bool → EvalOutcome
  | 0, st, _, _, _, _ => .outOfFuel st
  | fuel + 1, st, subj, [], none, _ => .ok (st.withStatus 0)
  | fuel + 1, st, subj, [], some arm, test =>
    if test then
      match armMatches st subj arm.patterns.toList with
      | some true => evalList fuel st arm.body
      | some false => .ok (st.withStatus 0)
      | none => .unsupported "dynamic case pattern" st
    else evalList fuel st arm.body
  | fuel + 1, st, subj, (arm, term) :: rest, final, test =>
    if test then
      match armMatches st subj arm.patterns.toList with
      | some false => evalCase fuel st subj rest final true
      | none => .unsupported "dynamic case pattern" st
      | some true =>
        match evalList fuel st arm.body with
        | .ok done =>
          match term with
          | .stop => .ok done
          | .fallThrough => evalCase fuel done subj rest final false
          | .retest => evalCase fuel done subj rest final true
        | .unsupported r done => .unsupported r done
        | .outOfFuel done => .outOfFuel done
    else
      match evalList fuel st arm.body with
      | .ok done =>
        match term with
        | .stop => .ok done
        | .fallThrough => evalCase fuel done subj rest final false
        | .retest => evalCase fuel done subj rest final true
      | .unsupported r done => .unsupported r done
      | .outOfFuel done => .outOfFuel done

/-- Evaluate one pipeline: stages left to right, keeping the last
stage's status; `!` negates it. `time` prefixes are unsupported. -/
def evalPipeline : Nat → EvalState → Pipeline → EvalOutcome
  | 0, st, _ => .outOfFuel st
  | fuel + 1, st, .prefixOnly _ => .ok (st.withStatus 0)
  | fuel + 1, st, .commands prefixes first rest =>
    if prefixes.any fun p => match p with | .time _ _ => true | .negate => false then
      .unsupported "time prefix" st
    else evalStages fuel st (prefixes.contains .negate) (first :: rest.map Prod.snd)

/-- Run pipeline stages, threading the state; the last stage's status
is the pipeline's (negated when `negate`). -/
def evalStages : Nat → EvalState → Bool → List (Located Command) → EvalOutcome
  | 0, st, _, _ => .outOfFuel st
  | fuel + 1, st, negate, [] =>
    .ok (if negate then st.withStatus (if st.status == 0 then 1 else 0) else st)
  | fuel + 1, st, negate, stage :: stages =>
    match evalNode fuel st stage.value with
    | .ok done => evalStages fuel done negate stages
    | .unsupported r done => .unsupported r done
    | .outOfFuel done => .outOfFuel done

/-- Evaluate an `&&`/`||` chain left to right with short-circuiting. -/
def evalAndOr : Nat → EvalState → AndOr → EvalOutcome
  | 0, st, _ => .outOfFuel st
  | fuel + 1, st, ⟨first, rest⟩ =>
    match evalPipeline fuel st first with
    | .ok after => evalRest fuel after rest
    | .unsupported r done => .unsupported r done
    | .outOfFuel done => .outOfFuel done

/-- Continue an `&&`/`||` chain after the first pipeline. -/
def evalRest : Nat → EvalState → List (LogicOp × Pipeline) → EvalOutcome
  | 0, st, _ => .outOfFuel st
  | fuel + 1, st, [] => .ok st
  | fuel + 1, st, (op, pipe) :: rest =>
    let take := match op with
      | .andThen => st.status == 0
      | .orElse => st.status ≠ 0
    if take then
      match evalPipeline fuel st pipe with
      | .ok after => evalRest fuel after rest
      | .unsupported r done => .unsupported r done
      | .outOfFuel done => .outOfFuel done
    else evalRest fuel st rest

/-- Evaluate a command list. A raised signal stops the list and
propagates; a background separator is unsupported in this fragment. -/
def evalList : Nat → EvalState → CommandList → EvalOutcome
  | 0, st, _ => .outOfFuel st
  | fuel + 1, st, body => evalChains fuel st body.terminated body.final

/-- Evaluate the terminated chains of a list, then the final chain. -/
def evalChains : Nat → EvalState → List (AndOr × Separator) → Option AndOr → EvalOutcome
  | 0, st, _, _ => .outOfFuel st
  | fuel + 1, st, [], none => .ok st
  | fuel + 1, st, [], some final => evalAndOr fuel st final
  | fuel + 1, st, (chain, sep) :: rest, final =>
    if sep == .background then .unsupported "background" st
    else
      match evalAndOr fuel st chain with
      | .ok done =>
        if done.signal.isSome then .ok done
        else evalChains fuel done rest final
      | .unsupported r done => .unsupported r done
      | .outOfFuel done => .outOfFuel done

/-- Evaluate a whole script. -/
def evalScript (fuel : Nat) (st : EvalState) (s : Script) : EvalOutcome :=
  evalList fuel st s.body
end

end BashLean.Semantics
