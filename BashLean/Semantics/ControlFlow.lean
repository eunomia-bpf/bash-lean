import BashLean.Semantics.Builtins
import BashLean.Semantics.Echo
import BashLean.Semantics.ExitFlow
import BashLean.Semantics.Redirection
import BashLean.Semantics.SimpleCommand
import BashLean.Semantics.Conditional
import BashLean.Semantics.FileTest
import BashLean.Semantics.Arithmetic
import BashLean.Semantics.ArithReplay
import BashLean.Semantics.StaticWordProofs
import BashLean.Parser.Parser

/-! # Generic shell control-flow evaluator

The first executable layer above the parser: a fuel-bounded evaluator
over `BashLean/OS` that runs a parsed `CommandList` the way Bash 5.2
does for the fragment it models, and fails closed with `none` for
everything outside that fragment. Nothing here is specific to a
command name or a trace: the same functions run any parsed script.

State is a `World` (the `BashLean/OS` process, descriptor and
filesystem state) plus the shell's `Env`. A result is the exit status
Bash would report, or `none` when the construct needs a feature this
layer does not model — command substitution, globs, tilde or brace
expansion, word splitting, arrays, subscripts, function calls and
definitions, coproc, pipelines of more than one stage, `select`,
`(( … ))` conditions outside arithmetic evaluation, `case` patterns
that are not statically determined, and every other dynamic form.
Failing closed is the point: an unmodelled construct is rejected,
never approximated.

What is modelled:

* A `CommandList` runs its chains in order, threading the world and
  the environment; a chain's status is its last executed pipeline's.
  A background separator (`&`) rejects: Bash runs the chain in a
  subshell concurrently, so its status is `0` and its effects race
  with the rest of the list. Failing closed is safer than pretending
  the chain runs synchronously.
* `&&` / `||` are left-associative and short-circuit on the current
  status. Each `!` negates a normal status, so an odd number of `!`
  prefixes inverts it and an even number leaves it unchanged;
  `exit` passes through unnegated, as in Bash. `time` is
  transparent.
* A simple command expands its leading assignments and its words with
  the statically determined fragment (`staticString?`). A command
  made only of assignments updates the environment and returns `0`.
  Prefix assignments to a real command are visible while the command
  runs and are restored afterwards, as in Bash. The builtins `true`,
  `false`, `:` and `exit` are modelled directly, `let` evaluates its
  arguments as arithmetic expressions and `return` reports `2` outside a
  function (this layer defines no functions), and the other builtins
  (`unmodelledBuiltins`) are rejected. Every other command name goes through `World.pathLookup`
  and `World.execve` against the same filesystem, so PATH search,
  search permissions and CLOEXEC handling are the OS model's, and a
  failed lookup reports `127` with the world unchanged. Immediate
  `false`, `:` and `exit` are modelled directly, `echo` writes its operands
  to descriptor `1` through the OS write path, `let` evaluates its arguments
  as arithmetic expressions, and `return` reports `2` outside a function (this
  layer defines no functions). The other builtins (`unmodelledBuiltins`) are rejected.
  Every other command name goes through `World.pathLookup` and `World.execve` against
  the same filesystem, so PATH search, search permissions and CLOEXEC handling are
  the OS model's, and a failed lookup reports `127` with the world unchanged. Immediate
  redirections are applied with `runRedirs` before the command runs,
  and their descriptor changes are restored with
  `restoreShellWorld` once the command has run, keeping the
  filesystem effects of the opens: Bash applies redirections to a
  copy of the descriptor table for a simple command, but a created
  or truncated file stays created or truncated.
* `{ …; }` groups run in the current environment and world; `( … )`
  subshells run in a forked child whose environment and descriptor
  changes do not leak back, while filesystem effects it makes stay
  shared. `if` / `elif` / `else`, `while` / `until`
  and `for` iterate over their bodies with fuel; `for` iterates over
  its statically expanded words. A `for` with `in` omitted iterates
  over the positional parameters, which `Env` does not model, so it
  rejects with `none` instead of claiming success with the body
  skipped; an explicit empty `in` still runs zero iterations.
  * `case` matches its statically expanded subject against patterns
  compiled by `compilePatParts` with a fuel-bounded backtracking
  matcher anchored at both ends (`*` consumes any byte run, `?` and
  bracket classes consume one byte, and extended patterns
  `?(…)`, `*(…)`, `+(…)`, `@(…)` and `!(…)` consume the repetitions
  of their alternatives), honouring `;;`, `;&` and `;;&`.
  `[[ … ]]` pattern comparisons (`=`, `==`, `!=`) match the expanded
  left operand against the right operand compiled by the same
  `compilePatParts` (quoted parts stay literal, unquoted expansions
  are re-read as glob syntax), and the numeric comparisons
  (`-eq`, `-ne`, `-lt`, `-le`, `-gt`, `-ge`) evaluate
  both operands as arithmetic with `evalArithText` (unset and
  non-numeric values read as `0`; an arithmetic error in an operand
  makes the comparison false, and increments and assignments inside
  a comparison persist for later conditions). `[[ … ]]` answers file
  tests from the OS filesystem; regexes and `-R` / `-o` options still
  reject.
  `((  …  ))` evaluates the
  arithmetic fragment and reports `0` when nonzero, `1` when zero.
  `[[ … ]]` evaluates the conditional fragment against the static
  word expansion.
* `(( expr ))` as a command and `for (( … ))` use the same verified
  arithmetic evaluator (`evalArithText`) as `$(( … ))`.

Fuel bounds every recursion that can loop: one unit per list chain,
one per pipeline stage, one per loop iteration, one per `case` arm.
Running out of fuel returns `none`, as does any unmodelled form.

The evaluator is deliberately pure in the same shape as `runRedirs`:
evaluators return `Option (ExitFlow × ShellState)`. `ExitFlow` is
`normal` for an ordinary completion and `exit` when `exit` ended the
enclosing shell; every sequencing form propagates `exit` without
running further commands, and only a subshell converts it back to
`normal`. The theorems below pin the sequencing laws that follow from
that shape: the empty list is the identity, a chain after a skipped
connector does not run, and the status of a chain is the status of
its last executed pipeline.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-- The exit status of a list when nothing in it runs. -/
def zeroStatus : UInt8 := 0

/-- Is the word exactly one unquoted literal part? Used to recognise
builtins and the `exit` argument without expanding anything else. -/
def isLiteralWord (w : Word) (s : String) : Bool :=
  match w.parts with
  | [.literal b] => b == s.toUTF8
  | _ => false

/-- The status `exit` reports: the argument as a decimal integer
modulo 256 when it is a plain integer, the previous status when no
argument is given, and `2` when the argument is not an integer, as
Bash 5.2 does. -/
def exitStatus (prev : UInt8) (args : List String) : Option UInt8 :=
  match args with
  | [] => some prev
  | [s] =>
    match digitsValue? s with
    | some n => some (n % 256).toUInt8
    | none => some 2
  | _ :: _ => none

/-- Is this `let` argument an error before evaluating? Only the
empty string is: a bare decimal number is a valid arithmetic
expression (`let "1"` succeeds, `let "0"` reports `1`), so it is
evaluated like any other argument. -/
def letArgIsError (s : String) : Bool :=
  s.isEmpty

/-- Run `let`'s arguments, stopping at the first error. The status
is the last argument's when all succeed, `1` on an error or when
there are no arguments, and the environment reached at the error
(including mutations completed before it) is kept. -/
def evalLetArgs (env : Env) (args : List String) : UInt8 × Env :=
  match args with
  | [] => (1, env)
  | a :: rest =>
    if letArgIsError a then (1, env)
    else
      match evalArithText env a with
      | .err env' => (1, env')
      | .ok v env' =>
        match rest with
        | [] => ((if v == 0 then 1 else 0), env')
        | _ =>
          match evalLetArgs env' rest with
          | (st, env'') => (st, env'')

/-- Put each prefix-assignment name back to its value in `before`
(removing it when it was absent), in reverse order so an earlier
assignment to the same name wins over a later one, as in Bash
when the prefix assignment's value is restored. -/
def restorePrefix (before after : Env)
    (assignments : List (Located (Assignment Word))) : Env :=
  assignments.reverse.foldl (fun env a =>
    match String.fromUTF8? a.value.name with
    | none => env
    | some name =>
      match Env.lookup before name with
      | some v => Env.set env name v
      | none => Env.delete env name) after

/-- Run an external command through the OS model: PATH lookup, then
`execve` in the loaded world. A lookup failure reports `127` and a
load failure reports `126`, with the world unchanged, matching
Bash 5.2. -/
def runExternal (w : World) (env : Env) (name : String)
    (args : List String) : Option (UInt8 × World) :=
  match w.pathLookup env name with
  | none => some (127, w)
  | some (path, _) =>
    match w.execve path (name :: args) env with
    | (.ok _, w') => some (0, w')
    | (.error _, _) => some (126, w)
    | (.blocked, _) => none
    | (.unsupported _, _) => none

/-- A selected empty case arm succeeds without executing a command.
Its result can therefore differ from the status visible to the next
command after fall-through or retesting. -/
def caseArmStatus (body : CommandList) (st : UInt8) : UInt8 :=
  if body.terminated.isEmpty && body.final.isNone then 0 else st

mutual

/-- Expand a simple command's leading assignments and words, then run
it. Redirections run before the assignments, unless there is no command
word. They run in source order; the descriptor changes
they make belong to the command alone, so the process-local view is
restored to the pre-command world once the command has run, keeping
the filesystem effects of the opens (an external command keeps the
world `execve` produced). -/
def evalSimple (fuel : Nat) (state : ShellState) (prev : UInt8)
    (parts : OneOrMore (SimplePart)) : Option FlowResult :=
  let ⟨w, env⟩ := state
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let redirs := redirections parts.toList
    let words : List Word := parts.toList.filterMap fun p =>
      match p with | .word arg => some arg | _ => none
    let assignments := leadingAssignments parts.toList
    match expandArgs env words with
    | none => none
    | some [] =>
      match expandPrefix fuel env assignments with
      | none => none
      | some envRun =>
        match runRedirs w envRun redirs with
        | (.ok (), wSetup) => some (.normal 0, (restoreShellWorld w wSetup, envRun))
        | (.error _, wSetup) => some (.normal 1, (restoreShellWorld w wSetup, envRun))
        | _ => none
    | some (name :: args) =>
      match runRedirs w env redirs with
      | (.error _, wSetup) => some (.normal 1, (restoreShellWorld w wSetup, env))
      | (.blocked, _) => none
      | (.unsupported _, _) => none
      | (.ok (), wSetup) =>
        match expandPrefix fuel env assignments with
        | none => none
        | some envRun =>
          match name with
          | "true" | ":" => some (.normal 0, (restoreShellWorld w wSetup, env))
          | "false" => some (.normal 1, (restoreShellWorld w wSetup, env))
          | "exit" =>
            match exitStatus prev args with
            | some st => some (.exit st, (restoreShellWorld w wSetup, env))
            | none => none
          | "let" =>
            -- `let` runs in the prefix-assignment environment and
            -- its mutations persist, but the prefix names go back
            -- to their pre-assignment values, as in Bash.
            let (st, envAfter) := evalLetArgs envRun args
            let envFinal := restorePrefix env envAfter assignments
            some (.normal st, (restoreShellWorld w wSetup, envFinal))
          | "echo" => match runEcho wSetup args with
            | some (st, wAfter) => some (.normal st, (restoreShellWorld w wAfter, env))
            | none => none
          | "return" =>
            -- No function definition is modelled, so there is no
            -- enclosing function to return from. Bash 5.2 still
            -- validates the arguments first: too many arguments
            -- report `1`, and a single argument that is not a plain
            -- integer (or no argument) reports `2`; the shell
            -- continues in every case.
            some (.normal (if args.length > 1 then 1 else 2),
              (restoreShellWorld w wSetup, env))
          | _ =>
            if unmodelledBuiltins.contains name then none else
            match runExternal wSetup envRun name args with
            | some (st, wAfter) => some (.normal st, (restoreShellWorld w wAfter, env))
            | none => none

/-- Run one command. `fuel` bounds compound recursion; simple commands
delegate to `evalSimple`. -/
def evalCommand (fuel : Nat) (state : ShellState) (prev : UInt8)
    (cmd : Command) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match cmd with
    | .simple parts => evalSimple fuel state prev parts
    | .compound form redirs => evalCompound fuel state prev form redirs
    | .function _ _ _ _ => none
    | .coproc _ _ => none

/-- Run a compound command form. Its redirections apply around the
form in the same way as a simple command's: set up, run the form in
the setup world, then restore the pre-command process-local view,
keeping the filesystem effects of the opens and of the body. A
subshell's environment changes are discarded and its `exit` becomes
an ordinary status; a subshell's child process is dropped with the
restored process table, while its filesystem writes survive. -/
def evalCompound (fuel : Nat) (state : ShellState) (prev : UInt8)
    (form : Compound) (redirs : List Redirection) : Option FlowResult :=
  let ⟨w, env⟩ := state
  match runRedirs w env redirs with
    | (.error _, wSetup) => some (.normal 1, (restoreShellWorld w wSetup, env))
    | (.blocked, _) => none
    | (.unsupported _, _) => none
    | (.ok (), wSetup) =>
    match evalCompoundBody fuel (wSetup, env) prev form with
    | none => none
    | some (flow, (wAfter, envAfter)) =>
      match form with
      | .subshell _ => some (.normal (flowStatus flow), (restoreShellWorld w wAfter, env))
      | _ => some (flow, (restoreShellWorld w wAfter, envAfter))

/-- Run a compound form in the state its redirections produced. -/
def evalCompoundBody (fuel : Nat) (state : ShellState) (prev : UInt8)
    (form : Compound) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match form with
    | .braceGroup body => evalList fuel state prev body
    | .subshell body =>
      -- Fork the child. The child's environment changes and its
      -- process-local view are discarded by the caller, but the
      -- filesystem writes it makes stay in the shared inode table,
      -- and the status is the child's last status.
      match state.1.fork with
      | (.ok _, wChild) =>
        match evalList fuel (wChild, state.2) prev body with
        | none => none
        | some (flow, childState) => some (.normal (flowStatus flow), childState)
      | (.error _, _) => some (.normal 1, state)
      | (.blocked, _) => none
      | (.unsupported _, _) => none
    | .ifThen branches otherwise => evalIf fuel state prev branches otherwise
    | .loop kind condition body => evalLoop fuel state prev kind condition body
    | .iterate kind name source body => evalIterate fuel state prev kind name source body
    | .arithmeticFor init test step body => evalArithFor fuel state prev init test step body
    | .caseOf subject arms => evalCase fuel state prev subject arms
    | .arithmetic expr => evalArithCommand state prev expr
    | .conditional expr => evalConditional fuel state prev expr

/-- Evaluate an `if` / `elif` / `else` chain. A branch runs only
when its condition's status is `0`; a condition that never succeeds
runs `otherwise`, or returns `0` when there is none, as in Bash.
The selected body and the next `elif` condition see the status of
the condition that selected them, as in Bash. -/
def evalIf (fuel : Nat) (state : ShellState) (prev : UInt8)
    (branches : OneOrMore (BranchF Command))
    (otherwise : Option CommandList) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match evalList fuel state prev branches.first.condition with
    | none => none
    | some (flow, state') =>
      if flowIsExit flow then some (flow, state')
      else if flowStatus flow == 0 then evalList fuel state' (flowStatus flow) branches.first.body
      else
        match branches.rest with
        | [] =>
          match otherwise with
          | none => some (.normal 0, state')
          | some body => evalList fuel state' (flowStatus flow) body
        | b :: rest =>
          evalIf fuel state' (flowStatus flow) ⟨b, rest⟩ otherwise

/-- Run a `while` / `until` loop, one condition-and-body round per
unit of fuel. The status is the body's last status, or `0` when the
body never runs. -/
def evalLoop (fuel : Nat) (state : ShellState) (prev : UInt8)
    (kind : LoopKind) (condition body : CommandList) :
    Option FlowResult :=
  evalLoopLast fuel state prev kind condition body 0

/-- One round of a `while` / `until` loop, threading the last body
status: a loop reports the last body status, or `0` when the body
never ran, as Bash 5.2 does. -/
def evalLoopLast (fuel : Nat) (state : ShellState) (prev : UInt8)
    (kind : LoopKind) (condition body : CommandList) (last : UInt8) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match evalList fuel state prev condition with
    | none => none
    | some (flow, state') =>
      if flowIsExit flow then some (flow, state')
      else
        let shouldRun := match kind with
          | .whileTrue => flowStatus flow == 0
          | .untilTrue => flowStatus flow != 0
        if shouldRun then
          match evalList fuel state' (flowStatus flow) body with
          | none => none
          | some (bodyFlow, bodyState) =>
            if flowIsExit bodyFlow then some (bodyFlow, bodyState)
            else
              match evalLoopLast fuel bodyState (flowStatus bodyFlow) kind condition body
                  (flowStatus bodyFlow) with
              | none => none
              | some (loopFlow, finalState) => some (loopFlow, finalState)
        else some (.normal last, state')

/- Run a `for` / `select` loop. The loop variable is set before
each body run; the status is the body's last status, or `0` when
there is no iteration. `select` prompts on the terminal, which this
layer does not model, so it rejects. An omitted `in` iterates over
the positional parameters, which the environment model does not
carry, so that source rejects too rather than reporting success
without running the body; an explicit empty `in` still runs zero
iterations. -/
def evalIterate (fuel : Nat) (state : ShellState) (prev : UInt8)
    (kind : IterationKind) (name : ByteArray)
    (source : IterationSource Word) (body : CommandList) :
    Option FlowResult :=
  match kind with
  | .select => none
  | .forEach =>
    match String.fromUTF8? name with
    | none => none
    | some varName =>
      if !assignNameOk name then none
      else
        match source with
        | .positional => none
        | .explicitWords words =>
          match expandArgs state.2 words with
          | none => none
          | some values => evalIterateValues fuel state prev varName values body 0

/-- Iterate over already-expanded values, one body run per unit of
fuel, threading the environment so assignments inside the body see
the current loop variable. The status is the last body status, or
`0` when there is no iteration, as in Bash. -/
def evalIterateValues (fuel : Nat) (state : ShellState) (prev : UInt8)
    (varName : String) (values : List String) (body : CommandList) (last : UInt8) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match values with
    | [] => some (.normal last, state)
    | v :: rest =>
      let nextState := (state.1, Env.set state.2 varName v)
      match evalList fuel nextState prev body with
      | none => none
      | some (flow, state') =>
        if flowIsExit flow then some (flow, state')
        else
          match evalIterateValues fuel state' (flowStatus flow) varName rest body
              (flowStatus flow) with
          | none => none
          | some (restFlow, finalState) => some (restFlow, finalState)

/-- Evaluate one arithmetic field of a `for (( … ))` header. An
absent field is a no-op; a present field must expand statically and
evaluate, threading the environment. -/
def evalArithField (env : Env) (field : Option Word) : Option Env :=
  match field with
  | none => some env
  | some w =>
    match staticString? env w with
    | none => none
    | some src =>
      match evalArithText env src with
      | .err _ => none
      | .ok _ env' => some env'

/-- Whether an arithmetic field evaluates to a nonzero value, for
the `for (( … ))` test. An absent test always passes. -/
def arithFieldNonzero (env : Env) (field : Option Word) : Option (Bool × Env) :=
  match field with
  | none => some (true, env)
  | some w =>
    match staticString? env w with
    | none => none
    | some src =>
      match evalArithText env src with
      | .err _ => none
      | .ok v env' => some (v != 0, env')

/-- Run a `for (( init; test; step )) body` loop. The init runs
once; each iteration tests, runs the body, then runs the step. The
status is the body's last status, or `0` when the body never runs. -/
def evalArithFor (fuel : Nat) (state : ShellState) (prev : UInt8)
    (init test step : Option Word) (body : CommandList) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match evalArithField state.2 init with
    | none => none
    | some envInit =>
      evalArithForRound fuel (state.1, envInit) prev test step body

/-- One round of a `for (( … ))` loop after the init. -/
def evalArithForRound (fuel : Nat) (state : ShellState) (prev : UInt8)
    (test step : Option Word) (body : CommandList) :
    Option FlowResult :=
  evalArithForRoundLast fuel state prev test step body 0

/-- One round of a `for (( … ))` loop, threading the last body status
as `evalLoopLast` does for `while` / `until`. -/
def evalArithForRoundLast (fuel : Nat) (state : ShellState) (prev : UInt8)
    (test step : Option Word) (body : CommandList) (last : UInt8) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match arithFieldNonzero state.2 test with
    | none => none
    | some (go, envTest) =>
      if !go then some (.normal last, (state.1, envTest))
      else
        match evalList fuel (state.1, envTest) prev body with
        | none => none
        | some (flow, bodyState) =>
          if flowIsExit flow then some (flow, bodyState)
          else
            match evalArithField bodyState.2 step with
            | none => none
            | some envStep =>
              match evalArithForRoundLast fuel (bodyState.1, envStep) (flowStatus flow) test
                  step body (flowStatus flow) with
              | none => none
              | some (restFlow, finalState) => some (restFlow, finalState)

/-- Whether any pattern of an arm matches the subject. -/
def caseArmMatches (env : Env) (subject : List UInt8)
    (patterns : OneOrMore Word) : Option Bool :=
  casePatternsMatches env subject patterns.toList

/-- Whether any pattern in a list matches, expanding each pattern
statically first. Patterns are glob words (`*`, `?`, bracket
classes and extended patterns), not static strings, so they
compile through `compilePatParts`. A pattern that cannot compile
rejects the whole arm. -/
def casePatternsMatches (env : Env) (subject : List UInt8) :
    List Word → Option Bool
  | [] => some false
  | w :: ws =>
      match casePatMatches env subject w with
      | none => none
      | some true => some true
      | some false => casePatternsMatches env subject ws

/-- Run a `case` statement. The subject expands statically; arms are
tested in order until one matches. `;;` ends the statement, `;&`
falls through to the next arm's body without testing it, and `;;&`
retests the following arms against the same subject. -/
def evalCase (fuel : Nat) (state : ShellState) (prev : UInt8)
    (subject : Word) (arms : CaseArmsF Command) : Option FlowResult :=
  match staticString? state.2 subject with
  | none => none
  | some subjectStr =>
    evalCaseArms fuel state prev subjectStr.toUTF8.toList arms true

/-- Before any arm has run, a case with no matches succeeds. -/
def evalCaseArms (fuel : Nat) (state : ShellState) (prev : UInt8)
    (subject : List UInt8) (arms : CaseArmsF Command) (test : Bool) :
    Option FlowResult :=
  evalCaseArmsLast fuel state prev subject arms test 0

/-- Scan the remaining arms. `last` is the result of the most recent
selected arm, initially zero. `prev` is the previous command status
passed to the next body. A miss changes neither. After `;&` the next
arm runs without testing its patterns, even when they cannot compile. -/
def evalCaseArmsLast (fuel : Nat) (state : ShellState) (prev : UInt8)
    (subject : List UInt8) (arms : CaseArmsF Command) (test : Bool) (last : UInt8) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match arms.terminated with
    | [] =>
      match arms.final with
      | none => some (.normal last, state)
      | some arm =>
        match (if test then caseArmMatches state.2 subject arm.patterns else some true) with
        | none => none
        | some false => some (.normal last, state)
        | some true =>
          match evalList fuel state prev arm.body with
          | none => none
          | some (flow, next) =>
            if flowIsExit flow then some (flow, next)
            else some (.normal (caseArmStatus arm.body (flowStatus flow)), next)
    | (arm, ce) :: rest =>
      let tail : CaseArmsF Command := ⟨rest, arms.final⟩
      match (if test then caseArmMatches state.2 subject arm.patterns else some true) with
      | none => none
      | some false => evalCaseArmsLast fuel state prev subject tail true last
      | some true =>
        match evalList fuel state prev arm.body with
        | none => none
        | some (flow, next) =>
          if flowIsExit flow then some (flow, next)
          else
            let result := caseArmStatus arm.body (flowStatus flow)
            match ce with
            | .stop => some (.normal result, next)
            | .fallThrough =>
              evalCaseArmsLast fuel next (flowStatus flow) subject tail false result
            | .retest =>
              evalCaseArmsLast fuel next (flowStatus flow) subject tail true result


/-- Run `(( expr ))` as a command. The expression expands statically
and evaluates; the status is `0` for a nonzero value and `1` for
zero, and an arithmetic error reports `1`, as in Bash. -/
def evalArithCommand (state : ShellState) (_prev : UInt8) (expr : Word) :
    Option FlowResult :=
  let ⟨w, env⟩ := state
  match staticString? env expr with
  | none => none
  | some src =>
    match evalArithText env src with
    | .err env' => some (.normal 1, (w, env'))
    | .ok v env' => some (.normal (if v == 0 then 1 else 0), (w, env'))

/-- Evaluate a `[[ … ]]` conditional. Only the static word fragment
is expanded; regexes and `-R` / `-o` options reject. File tests are
answered from the world's filesystem by `fileTest` / `fileTest2`. -/
def evalConditional (fuel : Nat) (state : ShellState) (prev : UInt8)
    (expr : Conditional Word) : Option FlowResult :=
  match evalConditionalBool fuel state.1 state.2 expr with
  | none => none
  | some (b, env') => some (.normal (if b then 0 else 1), (state.1, env'))

/-- The boolean value of a conditional expression together with the
environment after evaluating it, or `none` when a sub-form is
outside the static fragment. Numeric comparisons thread the
environment through their operands; a short-circuited operand is
never evaluated, so it cannot mutate the environment. File tests
read the world, which evaluating a conditional never changes. -/
def evalConditionalBool (fuel : Nat) (world : World) (env : Env)
    (expr : Conditional Word) : Option (Bool × Env) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match expr with
    | .word w =>
      match staticString? env w with
      | none => none
      | some s => some (s != "", env)
    | .negate arg =>
      match evalConditionalBool fuel world env arg with
      | none => none
      | some (b, env') => some (!b, env')
    | .group arg => evalConditionalBool fuel world env arg
    | .connect .andThen lhs rhs =>
      match evalConditionalBool fuel world env lhs with
      | none => none
      | some (false, env') => some (false, env')
      | some (true, env') => evalConditionalBool fuel world env' rhs
    | .connect .orElse lhs rhs =>
      match evalConditionalBool fuel world env lhs with
      | none => none
      | some (true, env') => some (true, env')
      | some (false, env') => evalConditionalBool fuel world env' rhs
    | .unary op w =>
      if isFileTest op then
        match staticString? env w with
        | none => none
        | some s => some (fileTest world op s, env)
      else
        match op, staticString? env w with
        | .emptyString, some s => some (s == "", env)
        | .nonemptyString, some s => some (s != "", env)
        | .variableSet, some n => some ((Env.lookup env n).isSome, env)
        | _, _ => none
    | .binary .matchSingle lhs rhs =>
      match matchPattern env lhs rhs with
      | none => none
      | some b => some (b, env)
    | .binary .matchDouble lhs rhs =>
      match matchPattern env lhs rhs with
      | none => none
      | some b => some (b, env)
    | .binary .noMatch lhs rhs =>
      match matchPattern env lhs rhs with
      | none => none
      | some b => some (!b, env)
    | .binary op lhs rhs =>
      if isFileTest2 op then
        match staticString? env lhs, staticString? env rhs with
        | some a, some b => some (fileTest2 world op a b, env)
        | _, _ => none
      else
        match op with
        | .eq => matchArith env .eq lhs rhs
        | .ne => matchArith env .ne lhs rhs
        | .lt => matchArith env .lt lhs rhs
        | .le => matchArith env .le lhs rhs
        | .gt => matchArith env .gt lhs rhs
        | .ge => matchArith env .ge lhs rhs
        | _ =>
          match op, staticString? env lhs, staticString? env rhs with
          | .before, some a, some b => some (a < b, env)
          | .after, some a, some b => some (a > b, env)
          | _, _, _ => none

/-- Run one pipeline. Only a single stage is modelled: a multi-stage
pipeline needs the fork/pipe wiring that `planStageWire` plans but
no layer yet executes, so it rejects. Each `!` prefix negates the
stage's status, so an odd number inverts it and an even number
leaves it unchanged; `time` prefixes are transparent. -/
def evalPipeline (fuel : Nat) (state : ShellState) (prev : UInt8)
    (pipe : Pipeline) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match pipe with
    | .prefixOnly prefixes =>
      -- A pipeline with only prefixes behaves as if its command
      -- succeeded: an odd number of `!` gives `1`, an even number `0`,
      -- whatever the previous status was.
      some (.normal (if prefixes.toList.countP (· == .negate) % 2 == 1 then 1 else 0), state)
    | .commands prefixes first rest =>
      if !rest.isEmpty then none
      else
        match evalCommand fuel state prev first.value with
        | none => none
        | some (flow, state') =>
          -- `!` negates a normal status but passes `exit` through
          -- unnegated, as in Bash.
          if flowIsExit flow then some (flow, state')
          else some (.normal (if prefixes.countP (· == .negate) % 2 == 1 then
              (if flowStatus flow == 0 then 1 else 0) else flowStatus flow), state')

/-- Run one `&&` / `||` chain. Each connector tests the current
status: `&&` runs the next pipeline only when it is `0`, `||` only
when it is not. The chain's status is the last executed pipeline's.
Connectors are evaluated left to right. -/
def evalAndOr (fuel : Nat) (state : ShellState) (prev : UInt8)
    (chain : AndOr) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match evalPipeline fuel state prev chain.first with
    | none => none
    | some (flow, state') =>
      if flowIsExit flow then some (flow, state')
      else evalAndOrRest fuel state' (flowStatus flow) chain.rest

/-- Run the remaining connectors of a chain, threading the current
status and state. -/
def evalAndOrRest (fuel : Nat) (state : ShellState) (cur : UInt8)
    (rest : List (LogicOp × Pipeline)) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match rest with
    | [] => some (.normal cur, state)
    | (op, pipe) :: more =>
      let run := match op with
        | .andThen => cur == 0
        | .orElse => cur != 0
      if !run then evalAndOrRest fuel state cur more
      else
        match evalPipeline fuel state cur pipe with
        | none => none
        | some (flow, state') =>
          if flowIsExit flow then some (flow, state')
          else evalAndOrRest fuel state' (flowStatus flow) more

/-- Run a command list: its terminated chains in order, then the
final chain if present. A `;` or newline separator sequences the
chains; a background separator (`&`) rejects the list, since the
chain would run concurrently in a subshell. The status is the last
chain's. The empty list preserves the previous status and state. -/
def evalList (fuel : Nat) (state : ShellState) (prev : UInt8)
    (body : CommandList) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    evalListChains fuel state prev body.terminated body.final

/-- Run the terminated chains, then the final chain. A background
separator rejects: the chain runs in a subshell concurrently, so its
status is `0` and its effects race with the rest of the list. -/
def evalListChains (fuel : Nat) (state : ShellState) (prev : UInt8)
    (terminated : List (AndOr × Separator)) (final : Option AndOr) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match terminated with
    | [] =>
      match final with
      | none => some (.normal prev, state)
      | some chain => evalAndOr fuel state prev chain
    | (chain, .background) :: _ => none
    | (chain, _) :: rest =>
      match evalAndOr fuel state prev chain with
      | none => none
      | some (flow, state') =>
        if flowIsExit flow then some (flow, state')
        else evalListChains fuel state' (flowStatus flow) rest final

end

/-- Run a parsed script from a fresh shell state. The initial status
is `0`. -/
def evalScript (fuel : Nat) (state : ShellState) (script : Script) :
    Option FlowResult :=
  evalList fuel state 0 script.body

end BashLean.Semantics
