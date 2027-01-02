import BashLean.Semantics.Redirection
import BashLean.Semantics.Arithmetic
import BashLean.Semantics.StaticWordProofs
import BashLean.Parser.Parser
import BashLean.Semantics.ExitFlow

/-!
# Generic shell control-flow evaluator

The first executable layer above the parser: a fuel-bounded evaluator
over `BashLean/OS` that runs a parsed `CommandList` the way Bash 5.2
does for the fragment it models, and fails closed with `none` for
everything outside that fragment. Nothing here is specific to a
command name or a trace: the same functions run any parsed script.

State is a `World` (the `BashLean/OS` process, descriptor and
filesystem state) plus the shell's `Env`. A result is an `ExitFlow` —
either an ordinary status or an `exit` that ends the enclosing shell
— plus the new state, or `none` when the construct needs a feature
this layer does not model: command substitution, globs, tilde or
brace expansion, word splitting, arrays, subscripts, function calls
and definitions, coproc, pipelines of more than one stage, `select`,
`(( … ))` conditions outside arithmetic evaluation, `case` patterns
that are not statically determined, and every other dynamic form.
Failing closed is the point: an unmodelled construct is rejected,
never approximated. An `exit` propagates through lists, `&&`/`||`
chains, conditions and loop bodies without running anything further,
and `!` does not negate it; only a subshell boundary turns it back
into an ordinary status, so the parent shell continues.

What is modelled:

* A `CommandList` runs its chains in order, threading the world and
  the environment; a chain's status is its last executed pipeline's.
  A background separator (`&`) is the same sequencing here: this
  layer runs the chain synchronously, so it has the same status and
  environment effect as `;` (concurrent execution needs the `OS`
  fork/switch machinery, which pipelines will use next).
* `&&` / `||` are left-associative and short-circuit on the current
  status. `!` negates, `time` is transparent.
* A simple command expands its leading assignments and its words with
  the statically determined fragment (`staticString?`). A command
  made only of assignments updates the environment and returns `0`.
  Prefix assignments to a real command are visible while the command
  runs and are restored afterwards, as in Bash. The builtins `true`,
  `false`, `:` and `exit` are modelled directly; `return`, `break`
  and `continue` are rejected (they need a calling frame, a loop, or
  both). Every other command name goes through `World.pathLookup`
  and `World.execve` against the same filesystem, so PATH search,
  search permissions and CLOEXEC handling are the OS model's, and a
  failed lookup reports `127` with the world unchanged. Immediate
  redirections are applied with `runRedirs` before the command runs,
  and are restored by discarding the world that setup produced —
  Bash applies redirections to a copy of the descriptor table for a
  simple command.
* `{ …; }` groups run in the current environment and world; `( … )`
  subshells run in a forked child whose environment and descriptor
  changes do not leak back, and an `exit` inside one is converted to
  an ordinary status so the parent continues. `if` / `elif` / `else`, `while` / `until`
  and `for` iterate over their bodies with fuel; `for` iterates over
  its statically expanded words, or over the positional parameters
  when `in` is omitted (an empty list here, since no argv is modelled).
  * `case` matches its statically expanded subject against patterns
  compiled to `GlobTok`s with a fuel-bounded backtracking glob
  matcher anchored at both ends (`*` consumes any byte run, `?` and
  bracket classes consume one byte), honouring `;;`, `;&` and `;;&`.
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
`evalList` returns `Option FlowResult`, an `ExitFlow` paired with the
new state. The theorems below pin the sequencing laws that follow
from that shape: the empty list is the identity, a chain after a
skipped connector does not run, and the status of a chain is the
status of its last executed pipeline.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-- The exit status of a list when nothing in it runs. -/
def zeroStatus : UInt8 := 0

/-- Is this word a plain variable name, as an assignment target must
be? Reuses the indirect-expansion name test. -/
def assignNameOk (n : ByteArray) : Bool :=
  match String.fromUTF8? n with
  | some s => isVarName s
  | none => false

/-- Apply one scalar assignment `name=value` whose value has already
expanded. An append `name+=value` concatenates onto the current
value (empty when unset), as in Bash. -/
def applyAssign (env : Env) (name : String) (op : AssignOp)
    (value : String) : Env :=
  match op, Env.lookup env name with
  | .set, _ => Env.set env name value
  | .append, some old => Env.set env name (old ++ value)
  | .append, none => Env.set env name value

/-- Apply one parsed assignment. Subscripted and array values are
outside this layer (`Env` has no arrays), so they reject. -/
def applyAssignment (env : Env) (a : Assignment Word) : Option Env :=
  match a.subscript with
  | some _ => none
  | none =>
    match String.fromUTF8? a.name with
    | none => none
    | some name =>
      if !assignNameOk a.name then none
      else match a.value with
        | .scalar w =>
          match staticString? env w with
          | some value => some (applyAssign env name a.op value)
          | none => none
        | .array _ => none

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

mutual

/-- Expand a simple command's leading assignments and words, then run
it. Redirections run first, in source order; the descriptor changes
they make belong to the command alone, so the world is restored to
the pre-command world once the command has run (an external command
keeps the world `execve` produced). -/
def evalSimple (fuel : Nat) (state : ShellState) (prev : UInt8)
    (parts : OneOrMore (SimplePart)) : Option FlowResult :=
  let ⟨w, env⟩ := state
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let redirs := redirections parts.toList
    match runRedirs w env redirs with
    | (.error _, _) => some (.normal 1, state)
    | (.blocked, _) => none
    | (.unsupported _, _) => none
    | (.ok (), wSetup) =>
      let words : List Word := parts.toList.filterMap fun p =>
        match p with | .word arg => some arg | _ => none
      -- Leading assignments only: the first non-assignment part ends
      -- the assignment prefix, as in Bash.
      let (pre, _rest) := splitAssignmentPrefix parts.toList
      match expandPrefix fuel env pre with
      | none => none
      | some envRun =>
        match words with
        | [] =>
          -- Assignment-only command: the new environment persists.
          some (.normal 0, (wSetup, envRun))
        | firstWord :: argWords =>
          match staticString? envRun firstWord with
          | none => none
          | some name =>
            match expandArgs envRun argWords with
            | none => none
            | some argStrings =>
              match name with
              | "true" | ":" => some (.normal 0, state)
              | "false" => some (.normal 1, state)
              | "exit" =>
                match exitStatus prev argStrings with
                | some st => some (.exit st, state)
                | none => none
              | "return" | "break" | "continue" => none
              | _ =>
                match runExternal wSetup envRun name argStrings with
                | some (st, wAfter) => some (.normal st, (wAfter, env))
                | none => none

/-- Split a simple command's parts into its leading assignment prefix
and the remainder, in order. -/
def splitAssignmentPrefix : List SimplePart → List (Located (Assignment Word)) × List SimplePart
  | [] => ([], [])
  | (.assignment a) :: rest =>
    let ⟨pre, tail⟩ := splitAssignmentPrefix rest
    (a :: pre, tail)
  | p :: rest => ([], p :: rest)

/-- Expand the assignment prefix in order, threading the environment.
The first failing assignment rejects the command. -/
def expandPrefix (fuel : Nat) (env : Env) : List (Located (Assignment Word)) → Option Env
  | [] => some env
  | a :: rest =>
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match applyAssignment env a.value with
      | none => none
      | some env' => expandPrefix fuel env' rest

/-- Expand argument words with the static fragment, in order. -/
def expandArgs (env : Env) : List Word → Option (List String)
  | [] => some []
  | w :: ws =>
    match staticString? env w with
    | none => none
    | some s =>
      match expandArgs env ws with
      | none => none
      | some rest => some (s :: rest)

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
the setup world, then restore the pre-command world unless the form
is a subshell, whose fork already restores it. -/
def evalCompound (fuel : Nat) (state : ShellState) (prev : UInt8)
    (form : Compound) (redirs : List Redirection) : Option FlowResult :=
  let ⟨w, env⟩ := state
  match runRedirs w env redirs with
  | (.error _, _) => some (.normal 1, state)
  | (.blocked, _) => none
  | (.unsupported _, _) => none
  | (.ok (), wSetup) =>
    match evalCompoundBody fuel (wSetup, env) prev form with
    | none => none
    | some (flow, (wAfter, envAfter)) =>
      -- A subshell boundary turns `exit` back into an ordinary
      -- status so the parent shell continues; other forms pass it on.
      match form, flow with
      | .subshell _, .exit st => some (.normal st, (w, envAfter))
      | _, _ => some (flow, (w, envAfter))

/-- Run a compound form in the state its redirections produced. -/
def evalCompoundBody (fuel : Nat) (state : ShellState) (prev : UInt8)
    (form : Compound) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match form with
    | .braceGroup body => evalList fuel state prev body
    | .subshell body =>
      -- Fork the child: descriptor and file changes stay in the
      -- child. The child's environment changes are discarded, but
      -- the status is the child's last status.
      match state.1.fork with
      | (.ok _, wChild) =>
        match evalList fuel (wChild, state.2) prev body with
        | none => none
        | some (flow, (_, _)) => some (flow, state)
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
runs `otherwise`, or returns `0` when there is none, as in Bash. -/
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
      else if flowStatus flow == 0 then evalList fuel state' prev branches.first.body
      else
        match branches.rest with
        | [] =>
          match otherwise with
          | none => some (.normal 0, state')
          | some body => evalList fuel state' prev body
        | b :: rest =>
          evalIf fuel state' prev ⟨b, rest⟩ otherwise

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
          match evalList fuel state' prev body with
          | none => none
          | some (bodyFlow, bodyState) =>
            if flowIsExit bodyFlow then some (bodyFlow, bodyState)
            else
              match evalLoopLast fuel bodyState (flowStatus bodyFlow) kind condition body (flowStatus bodyFlow) with
              | none => none
              | some (loopFlow, finalState) => some (loopFlow, finalState)
        else some (.normal last, state')

/-- Run a `for` / `select` loop. The loop variable is set before
each body run; the status is the body's last status, or `0` when
there is no iteration. `select` prompts on the terminal, which this
layer does not model, so it rejects. -/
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
        | .positional => some (.normal 0, state)
        | .explicitWords words =>
          match expandArgs state.2 words with
          | none => none
          | some values => evalIterateValues fuel state prev varName values body

/-- Iterate over already-expanded values, one body run per unit of
fuel, threading the environment so assignments inside the body see
the current loop variable. -/
def evalIterateValues (fuel : Nat) (state : ShellState) (prev : UInt8)
    (varName : String) (values : List String) (body : CommandList) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match values with
    | [] => some (.normal prev, state)
    | v :: rest =>
      let nextState := (state.1, Env.set state.2 varName v)
      match evalList fuel nextState prev body with
      | none => none
      | some (bodyFlow, state') =>
        if flowIsExit bodyFlow then some (bodyFlow, state')
        else
          match evalIterateValues fuel state' (flowStatus bodyFlow) varName rest body with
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
      | none => none
      | some (_, env') => some env'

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
      | none => none
      | some (v, env') => some (v != 0, env')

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
        | some (bodyFlow, bodyState) =>
          if flowIsExit bodyFlow then some (bodyFlow, bodyState)
          else
            match evalArithField bodyState.2 step with
            | none => none
            | some envStep =>
              match evalArithForRoundLast fuel (bodyState.1, envStep) (flowStatus bodyFlow) test step body (flowStatus bodyFlow) with
              | none => none
              | some (restFlow, finalState) => some (restFlow, finalState)

/-- Expand a `case` pattern word into a glob token list. Only literal
parts, escapes, continuations and `*` / `?` / bracket classes
compile; quoted, parameter, arithmetic, command, process, tilde,
brace, extglob and unclosed-extglob parts reject the pattern. -/
def compileCasePattern : List WordPart → Option (List GlobTok)
  | [] => some []
  | .literal b :: ps =>
    match compileCasePattern ps with
    | none => none
    | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .escaped b :: ps =>
    match compileCasePattern ps with
    | none => none
    | some rest => some (.lit b :: rest)
  | .continuation :: ps => compileCasePattern ps
  | .star :: ps =>
    match compileCasePattern ps with
    | none => none
    | some rest => some (.all :: rest)
  | .question :: ps =>
    match compileCasePattern ps with
    | none => none
    | some rest => some (.any :: rest)
  | .bracket parts :: ps =>
    match bracketTok parts with
    | none => none
    | some tok =>
      match compileCasePattern ps with
      | none => none
      | some rest => some (tok :: rest)
  | _ :: _ => none
termination_by ps => sizeOf ps

/-- Fuel-bounded backtracking glob match of a compiled pattern
against the whole subject, anchored at both ends. `.all` tries
every split of the subject, shortest first: first the rest of
the pattern on the whole subject, then `.all` again on the
subject with one byte consumed. Every other token consumes
exactly one byte via `tokMatches`. Every recursive call uses
one less fuel, so the definition is structural on `fuel`; fuel
above `toks.length + subject.length` is enough (the theorems
in `ControlFlowProofs` use `subject.length + toks.length + 1`). -/
def globMatchFuel : Nat → List GlobTok → List UInt8 → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | 0, _, _ => false
  | fuel + 1, .all :: ts, [] => globMatchFuel fuel ts []
  | fuel + 1, _ :: _, [] => false
  | fuel + 1, .all :: ts, b :: bs =>
      globMatchFuel fuel ts (b :: bs) || globMatchFuel fuel (.all :: ts) bs
  | fuel + 1, t :: ts, b :: bs =>
      tokMatches t b && globMatchFuel fuel ts bs

/-- Whether a compiled pattern matches the whole subject byte
string, anchored at both ends. -/
def casePatternMatches (toks : List GlobTok) (subject : List UInt8) : Bool :=
  globMatchFuel (toks.length + subject.length + 1) toks subject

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

/-- Test arms in order, one per unit of fuel. `test` is `false`
after a fall-through, so the next arm's body runs without a pattern
test. -/
def evalCaseArms (fuel : Nat) (state : ShellState) (prev : UInt8)
    (subject : List UInt8) (arms : CaseArmsF Command) (test : Bool) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match arms.terminated with
    | [] =>
      match arms.final with
      | none => some (.normal 0, state)
      | some arm =>
        if !test then evalList fuel state prev arm.body
        else
          match caseArmMatches state.2 subject arm.patterns with
          | none => none
          | some hit => if hit then evalList fuel state prev arm.body
                        else some (.normal 0, state)
    | (arm, ce) :: restArms =>
      if !test then
        match evalList fuel state prev arm.body with
        | none => none
        | some (bodyFlow, state') =>
          if flowIsExit bodyFlow then some (bodyFlow, state')
          else
            match ce with
            | .stop => some (bodyFlow, state')
            | .fallThrough => evalCaseArms fuel state' (flowStatus bodyFlow) subject ⟨restArms, arms.final⟩ false
            | .retest => evalCaseArms fuel state' (flowStatus bodyFlow) subject ⟨restArms, arms.final⟩ true
      else
        match caseArmMatches state.2 subject arm.patterns with
        | none => none
        | some hit =>
          if hit then
            match evalList fuel state prev arm.body with
            | none => none
            | some (bodyFlow, state') =>
              if flowIsExit bodyFlow then some (bodyFlow, state')
              else
                match ce with
                | .stop => some (bodyFlow, state')
                | .fallThrough => evalCaseArms fuel state' (flowStatus bodyFlow) subject ⟨restArms, arms.final⟩ false
                | .retest => evalCaseArms fuel state' (flowStatus bodyFlow) subject ⟨restArms, arms.final⟩ true
          else evalCaseArms fuel state prev subject ⟨restArms, arms.final⟩ true

/-- Whether any pattern of an arm matches the subject. -/
def caseArmMatches (env : Env) (subject : List UInt8)
    (patterns : OneOrMore Word) : Option Bool :=
  casePatternsMatches env subject patterns.toList

/-- Whether any pattern in a list matches, expanding each pattern
statically first. -/
def casePatternsMatches (env : Env) (subject : List UInt8) :
    List Word → Option Bool
  | [] => some false
  | w :: ws =>
      -- Patterns are glob words (`*`, `?`, bracket classes), not
      -- static strings: compile the parts directly, so a bare `*`
      -- matches. Non-glob parts (parameter, command, …) reject.
      match compileCasePattern w.parts with
      | none => none
      | some toks =>
        if casePatternMatches toks subject then some true
        else casePatternsMatches env subject ws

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
    | none => some (.normal 1, state)
    | some (v, env') => some (.normal (if v == 0 then 1 else 0), (w, env'))

/-- Evaluate a `[[ … ]]` conditional. Only the static word fragment
is expanded; file tests, pattern matches and regexes reject. -/
def evalConditional (fuel : Nat) (state : ShellState) (prev : UInt8)
    (expr : Conditional Word) : Option FlowResult :=
  match evalConditionalBool fuel state.2 expr with
  | none => none
  | some b => some (.normal (if b then 0 else 1), state)

/-- The boolean value of a conditional expression, or `none` when a
sub-form is outside the static fragment. -/
def evalConditionalBool (fuel : Nat) (env : Env) (expr : Conditional Word) :
    Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match expr with
    | .word w =>
      match staticString? env w with
      | none => none
      | some s => some (s != "")
    | .negate arg =>
      match evalConditionalBool fuel env arg with
      | none => none
      | some b => some (!b)
    | .group arg => evalConditionalBool fuel env arg
    | .connect .andThen lhs rhs =>
      match evalConditionalBool fuel env lhs with
      | none => none
      | some false => some false
      | some true => evalConditionalBool fuel env rhs
    | .connect .orElse lhs rhs =>
      match evalConditionalBool fuel env lhs with
      | none => none
      | some true => some true
      | some false => evalConditionalBool fuel env rhs
    | .unary op w =>
      match op, staticString? env w with
      | .emptyString, some s => some (s == "")
      | .nonemptyString, some s => some (s != "")
      | .variableSet, some n => some ((Env.lookup env n).isSome)
      | _, _ => none
    | .binary op lhs rhs =>
      match op, staticString? env lhs, staticString? env rhs with
      | .eq, some a, some b => some (a == b)
      | .matchSingle, some a, some b => some (a == b)
      | .matchDouble, some a, some b => some (a == b)
      | .ne, some a, some b => some (a != b)
      | .noMatch, some a, some b => some (a != b)
      | .lt, some a, some b => some (a < b)
      | .gt, some a, some b => some (a > b)
      | .le, some a, some b => some (a ≤ b)
      | .ge, some a, some b => some (a ≥ b)
      | _, _, _ => none

/-- Run one pipeline. Only a single stage is modelled: a multi-stage
pipeline needs the fork/pipe wiring that `planStageWire` plans but
no layer yet executes, so it rejects. `!` negates the stage's
status; `time` prefixes are transparent. -/
def evalPipeline (fuel : Nat) (state : ShellState) (prev : UInt8)
    (pipe : Pipeline) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match pipe with
    | .prefixOnly _ => some (.normal prev, state)
    | .commands prefixes first rest =>
      if !rest.isEmpty then none
      else
        match evalCommand fuel state prev first.value with
        | none => none
        | some (flow, state') =>
          -- `!` negates an ordinary status; an `exit` ending the
          -- shell is passed through unnegated, as in Bash.
          if flowIsExit flow then some (flow, state')
          else some (.normal (if prefixes.any (fun p => p == .negate) then
                              (if flowStatus flow == 0 then 1 else 0) else flowStatus flow),
            state')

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
final chain if present. A separator (`;`, newline or `&`) does not
change the sequencing in this layer; the status is the last chain's.
The empty list returns `0` and leaves the state unchanged. -/
def evalList (fuel : Nat) (state : ShellState) (prev : UInt8)
    (body : CommandList) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    evalListChains fuel state prev body.terminated body.final

/-- Run the terminated chains, then the final chain. -/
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
    | (chain, _) :: rest =>
      match evalAndOr fuel state prev chain with
      | none => none
      | some (flow, state') =>
        -- An `exit` ends the list: the remaining chains do not run.
        if flowIsExit flow then some (flow, state')
        else evalListChains fuel state' (flowStatus flow) rest final

end

/-- Run a parsed script from a fresh shell state. The initial status
is `0`. -/
def evalScript (fuel : Nat) (state : ShellState) (script : Script) :
    Option FlowResult :=
  evalList fuel state 0 script.body

end BashLean.Semantics
