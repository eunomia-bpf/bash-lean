import BashLean.Semantics.ExitFlow
import BashLean.Semantics.ControlFlowJump
import BashLean.Semantics.Redirection
import BashLean.Semantics.Conditional
import BashLean.Semantics.Arithmetic
import BashLean.Semantics.StaticWordProofs
import BashLean.Parser.Parser

/-! # Generic shell control-flow evaluator

A fuel-bounded evaluator over `BashLean/OS` that runs a parsed
`CommandList` the way Bash 5.2 does for the fragment it models, and
fails closed with `none` for everything outside that fragment.
Nothing here is specific to a command name or a trace.

State is a `World` plus the shell's `Env`. A result is the exit
status Bash would report, or `none` when the construct needs a
feature this layer does not model — command substitution, globs,
tilde or brace expansion, word splitting, arrays, subscripts,
function calls and definitions, coproc, multi-stage pipelines,
`select`, `(( … ))` conditions outside arithmetic evaluation,
non-static `case` patterns, and every other dynamic form. An
unmodelled construct is rejected, never approximated.

* A `CommandList` runs its chains in order, threading world and
  environment; a chain's status is its last executed pipeline's.
  A background separator (`&`) rejects: the chain would run in a
  concurrent subshell, so its status and effects cannot be modelled
  synchronously.
* `&&` / `||` are left-associative and short-circuit on the current
  status. Each `!` negates a normal status, so an odd number of `!`
  prefixes inverts it and an even number leaves it unchanged;
  `exit` and loop jumps pass through unnegated. `time` is
  transparent.
* A simple command expands its leading assignments and words with
  the statically determined fragment (`staticString?`). An
  assignment-only command updates the environment and returns `0`;
  prefix assignments are visible while the command runs and are
  restored afterwards. The builtins `true`, `false`, `:` and `exit`
  are modelled directly; `break` and `continue` raise a loop jump
  (`jumpParse` in `ControlFlowJump`); `return` is rejected (it
  needs a calling frame). Every other command name goes through
  `World.pathLookup` and `World.execve`, so PATH search and
  permissions are the OS model's, and a failed lookup reports `127`
  with the world unchanged. Immediate redirections run first, and
  their descriptor changes are restored afterwards, keeping the
  filesystem effects of the opens.
* `{ …; }` groups run in the current environment and world; `( … )`
  subshells run in a forked child whose environment and descriptor
  changes do not leak back, while filesystem effects stay shared.
  `if` / `elif` / `else`, `while` / `until` and `for` iterate over
  their bodies with fuel; `for` iterates over its statically
  expanded words. A `for` with `in` omitted iterates over the
  positional parameters, which `Env` does not model, so it rejects
  instead of claiming success with the body skipped; an explicit
  empty `in` still runs zero iterations.
* `case` matches its statically expanded subject against patterns
  compiled by `compilePatParts` with a fuel-bounded backtracking
  matcher anchored at both ends (`*` consumes any byte run, `?` and
  bracket classes consume one byte, and extended patterns
  `?(…)`, `*(…)`, `+(…)`, `@(…)` and `!(…)` consume the repetitions
  of their alternatives), honouring `;;`, `;&` and `;;&`. `[[ … ]]`
  pattern comparisons (`=`, `==`, `!=`) match the expanded left
  operand against the right operand compiled by the same
  `compilePatParts` (quoted parts stay literal, unquoted expansions
  are re-read as glob syntax), and the numeric comparisons
  (`-eq`, `-ne`, `-lt`, `-le`, `-gt`, `-ge`) evaluate both operands
  as arithmetic with `evalArithText` (unset and non-numeric values
  read as `0`; an arithmetic error in an operand makes the
  comparison false, and increments and assignments inside a
  comparison persist for later conditions). `[[ … ]]` still rejects
  file tests, regexes and `-R` / `-o` options. `(( … ))` evaluates
  the arithmetic fragment and reports `0` when nonzero, `1` when
  zero. `[[ … ]]` evaluates the conditional fragment against the
  static word expansion.
* `(( expr ))` as a command and `for (( … ))` use the same verified
  arithmetic evaluator (`evalArithText`) as `$(( … ))`.

Fuel bounds every recursion that can loop: one unit per list chain,
one per pipeline stage, one per loop iteration, one per `case` arm.
Running out of fuel returns `none`, as does any unmodelled form.

The evaluator returns `Option (ExitFlow × ShellState)`. `ExitFlow`
is `normal` for an ordinary completion, `exit` when `exit` ended the
enclosing shell, and `jump` for a `break` / `continue` ascending to
an enclosing loop. Sequencing forms propagate `exit` and `jump`
without running further commands; only a subshell converts them
back to `normal`, and only a loop converts a jump it targets.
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

/-- A selected empty case arm succeeds without executing a command.
Its result can therefore differ from the status visible to the next
command after fall-through or retesting. -/
def caseArmStatus (body : CommandList) (st : UInt8) : UInt8 :=
  if body.terminated.isEmpty && body.final.isNone then 0 else st

mutual

/-- Expand a simple command's leading assignments and words, then run
it. Redirections run first; their descriptor changes belong to the
command alone, so the process-local view is restored afterwards,
keeping the filesystem effects of the opens. -/
def evalSimple (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (parts : OneOrMore (SimplePart)) : Option FlowResult :=
  let ⟨w, env⟩ := state
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let redirs := redirections parts.toList
    match runRedirs w env redirs with
    | (.error _, wSetup) => some (.normal 1, (restoreShellWorld w wSetup, env))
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
          -- Assignment-only command: the new environment persists,
          -- and the opens keep their filesystem effects.
          some (.normal 0, (restoreShellWorld w wSetup, envRun))
        | firstWord :: argWords =>
          match staticString? envRun firstWord with
          | none => none
          | some name =>
            match expandArgs envRun argWords with
            | none => none
            | some argStrings =>
              match name with
              | "true" | ":" => some (.normal 0, (restoreShellWorld w wSetup, env))
              | "false" => some (.normal 1, (restoreShellWorld w wSetup, env))
              | "exit" =>
                match exitStatus prev argStrings with
                | some st => some (.exit st, (restoreShellWorld w wSetup, env))
                | none => none
              | "return" => none
              | "break" | "continue" =>
                match jumpParse argStrings with
                | some (.count n) => if depth == 0 then
                    some (.normal 0, (restoreShellWorld w wSetup, env))
                  else some (.jump (if name == "break" then .break n else
                    .continue n) 0, (restoreShellWorld w wSetup, env))
                | some .tooMany => if depth == 0 then
                    some (.normal 0, (restoreShellWorld w wSetup, env))
                  else some (.exit 1, (restoreShellWorld w wSetup, env))
                | none => if depth == 0 then
                    some (.normal 0, (restoreShellWorld w wSetup, env))
                  else some (.exit 128, (restoreShellWorld w wSetup, env))
              | _ =>
                match runExternal wSetup envRun name argStrings with
                | some (st, wAfter) => some (.normal st, (restoreShellWorld w wAfter, env))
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

/-- Expand argument words, in order. An unquoted empty expansion yields no field; a quoted word always yields one field, possibly empty. -/
def expandArgs (env : Env) : List Word → Option (List String)
  | [] => some []
  | w :: ws =>
    match staticString? env w with
    | none => none
    | some s =>
      match expandArgs env ws with
      | none => none
      | some rest =>
          if s.isEmpty && !wordHasQuotedPart w then some rest
          else some (s :: rest)

/-- Run one command. `fuel` bounds compound recursion; simple commands
delegate to `evalSimple`. -/
def evalCommand (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (cmd : Command) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match cmd with
    | .simple parts => evalSimple fuel state prev depth parts
    | .compound form redirs => evalCompound fuel state prev depth form redirs
    | .function _ _ _ _ => none
    | .coproc _ _ => none

/-- Run a compound command form. Its redirections apply around the
form as for a simple command. A subshell's environment changes are
discarded and its `exit` becomes an ordinary status; its child
process is dropped with the restored process table, while its
filesystem writes survive. -/
def evalCompound (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (form : Compound) (redirs : List Redirection) : Option FlowResult :=
  let ⟨w, env⟩ := state
  match runRedirs w env redirs with
    | (.error _, wSetup) => some (.normal 1, (restoreShellWorld w wSetup, env))
    | (.blocked, _) => none
    | (.unsupported _, _) => none
    | (.ok (), wSetup) =>
    match evalCompoundBody fuel (wSetup, env) prev depth form with
    | none => none
    | some (flow, (wAfter, envAfter)) =>
      match form with
      | .subshell _ => some (.normal (flowStatus flow), (restoreShellWorld w wAfter, env))
      | _ => some (flow, (restoreShellWorld w wAfter, envAfter))

/-- Run a compound form in the state its redirections produced. -/
def evalCompoundBody (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (form : Compound) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match form with
    | .braceGroup body => evalList fuel state prev depth body
    | .subshell body =>
      -- Fork the child. The child's environment changes and its
      -- process-local view are discarded by the caller, but the
      -- filesystem writes it makes stay in the shared inode table,
      -- and the status is the child's last status.
      match state.1.fork with
      | (.ok _, wChild) =>
        match evalList fuel (wChild, state.2) prev 0 body with
        | none => none
        | some (flow, childState) => some (.normal (flowStatus flow), childState)
      | (.error _, _) => some (.normal 1, state)
      | (.blocked, _) => none
      | (.unsupported _, _) => none
    | .ifThen branches otherwise => evalIf fuel state prev depth branches otherwise
    | .loop kind condition body => evalLoop fuel state prev (depth + 1) kind condition body
    | .iterate kind name source body => evalIterate fuel state prev (depth + 1) kind name source body
    | .arithmeticFor init test step body => evalArithFor fuel state prev (depth + 1) init test step body
    | .caseOf subject arms => evalCase fuel state prev depth subject arms
    | .arithmetic expr => evalArithCommand state prev expr
    | .conditional expr => evalConditional fuel state prev depth expr

/-- Evaluate an `if` / `elif` / `else` chain. A branch runs only
when its condition's status is `0`; a condition that never succeeds
runs `otherwise`, or returns `0` when there is none, as in Bash.
The selected body and the next `elif` condition see the status of
the condition that selected them, as in Bash. -/
def evalIf (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (branches : OneOrMore (BranchF Command))
    (otherwise : Option CommandList) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match evalList fuel state prev depth branches.first.condition with
    | none => none
    | some (flow, state') =>
      if flowIsExit flow || flowIsJump flow then some (flow, state')
      else if flowStatus flow == 0 then evalList fuel state' (flowStatus flow) depth branches.first.body
      else
        match branches.rest with
        | [] =>
          match otherwise with
          | none => some (.normal 0, state')
          | some body => evalList fuel state' (flowStatus flow) depth body
        | b :: rest =>
          evalIf fuel state' (flowStatus flow) depth ⟨b, rest⟩ otherwise

/-- Run a `while` / `until` loop, one round per unit of fuel. -/
def evalLoop (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (kind : LoopKind) (condition body : CommandList) :
    Option FlowResult :=
  evalLoopLast fuel state prev depth kind condition body 0

/-- One round of a `while` / `until` loop, threading the last body
status. -/
def evalLoopLast (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (kind : LoopKind) (condition body : CommandList) (last : UInt8) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match evalList fuel state prev depth condition with
    | none => none
    | some (flow, state') =>
      if flowIsExit flow then some (flow, state')
      else
        match flow with
        | .jump (.break n) _ => some (.normal (if n == 0 then
              (match kind with | .whileTrue => 0 | .untilTrue => 1) else 0), state')
        | .jump (.continue n) _ => if n == 0 then some (.normal (match kind with
              | .whileTrue => 0 | .untilTrue => 1), state')
            else evalLoopLast fuel state' (flowStatus flow) depth kind condition body
                (flowStatus flow)
        | _ =>
          let shouldRun := match kind with
            | .whileTrue => flowStatus flow == 0
            | .untilTrue => flowStatus flow != 0
          if shouldRun then
            match evalList fuel state' (flowStatus flow) depth body with
            | none => none
            | some (bodyFlow, bodyState) =>
              if flowIsExit bodyFlow then some (bodyFlow, bodyState)
              else
                match bodyFlow with
                | .jump (.break n) _ => if n == 0 then if depth == 1 then some (.normal 1, bodyState)
                      else some (.jump (.break 0) 1, bodyState)
                    else if n == 1 || depth == 1 then some (.normal 0, bodyState)
                    else some (.jump (.break (n - 1)) 0, bodyState)
                | .jump (.continue n) _ => if n == 0 then if depth == 1 then some (.normal 1, bodyState)
                      else some (.jump (.continue 0) 1, bodyState)
                    else if n == 1 || depth == 1 then evalLoopLast fuel bodyState (flowStatus bodyFlow) depth kind condition body
                        (flowStatus bodyFlow)
                    else some (.jump (.continue (n - 1)) 0, bodyState)
                | _ =>
                  match evalLoopLast fuel bodyState (flowStatus bodyFlow) depth kind condition body
                      (flowStatus bodyFlow) with
                  | none => none
                  | some (loopFlow, finalState) => some (loopFlow, finalState)
          else some (.normal last, state')

/- Run a `for` / `select` loop. `select` prompts on the terminal,
so it rejects. An omitted `in` iterates over the positional
parameters, which the environment model does not carry, so that
source rejects too; an explicit empty `in` runs zero iterations. -/
def evalIterate (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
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
          | some values => evalIterateValues fuel state prev depth varName values body 0

/-- Iterate over already-expanded values, threading the environment
so assignments inside the body see the current loop variable. -/
def evalIterateValues (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (varName : String) (values : List String) (body : CommandList) (last : UInt8) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match values with
    | [] => some (.normal last, state)
    | v :: rest =>
      let nextState := (state.1, Env.set state.2 varName v)
      match evalList fuel nextState prev depth body with
      | none => none
      | some (flow, state') =>
        if flowIsExit flow then some (flow, state')
        else
          match flow with
          | .jump (.break n) _ => if n == 0 then if depth == 1 then some (.normal 1, state')
                else some (.jump (.break 0) 1, state')
              else if n == 1 || depth == 1 then some (.normal 0, state')
              else some (.jump (.break (n - 1)) 0, state')
          | .jump (.continue n) _ => if n == 0 then if depth == 1 then some (.normal 1, state')
                else some (.jump (.continue 0) 1, state')
              else if n == 1 || depth == 1 then evalIterateValues fuel state' (flowStatus flow) depth varName rest body
                  (flowStatus flow)
              else some (.jump (.continue (n - 1)) 0, state')
          | _ =>
            match evalIterateValues fuel state' (flowStatus flow) depth varName rest body
                (flowStatus flow) with
            | none => none
            | some (restFlow, finalState) => some (restFlow, finalState)

/-- Evaluate one arithmetic field of a `for (( … ))` header; an
absent field is a no-op. -/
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

/-- Whether an arithmetic field evaluates nonzero. -/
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

/-- Run a `for (( init; test; step ))` loop. -/
def evalArithFor (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (init test step : Option Word) (body : CommandList) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match evalArithField state.2 init with
    | none => none
    | some envInit =>
      evalArithForRound fuel (state.1, envInit) prev depth test step body

/-- One round of a `for (( … ))` loop after the init. -/
def evalArithForRound (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (test step : Option Word) (body : CommandList) :
    Option FlowResult :=
  evalArithForRoundLast fuel state prev depth test step body 0

/-- One round of a `for (( … ))` loop. -/
def evalArithForRoundLast (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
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
        match evalList fuel (state.1, envTest) prev depth body with
        | none => none
        | some (flow, bodyState) =>
          if flowIsExit flow then some (flow, bodyState)
          else
            match flow with
            | .jump (.break n) _ => if n == 0 then if depth == 1 then some (.normal 1, bodyState)
                  else some (.jump (.break 0) 1, bodyState)
                else if n == 1 || depth == 1 then some (.normal 0, bodyState)
                else some (.jump (.break (n - 1)) 0, bodyState)
            | .jump (.continue n) _ => if n == 0 then if depth == 1 then some (.normal 1, bodyState)
                  else some (.jump (.continue 0) 1, bodyState)
                else if n == 1 || depth == 1 then
                  match evalArithField bodyState.2 step with
                  | none => none
                  | some envStep =>
                    match evalArithForRoundLast fuel (bodyState.1, envStep) (flowStatus flow) depth test
                        step body (flowStatus flow) with
                    | none => none
                    | some (restFlow, finalState) => some (restFlow, finalState)
                else some (.jump (.continue (n - 1)) 0, bodyState)
            | _ =>
              match evalArithField bodyState.2 step with
              | none => none
              | some envStep =>
                match evalArithForRoundLast fuel (bodyState.1, envStep) (flowStatus flow) depth test
                    step body (flowStatus flow) with
                | none => none
                | some (restFlow, finalState) => some (restFlow, finalState)

/-- Whether any pattern of an arm matches the subject. -/
def caseArmMatches (env : Env) (subject : List UInt8)
    (patterns : OneOrMore Word) : Option Bool :=
  casePatternsMatches env subject patterns.toList

/-- Whether any pattern in a list matches. -/
def casePatternsMatches (env : Env) (subject : List UInt8) :
    List Word → Option Bool
  | [] => some false
  | w :: ws =>
      match casePatMatches env subject w with
      | none => none
      | some true => some true
      | some false => casePatternsMatches env subject ws

/-- Run a `case` statement. -/
def evalCase (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (subject : Word) (arms : CaseArmsF Command) : Option FlowResult :=
  match staticString? state.2 subject with
  | none => none
  | some subjectStr =>
    evalCaseArms fuel state prev depth subjectStr.toUTF8.toList arms true

/-- Before any arm has run, a case with no matches succeeds. -/
def evalCaseArms (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (subject : List UInt8) (arms : CaseArmsF Command) (test : Bool) :
    Option FlowResult :=
  evalCaseArmsLast fuel state prev depth subject arms test 0

/-- Scan the remaining arms. -/
def evalCaseArmsLast (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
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
          match evalList fuel state prev depth arm.body with
          | none => none
          | some (flow, next) =>
            if flowIsExit flow || flowIsJump flow then some (flow, next)
            else some (.normal (caseArmStatus arm.body (flowStatus flow)), next)
    | (arm, ce) :: rest =>
      let tail : CaseArmsF Command := ⟨rest, arms.final⟩
      match (if test then caseArmMatches state.2 subject arm.patterns else some true) with
      | none => none
      | some false => evalCaseArmsLast fuel state prev depth subject tail true last
      | some true =>
        match evalList fuel state prev depth arm.body with
        | none => none
        | some (flow, next) =>
          if flowIsExit flow || flowIsJump flow then some (flow, next)
          else
            let result := caseArmStatus arm.body (flowStatus flow)
            match ce with
            | .stop => some (.normal result, next)
            | .fallThrough =>
              evalCaseArmsLast fuel next (flowStatus flow) depth subject tail false result
            | .retest =>
              evalCaseArmsLast fuel next (flowStatus flow) depth subject tail true result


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

/-- Evaluate a `[[ … ]]` conditional. -/
def evalConditional (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (expr : Conditional Word) : Option FlowResult :=
  match evalConditionalBool fuel state.2 expr with
  | none => none
  | some (b, env') => some (.normal (if b then 0 else 1), (state.1, env'))

/-- The boolean value of a conditional expression with the
environment after evaluating it. -/
def evalConditionalBool (fuel : Nat) (env : Env) (expr : Conditional Word) :
    Option (Bool × Env) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match expr with
    | .word w =>
      match staticString? env w with
      | none => none
      | some s => some (s != "", env)
    | .negate arg =>
      match evalConditionalBool fuel env arg with
      | none => none
      | some (b, env') => some (!b, env')
    | .group arg => evalConditionalBool fuel env arg
    | .connect .andThen lhs rhs =>
      match evalConditionalBool fuel env lhs with
      | none => none
      | some (false, env') => some (false, env')
      | some (true, env') => evalConditionalBool fuel env' rhs
    | .connect .orElse lhs rhs =>
      match evalConditionalBool fuel env lhs with
      | none => none
      | some (true, env') => some (true, env')
      | some (false, env') => evalConditionalBool fuel env' rhs
    | .unary op w =>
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

/-- Run one pipeline. Only a single stage is modelled. -/
def evalPipeline (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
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
        match evalCommand fuel state prev depth first.value with
        | none => none
        | some (flow, state') =>
          -- `!` negates a normal status and turns a loop jump into
          -- the negated status (the jump is consumed, as in Bash);
          -- `exit` passes through unnegated.
          if flowIsExit flow then some (flow, state')
          else if flowIsJump flow && prefixes.countP (· == .negate) % 2 == 0 then
            some (flow, state')
          else some (.normal (if prefixes.countP (· == .negate) % 2 == 1 then
              (if flowStatus flow == 0 then 1 else 0) else flowStatus flow), state')

/-- Run one `&&` / `||` chain. -/
def evalAndOr (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (chain : AndOr) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match evalPipeline fuel state prev depth chain.first with
    | none => none
    | some (flow, state') =>
      if flowIsExit flow || flowIsJump flow then some (flow, state')
      else evalAndOrRest fuel state' (flowStatus flow) depth chain.rest

/-- Run the remaining connectors of a chain. -/
def evalAndOrRest (fuel : Nat) (state : ShellState) (cur : UInt8) (depth : Nat)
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
      if !run then evalAndOrRest fuel state cur depth more
      else
        match evalPipeline fuel state cur depth pipe with
        | none => none
        | some (flow, state') =>
          if flowIsExit flow || flowIsJump flow then some (flow, state')
          else evalAndOrRest fuel state' (flowStatus flow) depth more

/-- Run a command list. -/
def evalList (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (body : CommandList) : Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    evalListChains fuel state prev depth body.terminated body.final

/-- Run the terminated chains, then the final chain. -/
def evalListChains (fuel : Nat) (state : ShellState) (prev : UInt8) (depth : Nat)
    (terminated : List (AndOr × Separator)) (final : Option AndOr) :
    Option FlowResult :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match terminated with
    | [] =>
      match final with
      | none => some (.normal prev, state)
      | some chain => evalAndOr fuel state prev depth chain
    | (chain, .background) :: _ => none
    | (chain, _) :: rest =>
      match evalAndOr fuel state prev depth chain with
      | none => none
      | some (flow, state') =>
        if flowIsExit flow || flowIsJump flow then some (flow, state')
        else evalListChains fuel state' (flowStatus flow) depth rest final

end

/-- Run a parsed script from a fresh shell state. The initial status
is `0`. -/
def evalScript (fuel : Nat) (state : ShellState) (script : Script) :
    Option FlowResult :=
  evalList fuel state 0 0 script.body

end BashLean.Semantics
