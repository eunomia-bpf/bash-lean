import BashLean.Semantics.ExitFlow
import BashLean.Semantics.Redirection
import BashLean.Semantics.StaticWord
import BashLean.Syntax.Properties

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! # Simple-command helpers

The small, non-recursive pieces of the control-flow evaluator:
assignment application, the `exit` / `break` / `continue` status
rules, and the external-command call.
-/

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

/-- The number of enclosing loops a `break` / `continue` may skip.
`0` at the top level; each loop body runs at one more than the
depth outside it, and a subshell resets it to `0`. -/
abbrev loopDepth := Nat

/-- The loop level a `break` / `continue` argument selects, or `none`
when the argument is not a decimal count: a leading `+` and leading
zeros are accepted, an empty or non-numeric argument is not. A
leading `-` before a decimal count is also accepted, and reports
level `0`, the out-of-range case Bash reports with status `1`. -/
def loopCount? (s : String) : Option Nat :=
  match s.toList with
  | '+' :: rest =>
      match digitsValue? (String.ofList rest) with
      | some n => some n
      | none => none
  | '-' :: rest =>
      match digitsValue? (String.ofList rest) with
      | some _ => some 0
      | none => none
  | _ => digitsValue? s

/-- The flow a `break` / `continue` raises at loop depth `depth`,
for the given expanded arguments. With no argument the level is
`1`; one argument selects its count. At the top level, where no
loop can be ended, every form is a no-op reporting `0`. Inside a
loop, more than one argument, a count of `0`, or a count with a
leading `-` ends the script with status `1`, and a non-numeric or
empty argument ends it with status `128`. A count past the
enclosing loops is clamped to the outermost loop, as Bash does:
`break` ends it and `continue` advances it. A count within range
raises a jump. -/
def jumpStatus (depth : Nat) (isBreak : Bool) (args : List String) :
    Option ExitFlow :=
  if depth = 0 then some (.normal 0)
  else
    match args with
    | [] => some (if isBreak then .breakJump 1 0 else .continueJump 1 0)
    | [s] =>
        match loopCount? s with
        | none => some (.exit 128)
        | some 0 => some (.exit 1)
        | some n =>
            some (if isBreak then .breakJump (min n depth) 0
                  else .continueJump (min n depth) 0)
    | _ :: _ :: _ => some (.exit 1)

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


end BashLean.Semantics
