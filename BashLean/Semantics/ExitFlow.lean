import BashLean.OS.Refinement

namespace BashLean.Semantics

open BashLean.OS

/-- The shell state an evaluator step threads: the OS world and the
environment. Kept as a pair so a subshell can snapshot and restore
both at once. -/
abbrev ShellState := World × Env

/-- Whether an evaluation ended normally, by `exit`, or by a loop
jump. `exit` ends the enclosing shell: sequencing forms propagate
it without running further commands, and only a subshell boundary
converts it back to an ordinary status. `breakJump` and
`continueJump` carry the number of enclosing loops still to skip
(`1` targets the innermost loop) and the status the target loop
reports once it catches the jump (`0` for an ordinary jump, `1`
for an out-of-range count); sequencing forms propagate them like
`exit`, and a loop consumes one level when it catches them: level
`1` ends (for `break`) or advances (for `continue`) that loop, and
a higher level is re-raised with one level fewer. -/
inductive ExitFlow where
  | normal : UInt8 → ExitFlow
  | exit : UInt8 → ExitFlow
  | breakJump : Nat → UInt8 → ExitFlow
  | continueJump : Nat → UInt8 → ExitFlow
  deriving DecidableEq, Repr

/-- The status an evaluation reports: for a loop jump, the status
the target loop will report once it catches it. -/
def flowStatus : ExitFlow → UInt8
  | .normal st => st
  | .exit st => st
  | .breakJump _ st => st
  | .continueJump _ st => st

/-- Whether the evaluation ended by `exit`. -/
def flowIsExit : ExitFlow → Bool
  | .normal _ => false
  | .exit _ => true
  | .breakJump _ _ => false
  | .continueJump _ _ => false

/-- Whether the evaluation ended by a `break` or `continue` jump
that has not yet been caught by a loop. -/
def flowIsJump : ExitFlow → Bool
  | .normal _ => false
  | .exit _ => false
  | .breakJump _ _ => true
  | .continueJump _ _ => true

/-- Whether a flow escapes the current construct without running
further commands: an `exit`, or an uncaught loop jump. -/
def flowEscapes : ExitFlow → Bool
  | .normal _ => false
  | _ => true

/-- A successful evaluation result: its flow and the state it
leaves behind. -/
abbrev FlowResult := ExitFlow × ShellState

end BashLean.Semantics
