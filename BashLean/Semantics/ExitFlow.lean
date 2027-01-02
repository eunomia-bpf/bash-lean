import BashLean.OS.Refinement

namespace BashLean.Semantics

open BashLean.OS

/-- The shell state an evaluator step threads: the OS world and the
environment. Kept as a pair so a subshell can snapshot and restore
both at once. -/
abbrev ShellState := World × Env

/-- Whether an evaluation ended normally or by `exit`. `exit` ends
the enclosing shell: sequencing forms propagate it without running
further commands, and only a subshell boundary converts it back to
an ordinary status. -/
inductive JumpKind where
  | break : Nat → JumpKind
  | continue : Nat → JumpKind
  deriving DecidableEq, Repr

inductive ExitFlow where
  | normal : UInt8 → ExitFlow
  | exit : UInt8 → ExitFlow
  | jump : JumpKind → UInt8 → ExitFlow
  deriving DecidableEq, Repr

/-- The status an evaluation reports, whether it ended normally or
by `exit`. A jump reports its payload status (`0` for a valid
jump, `1` for an out-of-range count). -/
def flowStatus : ExitFlow → UInt8
  | .normal st => st
  | .exit st => st
  | .jump _ st => st

/-- Whether the evaluation ended by `exit`. -/
def flowIsExit : ExitFlow → Bool
  | .normal _ => false
  | .exit _ => true
  | .jump _ _ => false

/-- Whether an evaluation ended by `break` or `continue`. -/
def flowIsJump : ExitFlow → Bool
  | .jump _ _ => true
  | _ => false

/-- A successful evaluation result: its flow and the state it
leaves behind. -/
abbrev FlowResult := ExitFlow × ShellState

end BashLean.Semantics
