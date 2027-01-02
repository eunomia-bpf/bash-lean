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
inductive ExitFlow where
  | normal : UInt8 → ExitFlow
  | exit : UInt8 → ExitFlow
  deriving DecidableEq, Repr

/-- The status an evaluation reports, whether it ended normally or
by `exit`. -/
def flowStatus : ExitFlow → UInt8
  | .normal st => st
  | .exit st => st

/-- Whether the evaluation ended by `exit`. -/
def flowIsExit : ExitFlow → Bool
  | .normal _ => false
  | .exit _ => true

/-- A successful evaluation result: its flow and the state it
leaves behind. -/
abbrev FlowResult := ExitFlow × ShellState

end BashLean.Semantics
