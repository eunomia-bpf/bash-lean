import BashLean.OS.Refinement

namespace BashLean.Semantics

open BashLean.OS

/-- The shell state an evaluator step threads: the OS world, the
environment and the shell's positional parameters. Kept as nested
pairs so a subshell can snapshot and restore all three at once.
Positional parameters are shell state, not `environ`: they never
reach `execve`. -/
abbrev ShellState := World × Env × List String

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
