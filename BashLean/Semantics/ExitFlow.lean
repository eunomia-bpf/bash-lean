import BashLean.OS.Refinement

namespace BashLean.Semantics

open BashLean.OS

/-- The shell state an evaluator step threads: the OS world and the
environment. Kept as a pair so a subshell can snapshot and restore
both at once. -/
abbrev ShellState := World × Env

/-- Whether an evaluation ended normally, by `exit`, or by a fatal
error. `exit` and `abort` both end the enclosing shell: sequencing
forms propagate them without running further commands, and only a
subshell boundary converts them back to an ordinary status. `abort`
is a fatal error (a reached subscript-index error in `(( … ))` or
`for (( … ))`), which Bash reports with status 1 and terminates the
shell, unlike an ordinary arithmetic error, which only reports
status 1. -/
inductive ExitFlow where
  | normal : UInt8 → ExitFlow
  | exit : UInt8 → ExitFlow
  | abort : UInt8 → ExitFlow
  deriving DecidableEq, Repr

/-- The status an evaluation reports, whether it ended normally, by
`exit`, or by a fatal error. -/
def flowStatus : ExitFlow → UInt8
  | .normal st => st
  | .exit st => st
  | .abort st => st

/-- Whether the evaluation ended by `exit` or a fatal error. -/
def flowIsExit : ExitFlow → Bool
  | .normal _ => false
  | .exit _ => true
  | .abort _ => true

/-- A successful evaluation result: its flow and the state it
leaves behind. -/
abbrev FlowResult := ExitFlow × ShellState

end BashLean.Semantics
