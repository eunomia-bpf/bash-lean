import BashLean.OS.Vfs

/-!
# Exit flow

The result kind shared by every control-flow evaluator: whether a
command finished with an ordinary status or with an `exit` that ends
the enclosing shell. An `exit` is passed through lists, `&&`/`||`
chains, conditions and loops without running anything further, and
`!` does not negate it; only a subshell boundary turns it back into
an ordinary status, so the parent shell continues.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- How a command finished: `normal` with the status Bash would
report for it, or `exit` when an `exit` builtin ended the enclosing
shell. -/
inductive ExitFlow where
  | normal : UInt8 → ExitFlow
  | exit : UInt8 → ExitFlow
deriving DecidableEq, Repr

/-- The exit status an `ExitFlow` carries, whether ordinary or `exit`. -/
def flowStatus (f : ExitFlow) : UInt8 :=
  match f with
  | .normal st => st
  | .exit st => st

/-- Whether a finished command was an `exit` ending the shell. -/
def flowIsExit (f : ExitFlow) : Bool :=
  match f with
  | .exit _ => true
  | .normal _ => false

/-- The shell state an evaluator step threads: the OS world and the
environment. Kept as a pair so a subshell can snapshot and restore
both at once. -/
abbrev ShellState := World × Env

/-- A finished command with its new state. -/
abbrev FlowResult := ExitFlow × ShellState

end BashLean.Semantics
