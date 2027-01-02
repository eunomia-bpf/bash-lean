import BashLean.Semantics.Arithmetic
import BashLean.Semantics.ArithReplay
import BashLean.Parser.Parser

/-! # The `let` and `return` builtins

`let` evaluates each argument as an arithmetic expression, in order,
threading the environment. The status is the last argument's: `0`
when it is nonzero, `1` when it is zero. An error stops the
remaining arguments with status `1`. An argument that fails to parse
reports the environment reached while reading it, as `evalArithText`
does. With no arguments, `let` reports `1` without changing the
environment.

`return` always reports `2`: a function call that could receive a
`return` is outside this layer (function definitions reject), and
too many arguments, a non-integer argument, and no enclosing
function each report `2` in Bash 5.2.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Evaluate `let` arguments in order, threading the environment and
whether the latest argument was nonzero. An error stops the rest
with status `1`, keeping the environment the arithmetic reached. -/
def evalLetAux (env : Env) (ok : Bool) : List String → Option (UInt8 × Env)
  | [] => some (if ok then 0 else 1, env)
  | s :: rest =>
    match evalArithText env s with
    | .err env' => some (1, env')
    | .ok v env' => evalLetAux env' (v != 0) rest

/-- Run a `let` builtin. -/
def evalLet (env : Env) : List String → Option (UInt8 × Env)
  | [] => some (1, env)
  | s :: rest => evalLetAux env true (s :: rest)

/-- The names of an assignment prefix, in order, as strings. -/
def prefixNames (pre : List (Located (Assignment Word))) : List String :=
  pre.filterMap fun a => String.fromUTF8? a.value.name

/-- Restore each prefix-assigned name to its value before the
assignments, in order: a name the `let` arithmetic changed goes back
to its old value, and one that was unset before is removed. The
remaining names keep the values `let` gave them. -/
def restorePrefix (before after : Env) : List String → Env
  | [] => after
  | name :: rest =>
    match Env.lookup before name with
    | some v => restorePrefix before (Env.set after name v) rest
    | none => restorePrefix before (Env.remove after name) rest

/-- Run a `return` builtin. -/
def returnStatus (_args : List String) : Option UInt8 := some 2

end BashLean.Semantics
