import BashLean.OS.Env
import BashLean.Semantics.ArithReplay

/-! # The `let` builtin

`let` evaluates each argument as an arithmetic expression in
order, stopping at the first error. The status is the last
argument's when all succeed, `1` on an error or when there are no
arguments, and the environment reached at the error (including
mutations completed before it) is kept. -/

namespace BashLean.Semantics

open BashLean.OS

/-- Is this `let` argument an error before evaluating? Only the
empty string is: a bare decimal number is a valid arithmetic
expression (`let "1"` succeeds, `let "0"` reports `1`), so it is
evaluated like any other argument. -/
def letArgIsError (s : String) : Bool :=
  s.isEmpty

/-- Run `let`'s arguments, stopping at the first error. The status
is the last argument's when all succeed, `1` on an error or when
there are no arguments, and the environment reached at the error
(including mutations completed before it) is kept. -/
def evalLetArgs (env : Env) (args : List String) : UInt8 × Env :=
  match args with
  | [] => (1, env)
  | a :: rest =>
    if letArgIsError a then (1, env)
    else
      match evalArithText env a with
      | .err env' => (1, env')
      | .ok v env' =>
        match rest with
        | [] => ((if v == 0 then 1 else 0), env')
        | _ =>
          match evalLetArgs env' rest with
          | (st, env'') => (st, env'')

end BashLean.Semantics
