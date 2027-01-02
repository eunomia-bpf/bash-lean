import BashLean.Semantics.Arithmetic

namespace BashLean.Semantics

open BashLean.OS

/-- Parse and evaluate an arithmetic expansion body in one step. After a
failure, the environment has the effects before the error, also if the error
is in the syntax (`stopAt`). -/
def evalArithText (env : Env) (src : String) : ArithResult :=
  match parseArith src with
  | some e => evalArithDefault env e
  | none =>
    match repairedArith src with
    | some e => evalArithDefault env e
    | none =>
      match (stoppedArith src).map (evalArithDefault env) with
      | some (.ok _ env2) | some (.err env2) => .err env2
      | none => .err env

/-- The success case of `evalArithText` as a pair, or `none` on
any failure. The stateful entry points use `evalArithText` itself
when the reached environment matters after an error. -/
def evalArithTextOk (env : Env) (src : String) : Option (Int × Env) :=
  match evalArithText env src with
  | .ok v env2 => some (v, env2)
  | .err _ => none

/-- The result of an expansion as decimal text, with the updated
environment. This is what `$(( ... ))` splices into the word. -/
def evalArithTextString (env : Env) (src : String) : Option (String × Env) :=
  (evalArithTextOk env src).map fun (v, env2) => (toString v, env2)


end BashLean.Semantics
