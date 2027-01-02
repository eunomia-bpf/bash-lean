import BashLean.Semantics.ArithParse
import BashLean.OS.Env

namespace BashLean.Semantics

open BashLean.OS

/-- The outcome of evaluating an arithmetic expression. `ok` carries
the value and the environment reached. `err` carries the
environment reached at the failure: assignments and increments
completed before a division by zero, a negative exponent or a
recursive variable failure stay in effect, as in Bash, while the
failing write itself never commits. Fuel exhaustion and a
variable whose text does not parse are also `err`, with the
environment reached so far. `unsupported` carries the
environment reached at a subscript whose evaluated index is
nonzero: such a subscript names a distinct array element that
the scalar `Env` cannot hold, so evaluation rejects it instead
of inventing a value or dropping a write. It is a modelling
limit, not a Bash error: callers that can answer a Bash error
with a status must reject the whole form instead. -/
inductive ArithResult where
  | ok : Int → Env → ArithResult
  | err : Env → ArithResult
  | unsupported : Env → ArithResult
  deriving Repr, DecidableEq

mutual
/-- Gate a branch that evaluation would skip: a statically negative
`2 ** <constant>` exponent inside it still errors, with the
environment as it stands, but the branch's other effects never
run. The gate only descends through the skipped branch's own
operators and assignment right-hand sides; a subscript index is
opaque, since the index is checked only when it is evaluated. -/
def gateNegExp (env : Env) (e : Arith) : ArithResult :=
  if staticallyNegExp e then .err env else .ok 0 env

/-- The scalar element of `name` at an already-evaluated index, in
the environment produced by evaluating the index. Index `0` reads
the scalar variable; every other index names a distinct array
element that the scalar `Env` cannot hold, so the read is
`unsupported` rather than a fabricated `0`. -/
def scalarRead (fuel : Nat) (env : Env) (name : String) (idx : Int) :
    ArithResult :=
  if idx = 0 then lookupArith fuel env name else .unsupported env

/-- Write `v` into the scalar element of `name` at an
already-evaluated index, in the environment produced by evaluating
the index and the value. Index `0` updates the scalar variable
and returns the written value with the updated environment.
Every other index names a distinct array element that the scalar
`Env` cannot hold, so the write is `unsupported` with the
environment as it stands, rather than claiming success while
dropping the element. -/
def scalarWrite (env : Env) (name : String) (idx v : Int) : ArithResult :=
  if idx = 0 then .ok v (Env.set env name (toString v)) else .unsupported env
/-- Evaluate an arithmetic expression, threading the `Env` so
assignments persist. A division by zero, a negative exponent, a
recursive variable failure or fuel exhaustion yields `err` with
the environment reached at the failure. Fuel bounds both
expression depth and the recursion through variable values. -/
def evalArith : Nat → Env → Arith → ArithResult
  | _, env, .lit n => .ok (wrap64 n) env
  | 0, env, _ => .err env
  | fuel + 1, env, .var name => lookupArith fuel env name
  | fuel + 1, env, .neg e =>
    match evalArith fuel env e with
    | .ok v env2 => .ok (wrap64 (-v)) env2
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .pos e => evalArith fuel env e
  | fuel + 1, env, .not e =>
    match evalArith fuel env e with
    | .ok v env2 => .ok (if v = 0 then 1 else 0) env2
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitNot e =>
    match evalArith fuel env e with
    | .ok v env2 => .ok (bitNot v) env2
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .add l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (wrap64 (a + b)) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .sub l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (wrap64 (a - b)) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .mul l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (wrap64 (a * b)) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .div l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => if b = 0 then .err env3 else .ok (wrap64 (tdiv a b)) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .mod l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => if b = 0 then .err env3 else .ok (wrap64 (tmod a b)) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .pow l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 =>
        match powOpt a b with
        | some v => .ok v env3
        | none => .err env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .shl l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (shl a b) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .shr l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (shr a b) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .lt l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a < b then 1 else 0) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .le l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a ≤ b then 1 else 0) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .gt l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a > b then 1 else 0) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .ge l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a ≥ b then 1 else 0) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .eq l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a = b then 1 else 0) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .ne l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a ≠ b then 1 else 0) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitAnd l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (bitAnd a b) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitXor l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (bitXor a b) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitOr l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (bitOr a b) env3
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .land l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      if a = 0 then
        match gateNegExp env2 r with
        | .err e => .err e
        | .unsupported e => .unsupported e
        | .ok _ _ => .ok 0 env2
      else
        match evalArith fuel env2 r with
        | .ok b env3 => .ok (if b ≠ 0 then 1 else 0) env3
        | .err e3 => .err e3
        | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .lor l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      if a ≠ 0 then
        match gateNegExp env2 r with
        | .err e => .err e
        | .unsupported e => .unsupported e
        | .ok _ _ => .ok 1 env2
      else
        match evalArith fuel env2 r with
        | .ok b env3 => .ok (if b ≠ 0 then 1 else 0) env3
        | .err e3 => .err e3
        | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .preInc name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v + 1)
      .ok v2 (Env.set env2 name (toString v2))
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .preDec name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v - 1)
      .ok v2 (Env.set env2 name (toString v2))
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .postInc name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v + 1)
      .ok v (Env.set env2 name (toString v2))
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .postDec name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v - 1)
      .ok v (Env.set env2 name (toString v2))
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .subscript name idx =>
    match evalArith fuel env idx with
    | .ok i env2 => scalarRead fuel env2 name i
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .preIncSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 =>
        match scalarWrite env3 name i (wrap64 (v + 1)) with
        | .ok _ env4 => .ok (wrap64 (v + 1)) env4
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .preDecSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 =>
        match scalarWrite env3 name i (wrap64 (v - 1)) with
        | .ok _ env4 => .ok (wrap64 (v - 1)) env4
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .postIncSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 =>
        match scalarWrite env3 name i (wrap64 (v + 1)) with
        | .ok _ env4 => .ok v env4
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .postDecSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 =>
        match scalarWrite env3 name i (wrap64 (v - 1)) with
        | .ok _ env4 => .ok v env4
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .assign name e =>
    match evalArith fuel env e with
    | .ok v env2 =>
      let v2 := wrap64 v
      .ok v2 (Env.set env2 name (toString v2))
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .addAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := wrap64 (a + b)
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .subAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := wrap64 (a - b)
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .mulAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := wrap64 (a * b)
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .divAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        if b = 0 then .err env3
        else
          let v := wrap64 (tdiv a b)
          .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .modAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        if b = 0 then .err env3
        else
          let v := wrap64 (tmod a b)
          .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .shlAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := shl a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .shrAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := shr a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitAndAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := bitAnd a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitXorAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := bitXor a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitOrAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := bitOr a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .assignSub name idx e =>
    -- The right-hand side is evaluated before the index.
    match evalArith fuel env e with
    | .ok v env2 =>
      match evalArith fuel env2 idx with
      | .ok i env3 => scalarWrite env3 name i (wrap64 v)
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .addAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => scalarWrite env4 name i (wrap64 (a + b))
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .subAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => scalarWrite env4 name i (wrap64 (a - b))
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .mulAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => scalarWrite env4 name i (wrap64 (a * b))
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .divAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 =>
          if b = 0 then .err env4
          else scalarWrite env4 name i (wrap64 (tdiv a b))
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .modAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 =>
          if b = 0 then .err env4
          else scalarWrite env4 name i (wrap64 (tmod a b))
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .shlAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => scalarWrite env4 name i (shl a b)
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .shrAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => scalarWrite env4 name i (shr a b)
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitAndAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => scalarWrite env4 name i (bitAnd a b)
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitXorAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => scalarWrite env4 name i (bitXor a b)
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .bitOrAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => scalarWrite env4 name i (bitOr a b)
        | .err e4 => .err e4
        | .unsupported e4 => .unsupported e4
      | .err e3 => .err e3
      | .unsupported e3 => .unsupported e3
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .ternary cond thenE elseE =>
    match evalArith fuel env cond with
    | .ok c env2 =>
      if c ≠ 0 then
        match gateNegExp env2 elseE with
        | .err e => .err e
        | .unsupported e => .unsupported e
        | .ok _ _ => evalArith fuel env2 thenE
      else
        match gateNegExp env2 thenE with
        | .err e => .err e
        | .unsupported e => .unsupported e
        | .ok _ _ => evalArith fuel env2 elseE
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
  | fuel + 1, env, .comma l r =>
    match evalArith fuel env l with
    | .ok _ env2 => evalArith fuel env2 r
    | .err e2 => .err e2
    | .unsupported e2 => .unsupported e2
/-- Evaluate a variable's text recursively, bounded by fuel. Unset,
empty and unparseable values evaluate to `0`, as in Bash. Running out
of fuel rejects with `none`, so a self-referential variable errors
instead of reading as `0`. -/
def evalVarText : Nat → Env → String → ArithResult
  | 0, env, _ => .err env
  | fuel + 1, env, text =>
    match parseArith text with
    | none => .err env
    | some e => evalArith fuel env e

/-- The current value of a variable, as an integer, by recursive
evaluation of its text. -/
def lookupArith : Nat → Env → String → ArithResult
  | fuel, env, name =>
    match Env.lookup env name with
    | none => .ok 0 env
    | some text => evalVarText fuel env text

end

/-- Default expansion fuel: deep enough for the variable chains in
the H2-2026 traces, shallow enough to reject self-referential
variables instead of looping. -/
def defaultFuel : Nat := 1000

/-- Evaluate a parsed arithmetic expression with `defaultFuel`. -/
def evalArithDefault (env : Env) (e : Arith) : ArithResult :=
  evalArith defaultFuel env e

/-- Parse and evaluate an arithmetic expansion body in one step.
Unparseable source is `err` with the input environment; other
failures carry the environment reached at the failure. A
subscript at a nonzero index reaches `unsupported` instead, and
callers must not answer it as a Bash error. -/
def evalArithText (env : Env) (src : String) : ArithResult :=
  match parseArith src with
  | some e => evalArithDefault env e
  | none => .err env

/-- The success case of `evalArithText` as a pair, or `none` on
any failure. The stateful entry points use `evalArithText` itself
when the reached environment matters after an error. -/
def evalArithTextOk (env : Env) (src : String) : Option (Int × Env) :=
  match evalArithText env src with
  | .ok v env2 => some (v, env2)
  | .err _ => none
  | .unsupported _ => none

/-- The result of an expansion as decimal text, with the updated
environment. This is what `$(( ... ))` splices into the word. -/
def evalArithTextString (env : Env) (src : String) : Option (String × Env) :=
  (evalArithTextOk env src).map fun (v, env2) => (toString v, env2)
