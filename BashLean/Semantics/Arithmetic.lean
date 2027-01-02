import BashLean.Semantics.ArithStop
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
environment reached so far. -/
inductive ArithResult where
  | ok : Int → Env → ArithResult
  | err : Env → ArithResult
  deriving Repr, DecidableEq

mutual
/-- Gate a branch that evaluation would skip: a `**` exponent
inside it that folds, under the skipped-branch rule, to a
negative value still errors, with the environment as it stands,
but the branch's other effects never run. The gate only descends
through the skipped branch's own operators and assignment
right-hand sides; a subscript index is opaque, since the index
is checked only when it is evaluated. -/
def gateNegExp (env : Env) (e : Arith) : ArithResult :=
  if staticallyNegExp e then .err env else .ok 0 env

/-- The scalar element of `name` at an already-evaluated index, in
the environment produced by evaluating the index: index `0` reads
the scalar variable, every other index reads as `0`. A negative
index on a scalar is a bad subscript in Bash, which prints a
diagnostic and reads as `0`; the diagnostic is not carried here,
since `ArithResult` has no stderr channel. The `Env` cannot tell a
scalar from the array a negative write converts it into, so a
negative read after such a write also reads as `0` here. -/
def scalarRead (fuel : Nat) (env : Env) (name : String) (idx : Int) :
    ArithResult :=
  if idx = 0 then lookupArith fuel env name else .ok 0 env

/-- Whether a write at an already-evaluated index updates the
scalar variable: index `0` always does, and index `-1` on a set
scalar does, since Bash converts the scalar to an array whose
only element is index `0`, which `-1` names. A negative index on
an unset variable, any index below `-1`, and every positive index
name a distinct array element that the scalar `Env` cannot hold,
so the environment is left unchanged. -/
def scalarWrite? (env : Env) (name : String) (idx : Int) : Bool :=
  idx = 0 || (idx = -1 && (Env.lookup env name).isSome)

/-- Write `v` into the scalar element of `name` at an
already-evaluated index, in the environment produced by evaluating
the index and the value. A write accepted by `scalarWrite?`
updates the scalar variable; any other index yields the value but
leaves the environment unchanged. -/
def scalarWrite (env : Env) (name : String) (idx v : Int) : Int × Env :=
  if scalarWrite? env name idx then (v, Env.set env name (toString v))
  else (v, env)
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
  | fuel + 1, env, .pos e => evalArith fuel env e
  | fuel + 1, env, .not e =>
    match evalArith fuel env e with
    | .ok v env2 => .ok (if v = 0 then 1 else 0) env2
    | .err e2 => .err e2
  | fuel + 1, env, .bitNot e =>
    match evalArith fuel env e with
    | .ok v env2 => .ok (bitNot v) env2
    | .err e2 => .err e2
  | fuel + 1, env, .add l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (wrap64 (a + b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .sub l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (wrap64 (a - b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .mul l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (wrap64 (a * b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .div l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => if b = 0 then .err env3 else .ok (wrap64 (tdiv a b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .mod l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => if b = 0 then .err env3 else .ok (wrap64 (tmod a b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .pow l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 =>
        match powOpt a b with
        | some v => .ok v env3
        | none => .err env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shl l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (shl a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shr l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (shr a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .lt l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a < b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .le l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a ≤ b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .gt l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a > b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .ge l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a ≥ b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .eq l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a = b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .ne l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a ≠ b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitAnd l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (bitAnd a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitXor l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (bitXor a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitOr l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (bitOr a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .land l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      if a = 0 then
        match gateNegExp env2 r with
        | .err e => .err e
        | .ok _ _ => .ok 0 env2
      else
        match evalArith fuel env2 r with
        | .ok b env3 => .ok (if b ≠ 0 then 1 else 0) env3
        | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .lor l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      if a ≠ 0 then
        match gateNegExp env2 r with
        | .err e => .err e
        | .ok _ _ => .ok 1 env2
      else
        match evalArith fuel env2 r with
        | .ok b env3 => .ok (if b ≠ 0 then 1 else 0) env3
        | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .preInc name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v + 1)
      .ok v2 (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .preDec name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v - 1)
      .ok v2 (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .postInc name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v + 1)
      .ok v (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .postDec name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v - 1)
      .ok v (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .subscript name idx =>
    match evalArith fuel env idx with
    | .ok i env2 => scalarRead fuel env2 name i
    | .err e2 => .err e2
  | fuel + 1, env, .preIncSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 => .ok (wrap64 (v + 1)) (scalarWrite env3 name i (wrap64 (v + 1))).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .preDecSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 => .ok (wrap64 (v - 1)) (scalarWrite env3 name i (wrap64 (v - 1))).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .postIncSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 => .ok v (scalarWrite env3 name i (wrap64 (v + 1))).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .postDecSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 => .ok v (scalarWrite env3 name i (wrap64 (v - 1))).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .assign name e =>
    match evalArith fuel env e with
    | .ok v env2 =>
      let v2 := wrap64 v
      .ok v2 (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .addAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := wrap64 (a + b)
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .subAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := wrap64 (a - b)
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .mulAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := wrap64 (a * b)
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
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
    | .err e2 => .err e2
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
    | .err e2 => .err e2
  | fuel + 1, env, .shlAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := shl a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shrAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := shr a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitAndAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := bitAnd a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitXorAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := bitXor a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitOrAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := bitOr a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .assignSub name idx e =>
    -- The right-hand side is evaluated before the index.
    match evalArith fuel env e with
    | .ok v env2 =>
      match evalArith fuel env2 idx with
      | .ok i env3 => .ok (scalarWrite env3 name i (wrap64 v)).1 (scalarWrite env3 name i (wrap64 v)).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .addAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (wrap64 (a + b))).1 (scalarWrite env4 name i (wrap64 (a + b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .subAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (wrap64 (a - b))).1 (scalarWrite env4 name i (wrap64 (a - b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .mulAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (wrap64 (a * b))).1 (scalarWrite env4 name i (wrap64 (a * b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .divAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 =>
          if b = 0 then .err env4
          else .ok (scalarWrite env4 name i (wrap64 (tdiv a b))).1 (scalarWrite env4 name i (wrap64 (tdiv a b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .modAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 =>
          if b = 0 then .err env4
          else .ok (scalarWrite env4 name i (wrap64 (tmod a b))).1 (scalarWrite env4 name i (wrap64 (tmod a b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shlAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (shl a b)).1 (scalarWrite env4 name i (shl a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shrAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (shr a b)).1 (scalarWrite env4 name i (shr a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitAndAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (bitAnd a b)).1 (scalarWrite env4 name i (bitAnd a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitXorAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (bitXor a b)).1 (scalarWrite env4 name i (bitXor a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitOrAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (bitOr a b)).1 (scalarWrite env4 name i (bitOr a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .ternary cond thenE elseE =>
    match evalArith fuel env cond with
    | .ok c env2 =>
      if c ≠ 0 then
        -- Bash reads the second branch after it runs the first.
        match evalArith fuel env2 thenE with
        | .err e => .err e
        | .ok v env3 =>
          match gateNegExp env3 elseE with
          | .err e => .err e
          | .ok _ _ => .ok v env3
      else
        match gateNegExp env2 thenE with
        | .err e => .err e
        | .ok _ _ => evalArith fuel env2 elseE
    | .err e2 => .err e2
  | fuel + 1, env, .comma l r =>
    match evalArith fuel env l with
    | .ok _ env2 => evalArith fuel env2 r
    | .err e2 => .err e2
/-- Evaluate a variable's text recursively, bounded by fuel. Unset and
empty values evaluate to `0`, as in Bash. A value with a syntax error
fails after the effects before the error (`stoppedArith`). Running out
of fuel rejects with `none`, so a self-referential variable errors
instead of reading as `0`. -/
def evalVarText : Nat → Env → String → ArithResult
  | 0, env, _ => .err env
  | fuel + 1, env, text =>
    match parseArith text with
    | some e => evalArith fuel env e
    | none =>
      match repairedArith text with
      | some e => evalArith fuel env e
      | none =>
        match stoppedArith text with
        | none => .err env
        | some e =>
          match evalArith fuel env e with
          | .ok _ env2 | .err env2 => .err env2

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

theorem evalArith_lit (fuel : Nat) (env : Env) (n : Int) :
    evalArith fuel env (.lit n) = .ok (wrap64 n) env := by simp [evalArith]

theorem evalArith_var_unset (fuel : Nat) (env : Env) (name : String)
    (h : Env.lookup env name = none) :
    evalArith (fuel + 1) env (.var name) = .ok 0 env := by
  simp [evalArith, lookupArith, h]

theorem evalArith_add {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.add l r) = .ok (wrap64 (a + b)) env3 := by
  simp [evalArith, hl, hr]

theorem evalArith_mul {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.mul l r) = .ok (wrap64 (a * b)) env3 := by
  simp [evalArith, hl, hr]

theorem evalArith_div_zero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok 0 env3) :
    evalArith (fuel + 1) env (.div l r) = .err env3 := by
  simp [evalArith, hl, hr]

theorem evalArith_mod_zero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok 0 env3) :
    evalArith (fuel + 1) env (.mod l r) = .err env3 := by
  simp [evalArith, hl, hr]

theorem evalArith_div {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hb : b ≠ 0)
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.div l r) = .ok (wrap64 (tdiv a b)) env3 := by
  simp [evalArith, hl, hr]
  simp [hb]

theorem evalArith_neg {fuel : Nat} {env env2 : Env} {e : Arith} {v : Int}
    (h : evalArith fuel env e = .ok v env2) :
    evalArith (fuel + 1) env (.neg e) = .ok (wrap64 (-v)) env2 := by
  simp [evalArith, h]

theorem evalArith_land_nonzero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = .ok a env2) (h0 : a ≠ 0)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.land l r) = .ok (if b ≠ 0 then 1 else 0) env3 := by
  simp [evalArith, hl, hr]
  simp [h0]

theorem evalArith_land_zero {fuel : Nat} {env env2 : Env} {l r : Arith}
    (hl : evalArith fuel env l = .ok 0 env2) (hr : staticallyNegExp r = false) :
    evalArith (fuel + 1) env (.land l r) = .ok 0 env2 := by
  simp [evalArith, hl, gateNegExp, hr]

/-- A skipped `&&` right operand is never evaluated, so a failing
index or exponent inside it cannot error. -/
theorem evalArith_land_zero_err {fuel : Nat} {env env2 : Env} {l r : Arith}
    (hl : evalArith fuel env l = .ok 0 env2) (hr : staticallyNegExp r = false) :
    evalArith (fuel + 1) env (.land l r) = .ok 0 env2 := by
  simp [evalArith, hl, gateNegExp, hr]

theorem evalArith_lor_nonzero {fuel : Nat} {env env2 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = .ok a env2) (h0 : a ≠ 0) (hr : staticallyNegExp r = false) :
    evalArith (fuel + 1) env (.lor l r) = .ok 1 env2 := by
  simp [evalArith, hl, h0, gateNegExp, hr]

theorem evalArith_assign {fuel : Nat} {env env2 : Env} {name : String} {e : Arith} {v : Int}
    (h : evalArith fuel env e = .ok v env2) :
    evalArith (fuel + 1) env (.assign name e) =
      .ok (wrap64 v) (Env.set env2 name (toString (wrap64 v))) := by
  simp [evalArith, h]

/-- A failed right-hand side leaves the target unwritten and
forwards the environment reached by the right-hand side. -/
theorem evalArith_assign_err {fuel : Nat} {env env2 : Env} {name : String} {e : Arith}
    (h : evalArith fuel env e = .err env2) :
    evalArith (fuel + 1) env (.assign name e) = .err env2 := by
  simp [evalArith, h]

theorem evalArith_pow_neg_exp {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hb : b < 0)
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.pow l r) = .err env3 := by
  simp [evalArith, hl, hr]
  simp [powOpt, hb]

/-- An error in the left operand of a comma stops the right
operand and forwards the environment reached by the left. -/
theorem evalArith_comma_err {fuel : Nat} {env env2 : Env} {l r : Arith}
    (hl : evalArith fuel env l = .err env2) :
    evalArith (fuel + 1) env (.comma l r) = .err env2 := by
  simp [evalArith, hl]

/-- An error in a compound assignment's right-hand side leaves
the target unwritten and forwards the reached environment. -/
theorem evalArith_divAssign_err {fuel : Nat} {env env2 env3 : Env} {name : String}
    {e : Arith} {a : Int}
    (hl : lookupArith fuel env name = .ok a env2)
    (hr : evalArith fuel env2 e = .err env3) :
    evalArith (fuel + 1) env (.divAssign name e) = .err env3 := by
  simp [evalArith, hl, hr]

/-- A division by zero in a compound assignment leaves the
target unwritten and forwards the environment reached by the
right-hand side. -/
theorem evalArith_divAssign_zero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {e : Arith} {a : Int}
    (hl : lookupArith fuel env name = .ok a env2)
    (hr : evalArith fuel env2 e = .ok 0 env3) :
    evalArith (fuel + 1) env (.divAssign name e) = .err env3 := by
  simp [evalArith, hl, hr]

/-- A subscript at index `0` reads the scalar variable. -/
theorem evalArith_subscript_zero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {a : Int}
    (hi : evalArith fuel env idx = .ok 0 env2)
    (hv : lookupArith fuel env2 name = .ok a env2) :
    evalArith (fuel + 1) env (.subscript name idx) = .ok a env2 := by
  simp [evalArith, hi, scalarRead, hv]

/-- A subscript at any other index reads as `0`, leaving the
environment produced by the index untouched. -/
theorem evalArith_subscript_nonzero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {i : Int} (hi : i ≠ 0)
    (hidx : evalArith fuel env idx = .ok i env2) :
    evalArith (fuel + 1) env (.subscript name idx) = .ok 0 env2 := by
  simp [evalArith, hidx, scalarRead, hi]

/-- A failing index errors before the scalar is read. -/
theorem evalArith_subscript_err {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith}
    (hi : evalArith fuel env idx = .err env2) :
    evalArith (fuel + 1) env (.subscript name idx) = .err env2 := by
  simp [evalArith, hi]

/-- A subscripted assignment at index `0` writes the scalar
variable, evaluating the right-hand side before the index. -/
theorem evalArith_assignSub_zero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int}
    (he : evalArith fuel env e = .ok v env2)
    (hi : evalArith fuel env2 idx = .ok 0 env3) :
    evalArith (fuel + 1) env (.assignSub name idx e) =
      .ok (wrap64 v) (Env.set env3 name (toString (wrap64 v))) := by
  simp [evalArith, he, hi, scalarWrite, scalarWrite?]

/-- The skipped-branch fold reads every variable as `0`,
whatever the environment holds. -/
theorem foldZero?_var (name : String) : foldZero? (.var name) = some 0 := rfl

/-- The skipped-branch fold negates the folded value of `~`,
so `~B` folds to `-1` and flags a negative exponent. -/
theorem foldZero?_bitNot_var (name : String) :
    foldZero? (.bitNot (.var name)) = some (bitNot 0) := rfl

/-- A compound assignment in a skipped branch folds with the
left-hand side read as `0`, so `X -= 1` folds to `-1` and
flags a negative exponent while `X += 1` folds to `1`. -/
theorem foldZero?_subAssign_lit (name : String) (n : Int) :
    foldZero? (.subAssign name (.lit n)) =
      some (wrap64 (0 - wrap64 n)) := rfl

theorem foldZero?_addAssign_lit (name : String) (n : Int) :
    foldZero? (.addAssign name (.lit n)) =
      some (wrap64 (0 + wrap64 n)) := rfl

/-- A division by zero in the skipped-branch fold yields the
dividend, so `X / 0` folds to `0` but `X / 0 - 1` folds to
`-1` and flags a negative exponent. -/
theorem foldZero?_div_zero (l : Arith) (a : Int) (hl : foldZero? l = some a) :
    foldZero? (.div l (.lit 0)) = some (wrap64 a) := by
  simp [foldZero?, hl, wrap64]

theorem foldZero?_sub_div_zero (l r : Arith) (a b : Int)
    (hl : foldZero? l = some a) (hr : foldZero? r = some b) :
    foldZero? (.sub (.div l (.lit 0)) r) = some (wrap64 (wrap64 a - b)) := by
  simp [foldZero?, hl, hr, wrap64]

/-- A `**` in a skipped branch errors when its exponent folds
to a negative value, even when the exponent reads a variable:
the gate does not evaluate the branch. -/
theorem gateNegExp_neg_var (env : Env) (name : String) :
    gateNegExp env (.pow (.lit 2) (.bitNot (.var name))) = .err env := by
  simp [gateNegExp, staticallyNegExp, foldZeroNeg?, foldZero?, bitNot, wrap64]
  decide

/-- A `**` in a skipped branch succeeds when its exponent folds
to a non-negative value, even when the exponent reads a
variable whose real value would make it negative. -/
theorem gateNegExp_nonneg_var (env : Env) (name : String) :
    gateNegExp env (.pow (.lit 2) (.neg (.var name))) = .ok 0 env := by
  simp [gateNegExp, staticallyNegExp, foldZeroNeg?, foldZero?, wrap64]

/-- A skipped `||` right operand errors when it contains a
`**` whose exponent folds to a negative value, forwarding the
environment reached by the left operand unchanged. -/
theorem evalArith_lor_nonzero_negExp {fuel : Nat} {env env2 : Env} {l r : Arith}
    {a : Int} (hl : evalArith fuel env l = .ok a env2) (h0 : a ≠ 0)
    (hr : staticallyNegExp r = true) :
    evalArith (fuel + 1) env (.lor l r) = .err env2 := by
  simp [evalArith, hl, h0, gateNegExp, hr]

/-- A skipped `||` right operand succeeds when it contains no
flagged `**`, even when it reads variables whose real values
would make an exponent negative; the environment reached by
the left operand is returned unchanged. -/
theorem evalArith_lor_nonzero_ok {fuel : Nat} {env env2 : Env} {l r : Arith}
    {a : Int} (hl : evalArith fuel env l = .ok a env2) (h0 : a ≠ 0)
    (hr : staticallyNegExp r = false) :
    evalArith (fuel + 1) env (.lor l r) = .ok 1 env2 := by
  simp [evalArith, hl, h0, gateNegExp, hr]

/-- In `c ? t : e` with a condition that is not zero, a negative exponent in
`e` fails after `t` has run, so the effects of `t` stay. -/
theorem evalArith_ternary_skipped_negExp {fuel : Nat} {env env2 env3 : Env} {c t e : Arith}
    {a v : Int} (hc : evalArith fuel env c = .ok a env2) (ha : a ≠ 0)
    (ht : evalArith fuel env2 t = .ok v env3) (he : staticallyNegExp e = true) :
    evalArith (fuel + 1) env (.ternary c t e) = .err env3 := by
  simp [evalArith, hc, ha, ht, gateNegExp, he]

end BashLean.Semantics
