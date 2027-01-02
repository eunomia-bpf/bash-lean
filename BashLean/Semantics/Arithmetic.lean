import BashLean.Semantics.ArithParse
import BashLean.OS.Env

namespace BashLean.Semantics

open BashLean.OS

/-- The outcome of evaluating an arithmetic expression. On success
the value and the environment reached. On failure only the
environment reached at the failure: assignments and increments
made before the failing sub-expression persist, as in Bash, where
`(( B=2, 1 / 0 ))` reports status `1` and leaves `B=2`. -/
inductive ArithResult where
  | ok (p : Int × Env)
  | err (env : Env)
deriving Repr, DecidableEq

mutual
/-- The scalar element of `name` at an already-evaluated index, in
the environment produced by evaluating the index: index `0` reads
the scalar variable, every other index reads as `0` (the `Env`
holds no distinct array elements). -/
def scalarRead (fuel : Nat) (env : Env) (name : String) (idx : Int) :
    ArithResult :=
  if idx = 0 then lookupArith fuel env name else .ok (0, env)

/-- Write `v` into the scalar element of `name` at an
already-evaluated index, in the environment produced by evaluating
the index and the value. Index `0` updates the scalar variable;
every other index names a distinct array element that the scalar
`Env` cannot hold, so the environment is left unchanged. -/
def scalarWrite (env : Env) (name : String) (idx v : Int) : Int × Env :=
  if idx = 0 then (v, Env.set env name (toString v)) else (v, env)
/-- Evaluate an arithmetic expression, threading the `Env` so
assignments persist. On division by zero or a negative
exponent it returns `err` with the environment reached at the
failure. Fuel bounds both expression depth and the
recursion through variable values. -/
def evalArith : Nat → Env → Arith → ArithResult
  | _, env, .lit n => .ok (wrap64 n, env)
  | 0, env, _ => .err env
  | fuel + 1, env, .var name => lookupArith fuel env name
  | fuel + 1, env, .neg e =>
    match evalArith fuel env e with
    | .ok (v, env2) => .ok (wrap64 (-v), env2)
    | .err env' => .err env'
  | fuel + 1, env, .pos e => evalArith fuel env e
  | fuel + 1, env, .not e =>
    match evalArith fuel env e with
    | .ok (v, env2) => .ok (if v = 0 then 1 else 0, env2)
    | .err env' => .err env'
  | fuel + 1, env, .bitNot e =>
    match evalArith fuel env e with
    | .ok (v, env2) => .ok (bitNot v, env2)
    | .err env' => .err env'
  | fuel + 1, env, .add l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (wrap64 (a + b), env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .sub l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (wrap64 (a - b), env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .mul l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (wrap64 (a * b), env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .div l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => if b = 0 then .err env3 else .ok (wrap64 (tdiv a b), env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .mod l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => if b = 0 then .err env3 else .ok (wrap64 (tmod a b), env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .pow l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) =>
        match powOpt a b with
        | some v => .ok (v, env3)
        | none => .err env3
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .shl l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (shl a b, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .shr l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (shr a b, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .lt l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (if a < b then 1 else 0, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .le l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (if a ≤ b then 1 else 0, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .gt l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (if a > b then 1 else 0, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .ge l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (if a ≥ b then 1 else 0, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .eq l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (if a = b then 1 else 0, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .ne l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (if a ≠ b then 1 else 0, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .bitAnd l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (bitAnd a b, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .bitXor l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (bitXor a b, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .bitOr l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      match evalArith fuel env2 r with
      | .ok (b, env3) => .ok (bitOr a b, env3)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .land l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      if a = 0 then .ok (0, env2)
      else
        match evalArith fuel env2 r with
        | .ok (b, env3) => .ok (if b ≠ 0 then 1 else 0, env3)
        | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .lor l r =>
    match evalArith fuel env l with
    | .ok (a, env2) =>
      if a ≠ 0 then .ok (1, env2)
      else
        match evalArith fuel env2 r with
        | .ok (b, env3) => .ok (if b ≠ 0 then 1 else 0, env3)
        | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .preInc name =>
    match lookupArith fuel env name with
    | .ok (v, env2) =>
      let v2 := wrap64 (v + 1)
      .ok (v2, Env.set env2 name (toString v2))
    | .err env' => .err env'
  | fuel + 1, env, .preDec name =>
    match lookupArith fuel env name with
    | .ok (v, env2) =>
      let v2 := wrap64 (v - 1)
      .ok (v2, Env.set env2 name (toString v2))
    | .err env' => .err env'
  | fuel + 1, env, .postInc name =>
    match lookupArith fuel env name with
    | .ok (v, env2) =>
      let v2 := wrap64 (v + 1)
      .ok (v, Env.set env2 name (toString v2))
    | .err env' => .err env'
  | fuel + 1, env, .postDec name =>
    match lookupArith fuel env name with
    | .ok (v, env2) =>
      let v2 := wrap64 (v - 1)
      .ok (v, Env.set env2 name (toString v2))
    | .err env' => .err env'
  | fuel + 1, env, .subscript name idx =>
    match evalArith fuel env idx with
    | .ok (i, env2) => scalarRead fuel env2 name i
    | .err env' => .err env'
  | fuel + 1, env, .preIncSub name idx =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (v, env3) => .ok (scalarWrite env3 name i (wrap64 (v + 1)))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .preDecSub name idx =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (v, env3) => .ok (scalarWrite env3 name i (wrap64 (v - 1)))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .postIncSub name idx =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (v, env3) => .ok (v, (scalarWrite env3 name i (wrap64 (v + 1))).2)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .postDecSub name idx =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (v, env3) => .ok (v, (scalarWrite env3 name i (wrap64 (v - 1))).2)
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .assign name e =>
    match evalArith fuel env e with
    | .ok (v, env2) =>
      let v2 := wrap64 v
      .ok (v2, Env.set env2 name (toString v2))
    | .err env' => .err env'
  | fuel + 1, env, .addAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        let v := wrap64 (a + b)
        .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .subAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        let v := wrap64 (a - b)
        .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .mulAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        let v := wrap64 (a * b)
        .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .divAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        if b = 0 then .err env3
        else
          let v := wrap64 (tdiv a b)
          .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .modAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        if b = 0 then .err env3
        else
          let v := wrap64 (tmod a b)
          .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .shlAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        let v := shl a b
        .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .shrAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        let v := shr a b
        .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .bitAndAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        let v := bitAnd a b
        .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .bitXorAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        let v := bitXor a b
        .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .bitOrAssign name e =>
    match lookupArith fuel env name with
    | .ok (a, env2) =>
      match evalArith fuel env2 e with
      | .ok (b, env3) =>
        let v := bitOr a b
        .ok (v, Env.set env3 name (toString v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .assignSub name idx e =>
    -- The right-hand side is evaluated before the index.
    match evalArith fuel env e with
    | .ok (v, env2) =>
      match evalArith fuel env2 idx with
      | .ok (i, env3) => .ok (scalarWrite env3 name i (wrap64 v))
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .addAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) => .ok (scalarWrite env4 name i (wrap64 (a + b)))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .subAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) => .ok (scalarWrite env4 name i (wrap64 (a - b)))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .mulAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) => .ok (scalarWrite env4 name i (wrap64 (a * b)))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .divAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) =>
          if b = 0 then .err env3
          else .ok (scalarWrite env4 name i (wrap64 (tdiv a b)))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .modAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) =>
          if b = 0 then .err env3
          else .ok (scalarWrite env4 name i (wrap64 (tmod a b)))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .shlAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) => .ok (scalarWrite env4 name i (shl a b))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .shrAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) => .ok (scalarWrite env4 name i (shr a b))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .bitAndAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) => .ok (scalarWrite env4 name i (bitAnd a b))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .bitXorAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) => .ok (scalarWrite env4 name i (bitXor a b))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .bitOrAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok (i, env2) =>
      match scalarRead fuel env2 name i with
      | .ok (a, env3) =>
        match evalArith fuel env3 e with
        | .ok (b, env4) => .ok (scalarWrite env4 name i (bitOr a b))
        | .err env' => .err env'
      | .err env' => .err env'
    | .err env' => .err env'
  | fuel + 1, env, .ternary cond thenE elseE =>
    match evalArith fuel env cond with
    | .ok (c, env2) =>
      if c ≠ 0 then evalArith fuel env2 thenE else evalArith fuel env2 elseE
    | .err env' => .err env'
  | fuel + 1, env, .comma l r =>
    match evalArith fuel env l with
    | .ok (_, env2) => evalArith fuel env2 r
    | .err env' => .err env'

/-- Evaluate a variable's text recursively, bounded by fuel. Unset,
empty and unparseable values evaluate to `0`, as in Bash. Running out
of fuel errors with the environment as it stands, so a
self-referential variable errors instead of reading as `0`. -/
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
    | none => .ok (0, env)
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
The failure branch keeps the environment reached at the failure
when the expression parsed, so callers can preserve side effects
made before the error; an unparseable body fails with the input
environment. -/
def evalArithText (env : Env) (src : String) : ArithResult :=
  match parseArith src with
  | some e => evalArithDefault env e
  | none => .err env

/-- The result of an expansion as decimal text, with the updated
environment. This is what `$(( ... ))` splices into the word. -/
def evalArithTextString (env : Env) (src : String) : Option (String × Env) :=
  match evalArithText env src with
  | .ok (v, env2) => some (toString v, env2)
  | .err _ => none

theorem evalArith_lit (fuel : Nat) (env : Env) (n : Int) :
    evalArith fuel env (.lit n) = .ok (wrap64 n, env) := by simp [evalArith]

theorem evalArith_var_unset (fuel : Nat) (env : Env) (name : String)
    (h : Env.lookup env name = none) :
    evalArith (fuel + 1) env (.var name) = .ok (0, env) := by
  simp [evalArith, lookupArith, h]

theorem evalArith_add {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = .ok (a, env2))
    (hr : evalArith fuel env2 r = .ok (b, env3)) :
    evalArith (fuel + 1) env (.add l r) = .ok (wrap64 (a + b), env3) := by
  simp only [evalArith, hl, hr]

theorem evalArith_mul {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = .ok (a, env2))
    (hr : evalArith fuel env2 r = .ok (b, env3)) :
    evalArith (fuel + 1) env (.mul l r) = .ok (wrap64 (a * b), env3) := by
  simp only [evalArith, hl, hr]

theorem evalArith_div_zero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = .ok (a, env2))
    (hr : evalArith fuel env2 r = .ok (0, env3)) :
    evalArith (fuel + 1) env (.div l r) = .err env3 := by
  simp only [evalArith, hl, hr]
  simp

theorem evalArith_mod_zero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = .ok (a, env2))
    (hr : evalArith fuel env2 r = .ok (0, env3)) :
    evalArith (fuel + 1) env (.mod l r) = .err env3 := by
  simp only [evalArith, hl, hr]
  simp

theorem evalArith_div {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hb : b ≠ 0)
    (hl : evalArith fuel env l = .ok (a, env2))
    (hr : evalArith fuel env2 r = .ok (b, env3)) :
    evalArith (fuel + 1) env (.div l r) = .ok (wrap64 (tdiv a b), env3) := by
  simp only [evalArith, hl, hr]
  simp [hb]

theorem evalArith_neg {fuel : Nat} {env env2 : Env} {e : Arith} {v : Int}
    (h : evalArith fuel env e = .ok (v, env2)) :
    evalArith (fuel + 1) env (.neg e) = .ok (wrap64 (-v), env2) := by
  simp only [evalArith, h]

theorem evalArith_land_nonzero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = .ok (a, env2)) (h0 : a ≠ 0)
    (hr : evalArith fuel env2 r = .ok (b, env3)) :
    evalArith (fuel + 1) env (.land l r) = .ok (if b ≠ 0 then 1 else 0, env3) := by
  simp only [evalArith, hl, hr]
  simp [h0]

theorem evalArith_land_zero {fuel : Nat} {env env2 : Env} {l r : Arith}
    (hl : evalArith fuel env l = .ok (0, env2)) :
    evalArith (fuel + 1) env (.land l r) = .ok (0, env2) := by
  simp only [evalArith, hl]
  simp

theorem evalArith_assign {fuel : Nat} {env env2 : Env} {name : String} {e : Arith} {v : Int}
    (h : evalArith fuel env e = .ok (v, env2)) :
    evalArith (fuel + 1) env (.assign name e) =
      .ok (wrap64 v, Env.set env2 name (toString (wrap64 v))) := by
  simp only [evalArith, h]

theorem evalArith_pow_neg_exp {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hb : b < 0)
    (hl : evalArith fuel env l = .ok (a, env2))
    (hr : evalArith fuel env2 r = .ok (b, env3)) :
    evalArith (fuel + 1) env (.pow l r) = .err env3 := by
  simp only [evalArith, hl, hr]
  simp [powOpt, hb]

/-- A division by zero in the right operand of a comma keeps the
environment the left operand reached: the assignment before the
failure persists, as in Bash's `(( B=2, 1 / 0 ))`. -/
theorem evalArith_comma_div_zero {fuel : Nat} {env env2 env3 : Env}
    {l r : Arith} {v : Int}
    (hl : evalArith fuel env l = .ok (v, env2))
    (hr : evalArith fuel env2 r = .err env3) :
    evalArith (fuel + 1) env (.comma l r) = .err env3 := by
  simp only [evalArith, hl, hr]

/-- A subscript at index `0` reads the scalar variable. -/
theorem evalArith_subscript_zero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {a : Int}
    (hi : evalArith fuel env idx = .ok (0, env2))
    (hv : lookupArith fuel env2 name = .ok (a, env2)) :
    evalArith (fuel + 1) env (.subscript name idx) = .ok (a, env2) := by
  simp only [evalArith, hi, scalarRead, hv]
  simp

/-- A subscript at any other index reads as `0`, leaving the
environment produced by the index untouched. -/
theorem evalArith_subscript_nonzero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {i : Int} (hi : i ≠ 0)
    (hidx : evalArith fuel env idx = .ok (i, env2)) :
    evalArith (fuel + 1) env (.subscript name idx) = .ok (0, env2) := by
  simp only [evalArith, hidx, scalarRead, hi]
  simp

/-- A subscripted assignment at index `0` writes the scalar
variable, evaluating the right-hand side before the index. -/
theorem evalArith_assignSub_zero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int}
    (he : evalArith fuel env e = .ok (v, env2))
    (hi : evalArith fuel env2 idx = .ok (0, env3)) :
    evalArith (fuel + 1) env (.assignSub name idx e) =
      .ok (wrap64 v, Env.set env3 name (toString (wrap64 v))) := by
  simp only [evalArith, he, hi, scalarWrite]
  simp

/-- A subscripted assignment at any other index yields the value
but leaves the environment unchanged. -/
theorem evalArith_assignSub_nonzero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v i : Int} (hi : i ≠ 0)
    (he : evalArith fuel env e = .ok (v, env2))
    (hidx : evalArith fuel env2 idx = .ok (i, env3)) :
    evalArith (fuel + 1) env (.assignSub name idx e) = .ok (wrap64 v, env3) := by
  simp only [evalArith, he, hidx, scalarWrite, hi]
  simp

end BashLean.Semantics

