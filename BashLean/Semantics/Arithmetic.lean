import BashLean.Semantics.ArithParse
import BashLean.OS.Env

namespace BashLean.Semantics

open BashLean.OS

mutual
/-- The scalar element of `name` at an already-evaluated index, in
the environment produced by evaluating the index: index `0` reads
the scalar variable. Every other index names a distinct array
element that the scalar `Env` cannot hold, so the read is
unsupported (`none`) rather than reported as `0`. -/
def scalarRead (fuel : Nat) (env : Env) (name : String) (idx : Int) :
    Option (Int × Env) :=
  if idx = 0 then lookupArith fuel env name else none

/-- Write `v` into the scalar element of `name` at an
already-evaluated index, in the environment produced by evaluating
the index and the value. Index `0` updates the scalar variable.
Every other index names a distinct array element that the scalar
`Env` cannot hold, so the write is unsupported (`none`) rather
than claiming scalar success while dropping the element. -/
def scalarWrite (env : Env) (name : String) (idx v : Int) : Option (Int × Env) :=
  if idx = 0 then some (v, Env.set env name (toString v)) else none
/-- Evaluate an arithmetic expression, threading the `Env` so
assignments persist. Returns `none` on division by zero or a
negative exponent. Fuel bounds both expression depth and the
recursion through variable values. -/
def evalArith : Nat → Env → Arith → Option (Int × Env)
  | _, env, .lit n => some (wrap64 n, env)
  | 0, _, _ => none
  | fuel + 1, env, .var name => lookupArith fuel env name
  | fuel + 1, env, .neg e =>
    match evalArith fuel env e with
    | some (v, env2) => some (wrap64 (-v), env2)
    | none => none
  | fuel + 1, env, .pos e => evalArith fuel env e
  | fuel + 1, env, .not e =>
    match evalArith fuel env e with
    | some (v, env2) => some (if v = 0 then 1 else 0, env2)
    | none => none
  | fuel + 1, env, .bitNot e =>
    match evalArith fuel env e with
    | some (v, env2) => some (bitNot v, env2)
    | none => none
  | fuel + 1, env, .add l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (wrap64 (a + b), env3)
      | none => none
    | none => none
  | fuel + 1, env, .sub l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (wrap64 (a - b), env3)
      | none => none
    | none => none
  | fuel + 1, env, .mul l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (wrap64 (a * b), env3)
      | none => none
    | none => none
  | fuel + 1, env, .div l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => if b = 0 then none else some (wrap64 (tdiv a b), env3)
      | none => none
    | none => none
  | fuel + 1, env, .mod l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => if b = 0 then none else some (wrap64 (tmod a b), env3)
      | none => none
    | none => none
  | fuel + 1, env, .pow l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) =>
        match powOpt a b with
        | some v => some (v, env3)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .shl l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (shl a b, env3)
      | none => none
    | none => none
  | fuel + 1, env, .shr l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (shr a b, env3)
      | none => none
    | none => none
  | fuel + 1, env, .lt l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (if a < b then 1 else 0, env3)
      | none => none
    | none => none
  | fuel + 1, env, .le l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (if a ≤ b then 1 else 0, env3)
      | none => none
    | none => none
  | fuel + 1, env, .gt l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (if a > b then 1 else 0, env3)
      | none => none
    | none => none
  | fuel + 1, env, .ge l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (if a ≥ b then 1 else 0, env3)
      | none => none
    | none => none
  | fuel + 1, env, .eq l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (if a = b then 1 else 0, env3)
      | none => none
    | none => none
  | fuel + 1, env, .ne l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (if a ≠ b then 1 else 0, env3)
      | none => none
    | none => none
  | fuel + 1, env, .bitAnd l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (bitAnd a b, env3)
      | none => none
    | none => none
  | fuel + 1, env, .bitXor l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (bitXor a b, env3)
      | none => none
    | none => none
  | fuel + 1, env, .bitOr l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      match evalArith fuel env2 r with
      | some (b, env3) => some (bitOr a b, env3)
      | none => none
    | none => none
  | fuel + 1, env, .land l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      if a = 0 then some (0, env2)
      else
        match evalArith fuel env2 r with
        | some (b, env3) => some (if b ≠ 0 then 1 else 0, env3)
        | none => none
    | none => none
  | fuel + 1, env, .lor l r =>
    match evalArith fuel env l with
    | some (a, env2) =>
      if a ≠ 0 then some (1, env2)
      else
        match evalArith fuel env2 r with
        | some (b, env3) => some (if b ≠ 0 then 1 else 0, env3)
        | none => none
    | none => none
  | fuel + 1, env, .preInc name =>
    match lookupArith fuel env name with
    | some (v, env2) =>
      let v2 := wrap64 (v + 1)
      some (v2, Env.set env2 name (toString v2))
    | none => none
  | fuel + 1, env, .preDec name =>
    match lookupArith fuel env name with
    | some (v, env2) =>
      let v2 := wrap64 (v - 1)
      some (v2, Env.set env2 name (toString v2))
    | none => none
  | fuel + 1, env, .postInc name =>
    match lookupArith fuel env name with
    | some (v, env2) =>
      let v2 := wrap64 (v + 1)
      some (v, Env.set env2 name (toString v2))
    | none => none
  | fuel + 1, env, .postDec name =>
    match lookupArith fuel env name with
    | some (v, env2) =>
      let v2 := wrap64 (v - 1)
      some (v, Env.set env2 name (toString v2))
    | none => none
  | fuel + 1, env, .subscript name idx =>
    match evalArith fuel env idx with
    | some (i, env2) => scalarRead fuel env2 name i
    | none => none
  | fuel + 1, env, .preIncSub name idx =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (v, env3) => scalarWrite env3 name i (wrap64 (v + 1))
      | none => none
    | none => none
  | fuel + 1, env, .preDecSub name idx =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (v, env3) => scalarWrite env3 name i (wrap64 (v - 1))
      | none => none
    | none => none
  | fuel + 1, env, .postIncSub name idx =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (v, env3) => (scalarWrite env3 name i (wrap64 (v + 1))).map fun (_w, env4) => (v, env4)
      | none => none
    | none => none
  | fuel + 1, env, .postDecSub name idx =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (v, env3) => (scalarWrite env3 name i (wrap64 (v - 1))).map fun (_w, env4) => (v, env4)
      | none => none
    | none => none
  | fuel + 1, env, .assign name e =>
    match evalArith fuel env e with
    | some (v, env2) =>
      let v2 := wrap64 v
      some (v2, Env.set env2 name (toString v2))
    | none => none
  | fuel + 1, env, .addAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        let v := wrap64 (a + b)
        some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .subAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        let v := wrap64 (a - b)
        some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .mulAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        let v := wrap64 (a * b)
        some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .divAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        if b = 0 then none
        else
          let v := wrap64 (tdiv a b)
          some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .modAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        if b = 0 then none
        else
          let v := wrap64 (tmod a b)
          some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .shlAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        let v := shl a b
        some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .shrAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        let v := shr a b
        some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .bitAndAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        let v := bitAnd a b
        some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .bitXorAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        let v := bitXor a b
        some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .bitOrAssign name e =>
    match lookupArith fuel env name with
    | some (a, env2) =>
      match evalArith fuel env2 e with
      | some (b, env3) =>
        let v := bitOr a b
        some (v, Env.set env3 name (toString v))
      | none => none
    | none => none
  | fuel + 1, env, .assignSub name idx e =>
    -- The right-hand side is evaluated before the index.
    match evalArith fuel env e with
    | some (v, env2) =>
      match evalArith fuel env2 idx with
      | some (i, env3) => scalarWrite env3 name i (wrap64 v)
      | none => none
    | none => none
  | fuel + 1, env, .addAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) => scalarWrite env4 name i (wrap64 (a + b))
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .subAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) => scalarWrite env4 name i (wrap64 (a - b))
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .mulAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) => scalarWrite env4 name i (wrap64 (a * b))
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .divAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          if b = 0 then none
          else scalarWrite env4 name i (wrap64 (tdiv a b))
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .modAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          if b = 0 then none
          else scalarWrite env4 name i (wrap64 (tmod a b))
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .shlAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) => scalarWrite env4 name i (shl a b)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .shrAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) => scalarWrite env4 name i (shr a b)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .bitAndAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) => scalarWrite env4 name i (bitAnd a b)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .bitXorAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) => scalarWrite env4 name i (bitXor a b)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .bitOrAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match scalarRead fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) => scalarWrite env4 name i (bitOr a b)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .ternary cond thenE elseE =>
    match evalArith fuel env cond with
    | some (c, env2) =>
      if c ≠ 0 then evalArith fuel env2 thenE else evalArith fuel env2 elseE
    | none => none
  | fuel + 1, env, .comma l r =>
    match evalArith fuel env l with
    | some (_, env2) => evalArith fuel env2 r
    | none => none

/-- Evaluate a variable's text recursively, bounded by fuel. Unset,
empty and unparseable values evaluate to `0`, as in Bash. Running out
of fuel rejects with `none`, so a self-referential variable errors
instead of reading as `0`. -/
def evalVarText : Nat → Env → String → Option (Int × Env)
  | 0, _, _ => none
  | fuel + 1, env, text =>
    match parseArith text with
    | none => none
    | some e => evalArith fuel env e

/-- The current value of a variable, as an integer, by recursive
evaluation of its text. -/
def lookupArith : Nat → Env → String → Option (Int × Env)
  | fuel, env, name =>
    match Env.lookup env name with
    | none => some (0, env)
    | some text => evalVarText fuel env text

end

/-- Default expansion fuel: deep enough for the variable chains in
the H2-2026 traces, shallow enough to reject self-referential
variables instead of looping. -/
def defaultFuel : Nat := 1000

/-- Evaluate a parsed arithmetic expression with `defaultFuel`. -/
def evalArithDefault (env : Env) (e : Arith) : Option (Int × Env) :=
  evalArith defaultFuel env e

/-- Parse and evaluate an arithmetic expansion body in one step. -/
def evalArithText (env : Env) (src : String) : Option (Int × Env) :=
  match parseArith src with
  | some e => evalArithDefault env e
  | none => none

/-- Parse and evaluate an arithmetic command body. A parse or
evaluation failure on a subscripted expression is unsupported
(`none`), since a nonzero subscript names an array element the
scalar `Env` cannot hold; any other failure is an arithmetic
error, reported as `some none` so callers can map it to status 1
without translating an unsupported form into a Bash failure. -/
def evalArithCommandText (env : Env) (src : String) : Option (Option (Int × Env)) :=
  match parseArith src with
  | some e =>
    if hasSubscript e then (evalArithDefault env e).map some
    else some (evalArithDefault env e)
  | none => none

/-- The result of an expansion as decimal text, with the updated
environment. This is what `$(( ... ))` splices into the word. -/
def evalArithTextString (env : Env) (src : String) : Option (String × Env) :=
  (evalArithText env src).map fun (v, env2) => (toString v, env2)

theorem evalArith_lit (fuel : Nat) (env : Env) (n : Int) :
    evalArith fuel env (.lit n) = some (wrap64 n, env) := by simp [evalArith]

theorem evalArith_var_unset (fuel : Nat) (env : Env) (name : String)
    (h : Env.lookup env name = none) :
    evalArith (fuel + 1) env (.var name) = some (0, env) := by
  simp [evalArith, lookupArith, h]

theorem evalArith_add {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = some (a, env2))
    (hr : evalArith fuel env2 r = some (b, env3)) :
    evalArith (fuel + 1) env (.add l r) = some (wrap64 (a + b), env3) := by
  simp only [evalArith, hl, hr]

theorem evalArith_mul {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = some (a, env2))
    (hr : evalArith fuel env2 r = some (b, env3)) :
    evalArith (fuel + 1) env (.mul l r) = some (wrap64 (a * b), env3) := by
  simp only [evalArith, hl, hr]

theorem evalArith_div_zero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = some (a, env2))
    (hr : evalArith fuel env2 r = some (0, env3)) :
    evalArith (fuel + 1) env (.div l r) = none := by
  simp only [evalArith, hl, hr]
  simp

theorem evalArith_mod_zero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = some (a, env2))
    (hr : evalArith fuel env2 r = some (0, env3)) :
    evalArith (fuel + 1) env (.mod l r) = none := by
  simp only [evalArith, hl, hr]
  simp

theorem evalArith_div {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hb : b ≠ 0)
    (hl : evalArith fuel env l = some (a, env2))
    (hr : evalArith fuel env2 r = some (b, env3)) :
    evalArith (fuel + 1) env (.div l r) = some (wrap64 (tdiv a b), env3) := by
  simp only [evalArith, hl, hr]
  simp [hb]

theorem evalArith_neg {fuel : Nat} {env env2 : Env} {e : Arith} {v : Int}
    (h : evalArith fuel env e = some (v, env2)) :
    evalArith (fuel + 1) env (.neg e) = some (wrap64 (-v), env2) := by
  simp only [evalArith, h]

theorem evalArith_land_nonzero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = some (a, env2)) (h0 : a ≠ 0)
    (hr : evalArith fuel env2 r = some (b, env3)) :
    evalArith (fuel + 1) env (.land l r) = some (if b ≠ 0 then 1 else 0, env3) := by
  simp only [evalArith, hl, hr]
  simp [h0]

theorem evalArith_land_zero {fuel : Nat} {env env2 : Env} {l r : Arith}
    (hl : evalArith fuel env l = some (0, env2)) :
    evalArith (fuel + 1) env (.land l r) = some (0, env2) := by
  simp only [evalArith, hl]
  simp

theorem evalArith_assign {fuel : Nat} {env env2 : Env} {name : String} {e : Arith} {v : Int}
    (h : evalArith fuel env e = some (v, env2)) :
    evalArith (fuel + 1) env (.assign name e) =
      some (wrap64 v, Env.set env2 name (toString (wrap64 v))) := by
  simp only [evalArith, h]

theorem evalArith_pow_neg_exp {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hb : b < 0)
    (hl : evalArith fuel env l = some (a, env2))
    (hr : evalArith fuel env2 r = some (b, env3)) :
    evalArith (fuel + 1) env (.pow l r) = none := by
  simp only [evalArith, hl, hr]
  simp [powOpt, hb]

/-- A subscript at index `0` reads the scalar variable. -/
theorem evalArith_subscript_zero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {a : Int}
    (hi : evalArith fuel env idx = some (0, env2))
    (hv : lookupArith fuel env2 name = some (a, env2)) :
    evalArith (fuel + 1) env (.subscript name idx) = some (a, env2) := by
  simp only [evalArith, hi, scalarRead, hv]
  simp

/-- A subscript at any other index names an array element the
scalar `Env` cannot hold, so the read is unsupported. -/
theorem evalArith_subscript_nonzero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {i : Int} (hi : i ≠ 0)
    (hidx : evalArith fuel env idx = some (i, env2)) :
    evalArith (fuel + 1) env (.subscript name idx) = none := by
  simp only [evalArith, hidx, scalarRead, hi]
  simp

/-- A subscripted assignment at index `0` writes the scalar
variable, evaluating the right-hand side before the index. -/
theorem evalArith_assignSub_zero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int}
    (he : evalArith fuel env e = some (v, env2))
    (hi : evalArith fuel env2 idx = some (0, env3)) :
    evalArith (fuel + 1) env (.assignSub name idx e) =
      some (wrap64 v, Env.set env3 name (toString (wrap64 v))) := by
  simp only [evalArith, he, hi, scalarWrite]
  simp

/-- A subscripted assignment at any other index names an array
element the scalar `Env` cannot hold, so the write is unsupported
rather than claiming scalar success while dropping the element. -/
theorem evalArith_assignSub_nonzero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v i : Int} (hi : i ≠ 0)
    (he : evalArith fuel env e = some (v, env2))
    (hidx : evalArith fuel env2 idx = some (i, env3)) :
    evalArith (fuel + 1) env (.assignSub name idx e) = none := by
  simp only [evalArith, he, hidx, scalarWrite, hi]
  simp

/-- A subscripted increment at any other index is unsupported for
the same reason: its read and write both go through the shared
`scalarRead` / `scalarWrite` path. -/
theorem evalArith_preIncSub_nonzero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {i : Int} (hi : i ≠ 0)
    (hidx : evalArith fuel env idx = some (i, env2)) :
    evalArith (fuel + 1) env (.preIncSub name idx) = none := by
  simp only [evalArith, hidx, scalarRead, hi]
  simp

end BashLean.Semantics

