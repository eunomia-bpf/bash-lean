import BashLean.Semantics.ArithNegExp
import BashLean.OS.Env

namespace BashLean.Semantics

open BashLean.OS

mutual
/-- Evaluate an arithmetic expression, threading the `Env` so
assignments persist. Returns `none` on division by zero or a
negative exponent. Fuel bounds both expression depth and the
recursion through variable values. -/
def evalArith : Nat → Env → Arith → Option (Int × Env)
  | _, env, .lit n => some (wrap64 n, env)
  | 0, _, _ => none
  | fuel + 1, env, .var name => lookupArith fuel env name
  | fuel + 1, env, .subscript name idx =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      if i = 0 then lookupArith fuel env2 name else some (0, env2)
    | none => none
  | fuel + 1, env, .preIncSub name idx =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      if i = 0 then
        match lookupArith fuel env2 name with
        | some (v, env3) =>
          let v2 := wrap64 (v + 1)
          some (v2, Env.set env3 name (toString v2))
        | none => none
      else some (1, env2)
    | none => none
  | fuel + 1, env, .preDecSub name idx =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      if i = 0 then
        match lookupArith fuel env2 name with
        | some (v, env3) =>
          let v2 := wrap64 (v - 1)
          some (v2, Env.set env3 name (toString v2))
        | none => none
      else some (-1, env2)
    | none => none
  | fuel + 1, env, .postIncSub name idx =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      if i = 0 then
        match lookupArith fuel env2 name with
        | some (v, env3) =>
          let v2 := wrap64 (v + 1)
          some (v, Env.set env3 name (toString v2))
        | none => none
      else some (0, env2)
    | none => none
  | fuel + 1, env, .postDecSub name idx =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      if i = 0 then
        match lookupArith fuel env2 name with
        | some (v, env3) =>
          let v2 := wrap64 (v - 1)
          some (v, Env.set env3 name (toString v2))
        | none => none
      else some (0, env2)
    | none => none
  | fuel + 1, env, .assignSub name idx e =>
    match evalArith fuel env e with
    | some (v, env2) =>
      match evalArith fuel env2 idx with
      | some (i, env3) =>
        if i = 0 then
          let v2 := wrap64 v
          some (v2, Env.set env3 name (toString v2))
        else some (wrap64 v, env3)
      | none => none
    | none => none
  | fuel + 1, env, .addAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          let v := wrap64 (a + b)
          some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .subAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          let v := wrap64 (a - b)
          some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .mulAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          let v := wrap64 (a * b)
          some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .divAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          if b = 0 then none
          else
            let v := wrap64 (tdiv a b)
            some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .modAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          if b = 0 then none
          else
            let v := wrap64 (tmod a b)
            some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .shlAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          let v := shl a b
          some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .shrAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          let v := shr a b
          some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .bitAndAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          let v := bitAnd a b
          some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .bitXorAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          let v := bitXor a b
          some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
  | fuel + 1, env, .bitOrAssignSub name idx e =>
    match evalArith fuel env idx with
    | some (i, env2) =>
      match readSub fuel env2 name i with
      | some (a, env3) =>
        match evalArith fuel env3 e with
        | some (b, env4) =>
          let v := bitOr a b
          some (v, writeSub env4 name i v)
        | none => none
      | none => none
    | none => none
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

/-- Read a subscripted name: index `0` selects the scalar value of
`name`, any other index reads as `0` (a distinct, unmodelled array
element). The environment is threaded unchanged on the read. -/
def readSub (fuel : Nat) (env : Env) (name : String) (i : Int) : Option (Int × Env) :=
  if i = 0 then lookupArith fuel env name else some (0, env)

/-- Write a subscripted name: index `0` updates the scalar `name`;
any other index creates a distinct, unmodelled array element, so
the environment is returned unchanged. -/
def writeSub (env : Env) (name : String) (i v : Int) : Env :=
  if i = 0 then Env.set env name (toString v) else env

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

/-- A subscripted read at index `0` selects the scalar value. -/
theorem evalArith_subscript_zero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx : Arith} {v : Int}
    (hi : evalArith fuel env idx = some (0, env2))
    (h : lookupArith fuel env2 name = some (v, env3)) :
    evalArith (fuel + 1) env (.subscript name idx) = some (v, env3) := by
  simp only [evalArith, hi]
  simp [h]

/-- A subscripted read at any other index reads as `0`, leaving
the environment as the index evaluation left it. -/
theorem evalArith_subscript_nonzero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {i : Int} (hi : i ≠ 0)
    (hidx : evalArith fuel env idx = some (i, env2)) :
    evalArith (fuel + 1) env (.subscript name idx) = some (0, env2) := by
  simp only [evalArith, hidx]
  simp [hi]

/-- A subscripted assignment evaluates the right-hand side first,
then the index; at index `0` it writes the scalar. -/
theorem evalArith_assignSub_zero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int}
    (he : evalArith fuel env e = some (v, env2))
    (hi : evalArith fuel env2 idx = some (0, env3)) :
    evalArith (fuel + 1) env (.assignSub name idx e) =
      some (wrap64 v, Env.set env3 name (toString (wrap64 v))) := by
  simp only [evalArith, he, hi]
  simp

/-- A subscripted assignment at a non-zero index yields the value
but leaves the environment as the index evaluation left it. -/
theorem evalArith_assignSub_nonzero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v i : Int} (hi : i ≠ 0)
    (he : evalArith fuel env e = some (v, env2))
    (hidx : evalArith fuel env2 idx = some (i, env3)) :
    evalArith (fuel + 1) env (.assignSub name idx e) = some (wrap64 v, env3) := by
  simp only [evalArith, he, hidx]
  simp [hi]

theorem evalArith_pow_neg_exp {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hb : b < 0)
    (hl : evalArith fuel env l = some (a, env2))
    (hr : evalArith fuel env2 r = some (b, env3)) :
    evalArith (fuel + 1) env (.pow l r) = none := by
  simp only [evalArith, hl, hr]
  simp [powOpt, hb]

end BashLean.Semantics

