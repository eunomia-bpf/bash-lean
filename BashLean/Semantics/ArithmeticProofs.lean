import BashLean.Semantics.Arithmetic

namespace BashLean.Semantics

open BashLean.OS

/-! ## Arithmetic evaluator laws

The `evalArith` equations: literals, variable reads, operators,
short-circuit gates, assignments and subscript reads. A failing
subscript index is `fatal`, not `err`: the enclosing `(( … ))` or
`for (( … ))` ends the shell. -/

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

/-- A failing index is fatal before the scalar is read: the
enclosing `(( … ))` or `for (( … ))` ends the shell, unlike an
ordinary error. -/
theorem evalArith_subscript_err {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith}
    (hi : evalArith fuel env idx = .err env2) :
    evalArith (fuel + 1) env (.subscript name idx) = .fatal env2 := by
  simp [evalArith, hi]

/-- A fatal index failure propagates through a subscript read. -/
theorem evalArith_subscript_fatal {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith}
    (hi : evalArith fuel env idx = .fatal env2) :
    evalArith (fuel + 1) env (.subscript name idx) = .fatal env2 := by
  simp [evalArith, hi]

/-- A subscripted assignment at index `0` writes the scalar
variable, evaluating the right-hand side before the index. -/
theorem evalArith_assignSub_zero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int}
    (he : evalArith fuel env e = .ok v env2)
    (hi : evalArith fuel env2 idx = .ok 0 env3) :
    evalArith (fuel + 1) env (.assignSub name idx e) =
      .ok (wrap64 v) (Env.set env3 name (toString (wrap64 v))) := by
  simp [evalArith, he, hi, scalarWrite]

/-- A subscripted assignment at any other index yields the value
but leaves the environment unchanged. -/
theorem evalArith_assignSub_nonzero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v i : Int} (hi : i ≠ 0)
    (he : evalArith fuel env e = .ok v env2)
    (hidx : evalArith fuel env2 idx = .ok i env3) :
    evalArith (fuel + 1) env (.assignSub name idx e) = .ok (wrap64 v) env3 := by
  simp [evalArith, he, hidx, scalarWrite, hi]

end BashLean.Semantics
