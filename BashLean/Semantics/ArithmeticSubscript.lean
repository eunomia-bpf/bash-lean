import BashLean.Semantics.Arithmetic

namespace BashLean.Semantics

open BashLean.OS

/-- Index `0` always writes the scalar variable, whatever the
environment holds. -/
theorem scalarWrite?_zero (env : Env) (name : String) (v : Int) :
    scalarWrite? env name 0 = true := by
  simp [scalarWrite?]

/-- A positive index never writes the scalar variable, whatever
the environment holds. -/
theorem scalarWrite?_pos {env : Env} {name : String} {i : Int} (hi : 0 < i) :
    scalarWrite? env name i = false := by
  simp [scalarWrite?, hi, show i ≠ 0 by omega, show i ≠ -1 by omega]

/-- An index below `-1` never writes the scalar variable,
whatever the environment holds. -/
theorem scalarWrite?_below_neg1 {env : Env} {name : String} {i : Int} (hi : i < -1) :
    scalarWrite? env name i = false := by
  simp [scalarWrite?, hi, show i ≠ 0 by omega, show i ≠ -1 by omega]

/-- Index `-1` writes the scalar variable exactly when the
variable is set, whatever its text holds. -/
theorem scalarWrite?_neg1 (env : Env) (name : String) :
    scalarWrite? env name (-1) = (Env.lookup env name).isSome := by
  simp [scalarWrite?]

/-- A subscripted assignment at a positive index yields the value
but leaves the environment unchanged. -/
theorem evalArith_assignSub_pos {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v i : Int} (hi : 0 < i)
    (he : evalArith fuel env e = .ok v env2)
    (hidx : evalArith fuel env2 idx = .ok i env3) :
    evalArith (fuel + 1) env (.assignSub name idx e) = .ok (wrap64 v) env3 := by
  simp [evalArith, he, hidx, scalarWrite, scalarWrite?, hi,
    show i ≠ 0 by omega, show i ≠ -1 by omega]

/-- A subscripted assignment at index `-1` on a set scalar writes
the scalar variable, evaluating the right-hand side before the
index, as Bash does after converting the scalar to an array whose
only element is index `0`. -/
theorem evalArith_assignSub_neg1_set {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int}
    (he : evalArith fuel env e = .ok v env2)
    (hidx : evalArith fuel env2 idx = .ok (-1) env3)
    (h : (Env.lookup env3 name).isSome = true) :
    evalArith (fuel + 1) env (.assignSub name idx e) =
      .ok (wrap64 v) (Env.set env3 name (toString (wrap64 v))) := by
  simp [evalArith, he, hidx, scalarWrite, scalarWrite?, h]

/-- A subscripted assignment at an index below `-1` yields the
value but leaves the environment unchanged. -/
theorem evalArith_assignSub_below_neg1 {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v i : Int} (hi : i < -1)
    (he : evalArith fuel env e = .ok v env2)
    (hidx : evalArith fuel env2 idx = .ok i env3) :
    evalArith (fuel + 1) env (.assignSub name idx e) = .ok (wrap64 v) env3 := by
  simp [evalArith, he, hidx, scalarWrite, scalarWrite?, hi,
    show i ≠ 0 by omega, show i ≠ -1 by omega]

/-- A subscripted assignment at index `-1` on an unset variable
yields the value but leaves the environment unchanged. -/
theorem evalArith_assignSub_neg1_unset {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int}
    (he : evalArith fuel env e = .ok v env2)
    (hidx : evalArith fuel env2 idx = .ok (-1) env3)
    (h : Env.lookup env3 name = none) :
    evalArith (fuel + 1) env (.assignSub name idx e) = .ok (wrap64 v) env3 := by
  simp [evalArith, he, hidx, scalarWrite, scalarWrite?, h]

end BashLean.Semantics
