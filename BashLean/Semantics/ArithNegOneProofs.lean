import BashLean.Semantics.Arithmetic

namespace BashLean.Semantics

open BashLean.OS

/-- A subscripted assignment at index `-1` on a set scalar writes
the scalar variable, evaluating the right-hand side before the
index. In Bash 5.2, `-1` names the last element of a set scalar,
which is element `0`. -/
theorem evalArith_assignSub_neg_one {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int} {s : String}
    (he : evalArith fuel env e = .ok v env2)
    (hi : evalArith fuel env2 idx = .ok (-1) env3)
    (hset : Env.lookup env3 name = some s) :
    evalArith (fuel + 1) env (.assignSub name idx e) =
      .ok (wrap64 v) (Env.set env3 name (toString (wrap64 v))) := by
  simp [evalArith, he, hi, scalarWrite, hset]

/-- A subscripted assignment at index `-1` on an unset name yields
the value but leaves the environment unchanged: there is no set
scalar for the last element to alias. -/
theorem evalArith_assignSub_neg_one_unset {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int}
    (he : evalArith fuel env e = .ok v env2)
    (hi : evalArith fuel env2 idx = .ok (-1) env3)
    (habs : Env.lookup env3 name = none) :
    evalArith (fuel + 1) env (.assignSub name idx e) = .ok (wrap64 v) env3 := by
  simp [evalArith, he, hi, scalarWrite, habs]

/-- A compound subscripted assignment at index `-1` on a set
scalar reads `0`, as a pure read of a negative index does, and
then writes the computed value into the scalar variable. -/
theorem evalArith_addAssignSub_neg_one {fuel : Nat} {env env2 env4 : Env} {name : String}
    {idx e : Arith} {b : Int} {s : String}
    (hi : evalArith fuel env idx = .ok (-1) env2)
    (he : evalArith fuel env2 e = .ok b env4)
    (hset : Env.lookup env4 name = some s) :
    evalArith (fuel + 1) env (.addAssignSub name idx e) =
      .ok (wrap64 (0 + b)) (Env.set env4 name (toString (wrap64 (0 + b)))) := by
  simp [evalArith, hi, he, scalarRead, scalarWrite, hset]

end BashLean.Semantics
