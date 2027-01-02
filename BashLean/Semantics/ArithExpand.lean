import BashLean.Semantics.Arithmetic

/-!
# Pure arithmetic expansion

The `$(( ... ))` / `$[...]` fragment of static word expansion: parse
and evaluate an already-expanded arithmetic source with the existing
`parseArith` / `evalArithDefault` evaluator, but only when the
expression cannot mutate the environment. Assignments, compound
assignments and `++`/`--` reject, so the expansion stays a pure
function of the incoming `Env`; `StaticWord.expandArith` additionally
rejects when evaluation of a variable's text would change `Env`.
Errors (division by zero, bad base, negative exponent, unparseable
source) reject as `none`, matching the fail-closed boundary.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- Whether an arithmetic expression cannot mutate the environment:
no assignment, compound assignment or increment/decrement anywhere
in it. Variable lookups are pure here only up to the text of the
variable's value, which `expandArith` checks against `Env` after
evaluation. -/
def isPureArith : Arith → Bool
  | .lit _ | .var _ => true
  -- A subscripted read is pure exactly when its index is: a subscript
  -- of `0` reads the scalar, any other index reads as `0`, and a
  -- pure index cannot change `Env`. Subscripted increments and
  -- assignments below always mutate, or may create an element the
  -- scalar `Env` cannot hold.
  | .subscript _ idx => isPureArith idx
  | .neg e | .pos e | .not e | .bitNot e => isPureArith e
  | .add l r | .sub l r | .mul l r | .div l r | .mod l r | .pow l r
  | .shl l r | .shr l r | .lt l r | .le l r | .gt l r | .ge l r
  | .eq l r | .ne l r | .bitAnd l r | .bitXor l r | .bitOr l r
  | .land l r | .lor l r | .comma l r => isPureArith l && isPureArith r
  | .preInc _ | .preDec _ | .postInc _ | .postDec _ => false
  | .preIncSub _ _ | .preDecSub _ _ | .postIncSub _ _ | .postDecSub _ _ => false
  | .assignSub _ _ _ | .addAssignSub _ _ _ | .subAssignSub _ _ _
  | .mulAssignSub _ _ _ | .divAssignSub _ _ _ | .modAssignSub _ _ _
  | .shlAssignSub _ _ _ | .shrAssignSub _ _ _ | .bitAndAssignSub _ _ _
  | .bitXorAssignSub _ _ _ | .bitOrAssignSub _ _ _ => false
  | .assign _ _ | .addAssign _ _ | .subAssign _ _ | .mulAssign _ _
  | .divAssign _ _ | .modAssign _ _ | .shlAssign _ _ | .shrAssign _ _
  | .bitAndAssign _ _ | .bitXorAssign _ _ | .bitOrAssign _ _ => false
  | .ternary c t e => isPureArith c && isPureArith t && isPureArith e

/-- Parse and evaluate an arithmetic expansion source, returning the
decimal result text with the updated environment. A mutating or
unparseable expression, or an evaluation error, rejects with `none`;
the caller checks that the environment is unchanged. -/
def expandArithWord (env : Env) (src : String) : Option (String × Env) :=
  match parseArith src with
  | none => none
  | some e =>
    if isPureArith e then
      match evalArithDefault env e with
      | some (v, env2) => some (toString v, env2)
      | none => none
    else none

/-- A literal evaluates to itself. -/
theorem isPureArith_lit (n : Int) : isPureArith (.lit n) = true := rfl

/-- A variable lookup is pure at the expression level. -/
theorem isPureArith_var (name : String) : isPureArith (.var name) = true := rfl

/-- An assignment mutates the environment. -/
theorem isPureArith_assign (name : String) (e : Arith) :
    isPureArith (.assign name e) = false := rfl

/-- An increment mutates the environment. -/
theorem isPureArith_preInc (name : String) :
    isPureArith (.preInc name) = false := rfl

/-- A subscripted read is pure exactly when its index is. -/
theorem isPureArith_sub {name : String} {idx : Arith} :
    isPureArith (.subscript name idx) = isPureArith idx := rfl

/-- A subscripted increment mutates the environment. -/
theorem isPureArith_postIncSub (name : String) (idx : Arith) :
    isPureArith (.postIncSub name idx) = false := rfl

/-- A subscripted assignment mutates the environment. -/
theorem isPureArith_assignSub (name : String) (idx e : Arith) :
    isPureArith (.assignSub name idx e) = false := rfl

/-- An unparseable source rejects. -/
theorem expandArithWord_parse_none {env : Env} {src : String}
    (h : parseArith src = none) : expandArithWord env src = none := by
  simp [expandArithWord, h]

/-- A mutating expression rejects even when its value would be
determined. -/
theorem expandArithWord_impure_none {env : Env} {src : String} {e : Arith}
    (hp : parseArith src = some e) (h : isPureArith e = false) :
    expandArithWord env src = none := by
  simp [expandArithWord, hp, h]

end BashLean.Semantics
