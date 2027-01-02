import BashLean.Semantics.Arithmetic
import BashLean.Semantics.Substring

/-!
# Scalar subscripts

The statically determined fragment of `${NAME[idx]}` for a plain named
variable. `Env` models every variable as a single string, so a set
scalar is a one-element array: index `0`, and `-1` counting from the
end, select the value; every other index selects nothing, which Bash
reports as unset for `${NAME[idx]:-word}` and `${NAME[idx]:+word}` and
as empty for every other operator. An unset variable is empty at every
index, as it is without a subscript.

The index is an arithmetic expression evaluated with the generic
`BashLean.Semantics.Arithmetic` evaluator: the subscript word parts
are expanded first, their bytes read as arithmetic source, and the
result is accepted only when the expression cannot mutate the
environment (`arithPure`) and evaluating it leaves the environment
unchanged, so the expansion stays a pure function of `Env`. This
mirrors the handling of pure arithmetic in `staticWord?` and keeps the
semantics generic: the same index rules apply to every operator that
looks a variable up, because they all go through `paramValue`.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS

/-- Whether an arithmetic expression can only read the environment:
no assignments, no `++`/`--`, no calls. Reading a variable's text
recursively evaluates it, which can itself mutate, so callers also
check that evaluation leaves the environment unchanged. -/
def arithPure : Arith → Bool
  | .lit _ | .var _ => true
  | .neg e | .pos e | .not e | .bitNot e => arithPure e
  | .add l r | .sub l r | .mul l r | .div l r | .mod l r | .pow l r
  | .shl l r | .shr l r | .lt l r | .le l r | .gt l r | .ge l r
  | .eq l r | .ne l r | .bitAnd l r | .bitXor l r | .bitOr l r
  | .land l r | .lor l r | .comma l r => arithPure l && arithPure r
  | .ternary c t e => arithPure c && arithPure t && arithPure e
  | .preInc _ | .preDec _ | .postInc _ | .postDec _ => false
  | .assign _ _ | .addAssign _ _ | .subAssign _ _ | .mulAssign _ _
  | .divAssign _ _ | .modAssign _ _ | .shlAssign _ _ | .shrAssign _ _
  | .bitAndAssign _ _ | .bitXorAssign _ _ | .bitOrAssign _ _ => false

/-- The name of a plain named variable, or `none` for every other
parameter shape. -/
def paramName? : Parameter (List WordPart) → Option String
  | .variable name _ => String.fromUTF8? name
  | _ => none

/-- The index a subscript selects from already-expanded index bytes,
or `none` when the bytes are not valid UTF-8, do not parse, are
impure, evaluate to an error, or would mutate the environment. An
empty index expands to `0`, as in Bash. -/
def subscriptIndexOfBytes (env : Env) (bs : List UInt8) : Option Int :=
  match String.fromUTF8? (List.toByteArray bs) with
  | none => none
  | some src =>
    match parseArith src with
    | none => none
    | some e =>
      if !arithPure e then none
      else match evalArithDefault env e with
        | some (v, env2) => if env2 == env then some v else none
        | none => none

/-- The value of a subscripted named variable from already-expanded
index bytes: index `0` or `-1` selects the variable's value, every
other index selects nothing, and an unset variable is empty at every
index. `none` when the name is not valid UTF-8 or the index is not
statically determined. -/
def subscriptIndexValue (env : Env) (bs : List UInt8) (name : ByteArray) :
    Option (Option String) :=
  match String.fromUTF8? name with
  | none => none
  | some n =>
    match subscriptIndexOfBytes env bs with
    | none => none
    | some i => if i == 0 || i == -1 then some (Env.lookup env n) else some none

/-- Look up a plain named variable: `some (Env.lookup env n)` when the
parameter is a named variable with a decodable name, `none` for every
other parameter shape. -/
def paramLookup (p : Parameter (List WordPart)) (env : Env) : Option (Option String) :=
  match paramName? p with
  | some n => some (Env.lookup env n)
  | none => none

end BashLean.Semantics
