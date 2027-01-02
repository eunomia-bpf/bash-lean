import BashLean.Semantics.ArithParser

namespace BashLean.Semantics

/-- The value of an expression that is a literal under a chain of
unary `+`, `-`, `!` and `~` (`-1`, `-+1`, `~0`), or `none` when
the sign chain reaches anything else. `!` and `~` are handled
exactly: `!n` is `1` for `n = 0` and `0` otherwise, `~n` is
`-n - 1`. -/
def literalVal? : Arith → Option Int
  | .lit n => some n
  | .neg e => literalVal? e |>.map (· * -1)
  | .pos e => literalVal? e
  | .not e => literalVal? e |>.map fun n => if n = 0 then 1 else 0
  | .bitNot e => literalVal? e |>.map fun n => -n - 1
  | _ => none

/-- `some true` when the expression is statically negative, `some
false` when it is statically non-negative, `none` when its sign is
not known without evaluating (`2 ** -X`, `2 ** (-1 ** 2)`). A
power is negative only for a negative literal base to an odd
literal exponent; otherwise the sign chain is decided by
`literalVal?` (`-0` is not negative, `~0` is). -/
def staticallyNeg? : Arith → Option Bool
  | .pow l r =>
      match literalVal? l, literalVal? r with
      | some a, some b => some (a < 0 && b % 2 ≠ 0)
      | _, _ => none
  | e => (literalVal? e).map fun n => n < 0

/-- `true` when the expression contains a `**` whose exponent is
statically negative (`2 ** -1`, `2 ** -+1`, `2 ** - 1`, even
inside a branch `&&`, `||` or `?:` never evaluates). Bash reports
these at parse time, before any short-circuiting. A named exponent
is not flagged: its value is only known when evaluated. -/
def staticallyNegExp : Arith → Bool
  | .neg e | .pos e | .not e | .bitNot e => staticallyNegExp e
  | .pow l r => staticallyNegExp l || staticallyNegExp r || (staticallyNeg? r = some true)
  | .add l r | .sub l r | .mul l r | .div l r | .mod l r | .shl l r | .shr l r
  | .lt l r | .le l r | .gt l r | .ge l r | .eq l r | .ne l r
  | .bitAnd l r | .bitXor l r | .bitOr l r | .land l r | .lor l r
  | .comma l r => staticallyNegExp l || staticallyNegExp r
  | .ternary c t e => staticallyNegExp c || staticallyNegExp t || staticallyNegExp e
  | .assign _ e | .addAssign _ e | .subAssign _ e | .mulAssign _ e | .divAssign _ e
  | .modAssign _ e | .shlAssign _ e | .shrAssign _ e | .bitAndAssign _ e
  | .bitXorAssign _ e | .bitOrAssign _ e => staticallyNegExp e
  | .subscript _ idx | .preIncSub _ idx | .preDecSub _ idx
  | .postIncSub _ idx | .postDecSub _ idx => staticallyNegExp idx
  | .assignSub _ idx e | .addAssignSub _ idx e | .subAssignSub _ idx e
  | .mulAssignSub _ idx e | .divAssignSub _ idx e | .modAssignSub _ idx e
  | .shlAssignSub _ idx e | .shrAssignSub _ idx e | .bitAndAssignSub _ idx e
  | .bitXorAssignSub _ idx e | .bitOrAssignSub _ idx e =>
      staticallyNegExp idx || staticallyNegExp e
  | _ => false

/-- Parse a whole arithmetic expression string. Empty input is `0`,
as in Bash. Trailing tokens are rejected. A statically negative
exponent (`2 ** -1`) is rejected even inside a branch `&&`, `||`
or `?:` never evaluates, as Bash reports it at parse time. -/
def parseArith (src : String) : Option Arith :=
  match tokenizeChars src.toList with
  | none => none
  | some [] => some (.lit 0)
  | some toks =>
    match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
    | some (e, st) => if st.pos = toks.length && !staticallyNegExp e then some e else none
    | none => none

end BashLean.Semantics
