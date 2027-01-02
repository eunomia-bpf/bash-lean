import BashLean.Parser.Parser

open BashLean.Syntax BashLean.Parser

/-!
# Extended-pattern detection for case-conversion patterns

The case-conversion operand is parsed in `.operand` mode, where
extended patterns are off, so `^(a|b)` reaches `compilePattern` as
one literal. Bash still treats it as an extended pattern for case
conversion. These two scans let `compilePattern` reject such
literals (and operator parts followed by a `(` literal) instead of
reading the operator as data.
-/

namespace BashLean.Semantics

/-- Whether a literal contains an extended-pattern opener: one of
`@`, `!`, `?`, `+`, `*` immediately before `(`. -/
def containsExtglobOp : List UInt8 → Bool
  | [] => false
  | _ :: [] => false
  | a :: b :: rest =>
    ((a == 64 || a == 33 || a == 63 || a == 43 || a == 42) && b == 40) ||
      containsExtglobOp (b :: rest)

/-- Whether a literal starts with `(`. -/
def startsWithParen (b : ByteArray) : Bool :=
  b.toList.head? == some 40

end BashLean.Semantics
