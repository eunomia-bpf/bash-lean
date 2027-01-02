import BashLean.Semantics.StaticWord
import BashLean.Semantics.CasePattern

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Case-pattern extglob proofs

`compilePattern` rejects extended patterns: a literal carrying an
`op(` opener, a parsed `.extglob` / `.unclosedExtglob` part, or a
star/question operator immediately before a `(` literal. These
lemmas pin the literal scan and the three head forms, so a case
pattern reaching `applyCase` never treats an extended-pattern
operator as data.
-/

namespace BashLean.Semantics

/-- A literal with no `op(` pair is not an extended pattern. -/
theorem containsExtglobOp_nil : containsExtglobOp [] = false := rfl

theorem containsExtglobOp_singleton (b : UInt8) :
    containsExtglobOp [b] = false := rfl

/-- An `op(` pair is detected wherever it appears in a literal. -/
theorem containsExtglobOp_of_pair {op b : UInt8} (hop : op == 64 || op == 33 ||
    op == 63 || op == 43 || op == 42) :
    containsExtglobOp (op :: 40 :: b :: []) = true := by
  simp only [containsExtglobOp]
  have h40 : ((40 : UInt8) == 64 || (40 : UInt8) == 33 || (40 : UInt8) == 63 ||
      (40 : UInt8) == 43 || (40 : UInt8) == 42) = false := by decide
  rw [h40]
  simp [hop]

/-- A literal starting with an operator and ending in `(` is an
extended-pattern opener. -/
theorem containsExtglobOp_at (op : UInt8) (hop : op == 64 || op == 33 ||
    op == 63 || op == 43 || op == 42) :
    containsExtglobOp [op, 40] = true := by
  simp only [containsExtglobOp]
  simp [hop]

/-- A literal whose first byte is not an operator is not an
extended pattern at that position. -/
theorem containsExtglobOp_not_op {a b : UInt8} (ha : (a == 64 || a == 33 ||
    a == 63 || a == 43 || a == 42) = false) :
    containsExtglobOp [a, b] = false := by
  simp only [containsExtglobOp, ha, Bool.false_and, Bool.or_false]

/-- A literal `op(` rejects the pattern: the case-conversion
operand is parsed in `.operand` mode, so the operator arrives as
data, but Bash still reads it as an extended pattern. -/
theorem compilePattern_literal_extglob (env : Env) {b : ByteArray} (ps : List WordPart)
    (h : containsExtglobOp b.toList = true) :
    compilePattern env (.literal b :: ps) = none := by
  simp only [compilePattern, h, reduceIte]

/-- A parsed extended pattern rejects the pattern. -/
theorem compilePattern_extglob (env : Env) {op : GlobOp} {arms : OneOrMore (List WordPart)}
    (ps : List WordPart) :
    compilePattern env (.extglob op arms :: ps) = none := by
  unfold compilePattern
  rfl

/-- A parsed unclosed extended pattern rejects the pattern. -/
theorem compilePattern_unclosedExtglob (env : Env) {op : GlobOp}
    {arms : OneOrMore (List WordPart)} (ps : List WordPart) :
    compilePattern env (.unclosedExtglob op arms :: ps) = none := by
  unfold compilePattern
  rfl

/-- A star before a `(` literal is `*(…)`, an extended pattern. -/
theorem compilePattern_star_paren (env : Env) {b : ByteArray} (ps : List WordPart)
    (h : startsWithParen b = true) :
    compilePattern env (.star :: .literal b :: ps) = none := by
  simp only [compilePattern, h, reduceIte]

/-- A question before a `(` literal is `?(…)`, an extended pattern. -/
theorem compilePattern_question_paren (env : Env) {b : ByteArray} (ps : List WordPart)
    (h : startsWithParen b = true) :
    compilePattern env (.question :: .literal b :: ps) = none := by
  simp only [compilePattern, h, reduceIte]

end BashLean.Semantics
