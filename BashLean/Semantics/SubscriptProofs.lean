import BashLean.Semantics.Subscript
import BashLean.Semantics.StaticWord
import BashLean.OS.Env

/-!
# Scalar subscript expansion theorems

The `arithPure` / `subscriptIndexOfBytes` / `subscriptIndexValue` /
`paramValue` lemmas for `${NAME[idx]}` on a scalar variable, kept here
so `BashLean.Semantics.StaticWord` stays under the line cap.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

/-- Assignments mutate the environment, so they are impure. -/
theorem arithPure_assign (name : String) (e : Arith) :
    arithPure (.assign name e) = false := rfl

/-- `++`/`--` mutate the environment, so they are impure. -/
theorem arithPure_preInc (name : String) : arithPure (.preInc name) = false := rfl

theorem arithPure_postDec (name : String) : arithPure (.postDec name) = false := rfl

/-- Literals and variable reads are pure. -/
theorem arithPure_lit (n : Int) : arithPure (.lit n) = true := rfl

theorem arithPure_var (name : String) : arithPure (.var name) = true := rfl

/-- A compound expression is pure exactly when all of its parts are. -/
theorem arithPure_add (l r : Arith) :
    arithPure (.add l r) = (arithPure l && arithPure r) := rfl

/-- A literal index reads as its value, regardless of spelling. -/
theorem subscriptIndex_lit {env : Env} {bs : List UInt8} {src : String} {v : Int}
    (hdec : String.fromUTF8? (List.toByteArray bs) = some src)
    (hparse : parseArith src = some (.lit v)) :
    subscriptIndexOfBytes env bs = some (wrap64 v) := by
  simp [subscriptIndexOfBytes, arithPure, hdec, hparse, evalArithDefault, evalArith, wrap64]

/-- A negated literal index reads as its negation. -/
theorem subscriptIndex_negLit {env : Env} {bs : List UInt8} {src : String} {v : Int}
    (hdec : String.fromUTF8? (List.toByteArray bs) = some src)
    (hparse : parseArith src = some (.neg (.lit v))) :
    subscriptIndexOfBytes env bs = some (wrap64 (-v)) := by
  have hev : evalArithDefault env (.neg (.lit v)) = some (wrap64 (-v), env) := by
    unfold evalArithDefault
    rw [show defaultFuel = 999 + 1 from rfl, evalArith_neg (evalArith_lit 999 env v)]
    congr 2
    apply wrap64_eq_of_emod
    have h : wrap64 v % 18446744073709551616 = v % 18446744073709551616 := wrap64_emod v
    omega
  simp [subscriptIndexOfBytes, arithPure, hdec, hparse, hev]

/-- An assigning index is impure and rejects the word. -/
theorem subscriptIndex_assign_none {env : Env} {bs : List UInt8} {src : String}
    {name : String} {e : Arith}
    (hdec : String.fromUTF8? (List.toByteArray bs) = some src)
    (hparse : parseArith src = some (.assign name e)) :
    subscriptIndexOfBytes env bs = none := by
  simp [subscriptIndexOfBytes, arithPure, hdec, hparse]

/-- A division by zero in the index rejects the word. -/
theorem subscriptIndex_divZero_none {env : Env} {bs : List UInt8} {src : String}
    {l r : Arith} {a b : Int}
    (hdec : String.fromUTF8? (List.toByteArray bs) = some src)
    (hparse : parseArith src = some (.div l r))
    (hl : evalArith 999 env l = some (a, env)) (hr : evalArith 999 env r = some (0, env)) :
    subscriptIndexOfBytes env bs = none := by
  have hev : evalArithDefault env (.div l r) = none := by
    unfold evalArithDefault
    rw [show defaultFuel = 999 + 1 from rfl, evalArith_div_zero hl hr]
  simp [subscriptIndexOfBytes, arithPure, hdec, hparse, hev]

/-- Index `0` selects the variable's value. -/
theorem subscriptIndexValue_zero {env : Env} {n : String}
    (hparse : parseArith "0" = some (.lit 0)) :
    subscriptIndexValue env [48] n.toUTF8 = some (Env.lookup env n) := by
  have hdec : String.fromUTF8? (List.toByteArray [48]) = some "0" := rfl
  have hidx : subscriptIndexOfBytes env [48] = some 0 :=
    subscriptIndex_lit hdec hparse
  simp [subscriptIndexValue, fromUTF8?_toByteArray, hidx]

/-- Index `-1` counts from the end and selects the same scalar value. -/
theorem subscriptIndexValue_negOne {env : Env} {n : String}
    (hparse : parseArith "-1" = some (.neg (.lit 1))) :
    subscriptIndexValue env [45, 49] n.toUTF8 = some (Env.lookup env n) := by
  have hdec : String.fromUTF8? (List.toByteArray [45, 49]) = some "-1" := rfl
  have hidx : subscriptIndexOfBytes env [45, 49] = some (-1) :=
    subscriptIndex_negLit hdec hparse
  simp [subscriptIndexValue, fromUTF8?_toByteArray, hidx]

/-- Every other index selects nothing, reported as unset. -/
theorem subscriptIndexValue_other {env : Env} {n : String}
    (hparse : parseArith "1" = some (.lit 1)) :
    subscriptIndexValue env [49] n.toUTF8 = some none := by
  have hdec : String.fromUTF8? (List.toByteArray [49]) = some "1" := rfl
  have hidx : subscriptIndexOfBytes env [49] = some 1 :=
    subscriptIndex_lit hdec hparse
  simp [subscriptIndexValue, fromUTF8?_toByteArray, hidx]

/-- An empty index expands to `0`, as in Bash. -/
theorem subscriptIndexValue_empty {env : Env} {n : String}
    (hparse : parseArith "" = some (.lit 0)) :
    subscriptIndexValue env [] n.toUTF8 = some (Env.lookup env n) := by
  have hdec : String.fromUTF8? (List.toByteArray []) = some "" := rfl
  have hidx : subscriptIndexOfBytes env [] = some 0 :=
    subscriptIndex_lit hdec hparse
  simp [subscriptIndexValue, fromUTF8?_toByteArray, hidx]

/-- Octal indices evaluate as arithmetic: `010` is `8`, which selects
nothing on a scalar. -/
theorem subscriptIndexValue_octal {env : Env} {n : String}
    (hparse : parseArith "010" = some (.lit 8)) :
    subscriptIndexValue env [48, 49, 48] n.toUTF8 = some none := by
  have hdec : String.fromUTF8? (List.toByteArray [48, 49, 48]) = some "010" := rfl
  have hidx : subscriptIndexOfBytes env [48, 49, 48] = some 8 :=
    subscriptIndex_lit hdec hparse
  simp [subscriptIndexValue, fromUTF8?_toByteArray, hidx]

/-- An assigning index is impure and rejects the word. -/
theorem subscriptIndexValue_assign_none {env : Env} {n : String}
    (hparse : parseArith "x=1" = some (.assign "x" (.lit 1))) :
    subscriptIndexValue env [120, 61, 49] n.toUTF8 = none := by
  have hdec : String.fromUTF8? (List.toByteArray [120, 61, 49]) = some "x=1" := rfl
  have hidx : subscriptIndexOfBytes env [120, 61, 49] = none :=
    subscriptIndex_assign_none hdec hparse
  simp [subscriptIndexValue, fromUTF8?_toByteArray, hidx]

/-- A division by zero in the index rejects the word. -/
theorem subscriptIndexValue_divZero_none {env : Env} {n : String}
    (hparse : parseArith "1/0" = some (.div (.lit 1) (.lit 0))) :
    subscriptIndexValue env [49, 47, 48] n.toUTF8 = none := by
  have hdec : String.fromUTF8? (List.toByteArray [49, 47, 48]) = some "1/0" := rfl
  have hidx : subscriptIndexOfBytes env [49, 47, 48] = none :=
    subscriptIndex_divZero_none (b := 0) hdec hparse (evalArith_lit 999 env 1) (evalArith_lit 999 env 0)
  simp [subscriptIndexValue, fromUTF8?_toByteArray, hidx]

/-- An unsubscripted named variable looks up as before. -/
theorem paramValue_unsubscripted {env : Env} {n : String} :
    paramValue (.variable n.toUTF8 none) env = some (Env.lookup env n) := by
  simp [paramValue, paramLookup, paramName?, fromUTF8?_toByteArray]

/-- A positional parameter has no value. -/
theorem paramValue_positional (env : Env) (i : Nat) :
    paramValue (.positional i) env = none := by
  simp [paramValue, paramLookup, paramName?]

/-- An all-elements subscript is not a scalar subscript. -/
theorem paramValue_all_none {env : Env} {n : String} :
    paramValue (.variable n.toUTF8 (some (.all .at))) env = none := by
  simp [paramValue, paramLookup, paramName?, fromUTF8?_toByteArray]

end BashLean.Semantics
