import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.CaseConversion
import BashLean.Semantics.TransformQuoting

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Transform quoting proofs

Proofs that the `${NAME@Q}`, `${NAME@K}` and `${NAME@k}` transforms
quote a set value with the shared `quoteBytesUtf8` helper
in `BashLean.Semantics.TransformQuoting`: for a scalar, GNU Bash 5.2
prints `@K` and `@k` exactly as `@Q` does.
-/

namespace BashLean.Semantics

/-- `@Q` quotes a set value with the shared `quoteBytesUtf8` helper. -/
theorem expandTransform_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .quoted =
      some (quoteBytesUtf8 v.toByteArray.toList) := by
  simp [expandTransform, lookupVar, scalarNameAndIndex?, fromUTF8?_toByteArray, hv]

/-- `@K` quotes a set value exactly as `@Q` does, reusing the
shared `quoteBytesUtf8` helper. -/
theorem expandTransform_quotedPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs =
      some (quoteBytesUtf8 v.toByteArray.toList) := by
  simp [expandTransform, lookupVar, scalarNameAndIndex?, fromUTF8?_toByteArray, hv]

/-- `@k` quotes a set value exactly as `@Q` does, reusing the
shared `quoteBytesUtf8` helper. -/
theorem expandTransform_splitPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .splitPairs =
      some (quoteBytesUtf8 v.toByteArray.toList) := by
  simp [expandTransform, lookupVar, scalarNameAndIndex?, fromUTF8?_toByteArray, hv]

/-- The `@K` quoting agrees with the `@Q` quoting on set values,
since both dispatch to the same `quoteBytesUtf8` call. -/
theorem expandTransform_quotedPairs_eq_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs =
      expandTransform env (.variable n.toUTF8 none) .quoted := by
  rw [expandTransform_quotedPairs hv, expandTransform_quoted hv]

/-- The `@k` quoting agrees with the `@Q` quoting on set values,
since both dispatch to the same `quoteBytesUtf8` call. -/
theorem expandTransform_splitPairs_eq_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .splitPairs =
      expandTransform env (.variable n.toUTF8 none) .quoted := by
  rw [expandTransform_splitPairs hv, expandTransform_quoted hv]

/-- A multibyte value with no control bytes quotes as a single-quoted
string printing its bytes unchanged. -/
theorem quoteBytesUtf8_latin1 (v : List UInt8) (hv : v ≠ [39]) (h : allPlainQuote v = true) :
    quoteBytesUtf8 v = plainQuoted v := by
  simp [quoteBytesUtf8, hv, h]

/-- `é` (`[195, 169]`) is accepted by `transformCaseOk` and `@U`
uppercases it through the Latin-1 pair map. -/
theorem transformCaseOk_latin1 :
    transformCaseOk [195, 169] = true ∧
    applyCase true true none [195, 169] = [195, 137] := by
  constructor <;> rfl

/-- A Greek letter (`α`, `[206, 177]`) rejects `transformCaseOk`:
its uppercase is a different three-byte form the bytewise maps
cannot show. -/
theorem transformCaseOk_greek_false : transformCaseOk [206, 177] = false := rfl

/-- A three-byte character (`€`, `[226, 130, 172]`) is accepted by
`transformCaseOk` and the case maps leave it unchanged. -/
theorem transformCaseOk_euro :
    transformCaseOk [226, 130, 172] = true ∧
    applyCase true true none [226, 130, 172] = [226, 130, 172] := by
  constructor <;> rfl

end BashLean.Semantics
