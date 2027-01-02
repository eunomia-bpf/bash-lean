import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Transform quoting proofs

Proofs that the `${NAME@Q}`, `${NAME@K}` and `${NAME@k}` transforms
quote a set ASCII value with the shared bytewise `quoteBytes` helper
in `BashLean.Semantics.TransformQuoting`: for a scalar, GNU Bash 5.2
prints `@K` and `@k` exactly as `@Q` does.
-/

namespace BashLean.Semantics

/-- `@Q` quotes a set ASCII value with the shared `quoteBytes` helper. -/
theorem expandTransform_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .quoted =
      some (quoteBytes v.toByteArray.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

/-- `@K` quotes a set ASCII value exactly as `@Q` does, reusing the
shared `quoteBytes` helper. -/
theorem expandTransform_quotedPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs =
      some (quoteBytes v.toByteArray.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

/-- `@k` quotes a set ASCII value exactly as `@Q` does, reusing the
shared `quoteBytes` helper. -/
theorem expandTransform_splitPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .splitPairs =
      some (quoteBytes v.toByteArray.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

/-- The `@K` quoting agrees with the `@Q` quoting on set ASCII values,
since both dispatch to the same `quoteBytes` call. -/
theorem expandTransform_quotedPairs_eq_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs =
      expandTransform env (.variable n.toUTF8 none) .quoted := by
  rw [expandTransform_quotedPairs hv hascii, expandTransform_quoted hv hascii]

/-- The `@k` quoting agrees with the `@Q` quoting on set ASCII values,
since both dispatch to the same `quoteBytes` call. -/
theorem expandTransform_splitPairs_eq_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .splitPairs =
      expandTransform env (.variable n.toUTF8 none) .quoted := by
  rw [expandTransform_splitPairs hv hascii, expandTransform_quoted hv hascii]

end BashLean.Semantics
