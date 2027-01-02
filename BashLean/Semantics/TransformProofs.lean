import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Transform quoting proofs

Proofs for the `${NAME@K}` and `${NAME@k}` transforms in
`BashLean.Semantics.StaticWord`, split from `StaticWordProofs` at the
module boundary so that file stays under the per-file line cap.
-/

namespace BashLean.Semantics

/-- `@K` and `@k` quote a scalar exactly as `@Q` does: all three share
the `quoteBytes` branch of `expandTransform`, so on a set ASCII value
each agrees with `@Q` byte for byte. -/
theorem expandTransform_quotedPairs_eq_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs =
      expandTransform env (.variable n.toUTF8 none) .quoted := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

theorem expandTransform_splitPairs_eq_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .splitPairs =
      expandTransform env (.variable n.toUTF8 none) .quoted := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

theorem expandTransform_quotedPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs =
      some (quoteBytes v.toUTF8.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

theorem expandTransform_splitPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .splitPairs =
      some (quoteBytes v.toUTF8.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]
