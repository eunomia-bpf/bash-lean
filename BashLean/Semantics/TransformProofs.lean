import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Transform proofs for `@K` / `@k`

Proofs that the `${NAME@K}` and `${NAME@k}` transforms quote a set
ASCII value exactly as `${NAME@Q}` does, through the shared
bytewise `quoteBytes` helper in `BashLean.Semantics.TransformQuoting`.
-/

namespace BashLean.Semantics

/-- `@K` quotes a set ASCII value exactly as `@Q` does. -/
theorem expandTransform_quotedPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toByteArray none) .quotedPairs =
      some (quoteBytes v.toByteArray.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

/-- `@k` quotes a set ASCII value exactly as `@Q` does. -/
theorem expandTransform_splitPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toByteArray none) .splitPairs =
      some (quoteBytes v.toByteArray.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

/-- The `@K` / `@k` quoting agrees with the `@Q` quoting on set ASCII
values, which is the reason the two transforms share `quoteBytes`. -/
theorem expandTransform_K_eq_Q {env : Env} {n v : String} {t : Transform}
    (ht : t = .quotedPairs ∨ t = .splitPairs)
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toByteArray none) t =
      expandTransform env (.variable n.toByteArray none) .quoted := by
  rcases ht with rfl | rfl <;> simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

end BashLean.Semantics
