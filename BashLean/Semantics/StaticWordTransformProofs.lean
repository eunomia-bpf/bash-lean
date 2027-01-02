import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Static word transform proofs

Proofs for the `${NAME@…}` transforms in `BashLean.Semantics.StaticWord`:
the pair and split quoting forms `@K` and `@k`, which delegate to the
same bytewise `quoteBytes` routine as `@Q`.
-/

namespace BashLean.Semantics

/-- `@K` and `@k` give the `@Q` quoting of the value's bytes. -/
theorem expandTransform_quotedPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs =
        some (quoteBytes v.toUTF8.toList) ∧
      expandTransform env (.variable n.toUTF8 none) .splitPairs =
        some (quoteBytes v.toUTF8.toList) := by
  constructor <;> simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

/-- An unset variable expands to empty under `@K` and `@k`, as under
every other transform. -/
theorem expandTransform_quotedPairs_unset {env : Env} {n : String}
    (h : Env.lookup env n = none) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs = some [] ∧
      expandTransform env (.variable n.toUTF8 none) .splitPairs = some [] := by
  constructor <;> simp [expandTransform, varName?, fromUTF8?_toByteArray, h]

end BashLean.Semantics
