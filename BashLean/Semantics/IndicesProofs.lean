import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Scalar index expansion theorems

Proofs for `${!name[@]}` and `${!name[*]}` (`expandIndices`) over
the environment lookup in `BashLean.Semantics.StaticWord`, kept
here so that module stays under the line cap.
-/

namespace BashLean.Semantics

/-- A set scalar has the single index `0` under `@` and `*`. -/
theorem expandIndices_set (env : Env) (n v : String) (h : Env.lookup env n = some v)
    (hname : isVarName n = true) :
    expandIndices env n.toUTF8 .at = some [48] ∧ expandIndices env n.toUTF8 .star = some [48] := by
  unfold expandIndices
  rw [show n.toUTF8 = n.toByteArray from rfl, fromUTF8?_toByteArray n]
  simp [h, hname]

/-- A set-but-empty scalar still has the single index `0`. -/
theorem expandIndices_empty (env : Env) (n : String) (h : Env.lookup env n = some "")
    (hname : isVarName n = true) :
    expandIndices env n.toUTF8 .at = some [48] := by
  exact (expandIndices_set env n "" h hname).1

/-- An unset variable has no indices. -/
theorem expandIndices_unset (env : Env) (n : String) (h : Env.lookup env n = none)
    (hname : isVarName n = true) :
    expandIndices env n.toUTF8 .at = some [] ∧ expandIndices env n.toUTF8 .star = some [] := by
  unfold expandIndices
  rw [show n.toUTF8 = n.toByteArray from rfl, fromUTF8?_toByteArray n]
  simp [h, hname]

/-- A name starting with a digit is a bad substitution. -/
theorem expandIndices_digit_name (env : Env) :
    expandIndices env "1X".toUTF8 .at = none := by
  unfold expandIndices
  rw [show "1X".toUTF8 = "1X".toByteArray from rfl, fromUTF8?_toByteArray "1X"]
  simp [isVarName]

/-- A name that is not valid UTF-8 rejects. -/
theorem expandIndices_invalid_utf8 (env : Env) :
    expandIndices env (ByteArray.mk #[255]) .at = none := by
  unfold expandIndices
  have hbad : (ByteArray.mk #[255]).IsValidUTF8 = false := by decide
  simp [String.fromUTF8?, hbad]

end BashLean.Semantics
