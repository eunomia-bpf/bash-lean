import BashLean.Semantics.Brace

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Brace expansion proofs

Proofs for the brace-expansion fragment in `BashLean.Semantics.Brace`:
signed-decimal reading of sequence endpoints, padded rendering of
sequence values, and the single-word collapse of `staticWord?`.
The concrete expansion tables are exercised by `#guard` checks in
`tests/Redirection.lean` and by the Bash differential suite.
-/

namespace BashLean.Semantics

/-- A single digit byte reads as its decimal value. -/
theorem signedDec?_digit_5 : signedDec? [53] = some 5 := by decide

/-- A leading minus negates the digit that follows. -/
theorem signedDec?_neg_digit_5 : signedDec? [45, 53] = some (-5) := by decide

/-- A sign with no digits is not an integer. -/
theorem signedDec?_sign_only : signedDec? [45] = none := by
  decide

/-- A non-digit anywhere rejects the integer. -/
theorem signedDec?_nondigit : signedDec? [49, 120] = none := by
  decide

/-- A two-digit integer reads most significant first. -/
theorem signedDec?_two_digits : signedDec? [49, 50] = some 12 := by
  decide

/-- The magnitude of a negative value renders with a leading `-` and
zero padding to the requested width. -/
theorem paddedDec_neg_one : paddedDec 3 (-1) = [45, 48, 49] := by
  decide +kernel

theorem paddedDec_plain_ten : paddedDec 2 (10 : Int) = [49, 48] := by
  decide +kernel

/-- A one-element integer range is that value. -/
theorem intRange_self (x : Int) : intRange 1 x x = [x] := by
  have hfuel : Int.natAbs (x - x) + 1 = 1 := by simp
  unfold intRange
  rw [hfuel]
  unfold intRangeAux
  rw [if_neg (by decide : ¬ ((1 : Nat) == 0))]
  rw [if_pos (by simp : x ≤ x)]
  split <;> simp_all <;> omega

/-- The one-word collapse: a word whose brace expansion is a single
byte string expands to exactly that byte string. -/
theorem staticWord?_of_braceWords {env : Env} {parts : List WordPart}
    {v : List UInt8} (h : braceWords? env parts = some [v]) :
    staticWord? env ⟨⟨0, 0⟩, parts⟩ = some v := by
  simp only [staticWord?, h]

/-- A brace expansion of more than one word has no single-word
expansion. -/
theorem staticWord?_none_of_two {env : Env} {parts : List WordPart}
    {v w : List UInt8} (h : braceWords? env parts = some [v, w]) :
    staticWord? env ⟨⟨0, 0⟩, parts⟩ = none := by
  simp only [staticWord?, h]

end BashLean.Semantics
