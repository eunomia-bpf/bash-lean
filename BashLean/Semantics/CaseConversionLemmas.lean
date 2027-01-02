import BashLean.Semantics.CaseConversion

/-!
# Case-conversion lemmas

Small facts about the byte maps and the pattern matcher in
`BashLean.Semantics.CaseConversion`, kept in their own module so
that file stays under the line cap.
-/

namespace BashLean.Semantics

/-- The conversion maps fix every byte they do not convert. -/
theorem upperByte_of_not_lower (b : UInt8) (h : ¬ (97 ≤ b.toNat ∧ b.toNat ≤ 122)) :
    upperByte b = none := by simp [upperByte, h]

theorem lowerByte_of_not_upper (b : UInt8) (h : ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 90)) :
    lowerByte b = none := by simp [lowerByte, h]

theorem upperByte_ascii (b : UInt8) (h : 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    upperByte b = some (b - 32) := by simp [upperByte, h]

theorem lowerByte_ascii (b : UInt8) (h : 65 ≤ b.toNat ∧ b.toNat ≤ 90) :
    lowerByte b = some (b + 32) := by simp [lowerByte, h]

theorem upperChar_nil : upperChar [] = [] := rfl

theorem lowerChar_nil : lowerChar [] = [] := rfl

theorem toggleChar_nil : toggleChar [] = [] := rfl

/-- `upperChar` on a single ASCII letter. -/
theorem upperChar_single (b : UInt8) (h : 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    upperChar [b] = [b - 32] := by
  show [upperOr b] = [b - 32]
  congr 1
  unfold upperOr
  rw [upperByte_ascii b h]
  simp

/-- `lowerChar` on a single ASCII letter. -/
theorem lowerChar_single (b : UInt8) (h : 65 ≤ b.toNat ∧ b.toNat ≤ 90) :
    lowerChar [b] = [b + 32] := by
  show [lowerOr b] = [b + 32]
  congr 1
  unfold lowerOr
  rw [lowerByte_ascii b h]
  simp

/-- `toggleChar` on a single ASCII lowercase letter. -/
theorem toggleChar_single (b : UInt8) (h : 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    toggleChar [b] = [b - 32] := by
  show [toggleByte b] = [b - 32]
  congr 1
  unfold toggleByte
  rw [upperByte_ascii b h]
  simp

theorem toggleChar_single_upper (b : UInt8) (h : 65 ≤ b.toNat ∧ b.toNat ≤ 90) :
    toggleChar [b] = [b + 32] := by
  show [toggleByte b] = [b + 32]
  congr 1
  unfold toggleByte
  have h2 : upperByte b = none := by
    unfold upperByte
    have h97 : decide (97 ≤ b.toNat) = false := by
      rw [decide_eq_false_iff_not]
      omega
    rw [h97]
    simp
  rw [h2, lowerByte_ascii b h]
  simp

/-- A literal token matches exactly its byte. -/
theorem tokMatches_lit {b c : UInt8} : tokMatches (.lit b) c = (b == c) := rfl

/-- `star` and `question` match every byte. -/
theorem tokMatches_any (c : UInt8) : tokMatches .any c = true := rfl

theorem tokMatches_all (c : UInt8) : tokMatches .all c = true := rfl

/-- The empty pattern matches nothing. -/
theorem patternMatchesHead_nil (value : List UInt8) :
    patternMatchesHead [] value = false := by cases value <;> rfl

/-- A single literal token matches the head byte. -/
theorem patternMatchesHead_single {b c : UInt8} {rest : List UInt8} :
    patternMatchesHead [.lit b] (c :: rest) = (b == c) := by
  simp [patternMatchesHead, singleCharMatch, tokMatches]

/-- An absent pattern converts only the first character when `all` is
false: the head is converted by the one-character map and the rest
is returned unchanged. -/
theorem applyCase_none_first {upper : Bool} {b : UInt8} {bs : List UInt8} :
    applyCase upper false none (b :: bs) =
      match (if upper then upperOne else lowerOne) (b :: bs) with
      | (head, rest) => head ++ rest := by
  rw [applyCase.eq_def]
  cases upper <;> rfl

/-- An absent pattern converts every byte when `all` is true. -/
theorem applyCase_none_all {upper : Bool} {v : List UInt8} :
    applyCase upper true none v = (if upper then upperChar else lowerChar) v := by
  cases upper <;> cases v <;> rfl

/-- A present pattern that does not match the head leaves the head
unchanged and recurses when `all` is true. -/
theorem applyCase_of_not_match {upper : Bool} {toks : List GlobTok}
    {b : UInt8} {bs : List UInt8} (h : patternMatchesHead toks (b :: bs) = false) :
    applyCase upper true (some toks) (b :: bs) =
      b :: applyCase upper true (some toks) bs := by
  rw [applyCase.eq_def, applyCaseFuel.eq_4, h]
  simp only [reduceIte, Bool.false_eq_true, List.length_cons]
  rw [applyCase.eq_def]

/-- A present pattern that matches the head converts the head when
`all` is false. -/
theorem applyCase_of_match_first {upper : Bool} {toks : List GlobTok}
    {b : UInt8} {bs : List UInt8} (h : patternMatchesHead toks (b :: bs) = true) :
    applyCase upper false (some toks) (b :: bs) =
      match (if upper then upperOne else lowerOne) (b :: bs) with
      | (head, rest) => head ++ rest := by
  rw [applyCase.eq_def, applyCaseFuel.eq_4, h]
  simp only [reduceIte, if_neg (by simp : ¬ (false : Bool) = true)]


end BashLean.Semantics
