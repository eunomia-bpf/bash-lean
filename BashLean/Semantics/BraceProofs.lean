import BashLean.Semantics.StaticWord
import BashLean.Semantics.StaticWordProofs

/-!
# Brace expansion proofs

Proofs for the sequence generation and the word-list expansion in
`BashLean.Semantics.Brace`: endpoints and steps are read as decimal
integers or single letters, the step's sign is ignored and a zero
step is one, and the generated list walks from the first endpoint
toward the second without passing it.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Digit spellings read back as themselves. -/
theorem intDigits_of_digits (digits : String) (h : digits.toList.all Char.isDigit)
    (h0 : digits.toList ≠ []) :
    intDigits digits = some digits := by
  obtain ⟨c, rest, hcl⟩ := List.exists_cons_of_ne_nil h0
  have h' : (c :: rest).all Char.isDigit = true := by rwa [← hcl]
  have hc : c ≠ '+' ∧ c ≠ '-' := by
    constructor <;> intro heq <;> rw [heq] at h' <;> simp at h'
  have heq : digits = String.ofList (c :: rest) := by
    have := String.ofList_toList (s := digits); rw [hcl] at this; exact this.symm
  rw [heq]; unfold intDigits; simp only [String.toList_ofList]
  rw [if_neg (by simp [hc.1, hc.2]), if_pos (by simp [h'])]

/-- Positive digit spellings read as their digit value. -/
theorem intValue?_positive (digits : String) (h : digits.toList.all Char.isDigit)
    (h0 : digits.toList ≠ []) :
    intValue? digits = some
      ((digits.toList.foldl (fun acc d => acc * 10 + (d.toNat - 48 : Nat)) 0 : Nat) : Int) := by
  have hdig : intDigits digits = some digits := intDigits_of_digits digits h h0
  have hhead : (digits.toList.head? == some '-') = false := by
    obtain ⟨c, rest, hcl⟩ := List.exists_cons_of_ne_nil h0
    have h' : (c :: rest).all Char.isDigit = true := by rwa [← hcl]
    rw [hcl]
    simp only [List.head?_cons]
    have : c ≠ '-' := by intro hh; rw [hh] at h'; simp at h'
    simp [this]
  unfold intValue?
  rw [hdig]
  simp [hhead]

/-- Negative spellings read as the negated digit value. -/
theorem intValue?_negative (digits : String) (h : digits.toList.all Char.isDigit)
    (h0 : digits.toList ≠ []) :
    intValue? ("-" ++ digits) = some
      (-((digits.toList.foldl (fun acc d => acc * 10 + (d.toNat - 48 : Nat)) 0 : Nat) : Int)) := by
  have htoList : ("-" ++ digits).toList = '-' :: digits.toList := by
    rw [String.toList_append]; simp
  have hdig : intDigits ("-" ++ digits) = some digits := by
    obtain ⟨c, rest, hcl⟩ := List.exists_cons_of_ne_nil h0
    have heq : "-" ++ digits = String.ofList ('-' :: c :: rest) := by
      have := String.ofList_toList (s := "-" ++ digits); rw [htoList, hcl] at this; exact this.symm
    rw [heq]
    unfold intDigits
    simp only [String.toList_ofList]
    rw [if_pos (by simp), if_neg (by
        have h' : (c :: rest).all Char.isDigit = true := by rwa [← hcl]
        simp [h'])]
    congr 1
    have := String.ofList_toList (s := digits); rw [hcl] at this; exact this
  unfold intValue?
  rw [hdig, htoList]
  simp

/-- A single-letter endpoint reads as that letter. -/
theorem singleLetter?_of_char (c : Char) (h : c.isAlpha = true) :
    singleLetter? (String.ofList [c]) = some c := by
  simp [singleLetter?, h]

/-- A multi-character spelling is not a letter endpoint. -/
theorem singleLetter?_of_length (s : String) (h : s.length ≠ 1) :
    singleLetter? s = none := by
  cases h' : s.toList with
  | nil => simp [singleLetter?, h']
  | cons c rest =>
    cases rest with
    | nil =>
      have hlen : s.length = 1 := by
        have := String.length_toList (s := s)
        rw [h'] at this
        simp at this
        exact this.symm
      exact absurd hlen h
    | cons d rest' => simp [singleLetter?, h']

/-- A zero step is one, and a negative step loses its sign. -/
theorem stepValue?_zero : stepValue? (some "0".toUTF8) = some 1 := by
  decide

theorem stepValue?_negative : stepValue? (some "-2".toUTF8) = some 2 := by
  decide

/-- A single-element integer sequence is that element, rendered at
the given width. -/
theorem intSequenceAux_self (width fuel : Nat) (step : Nat) (h : fuel ≠ 0) (n : Int) :
    intSequenceAux width fuel step n n = some [renderInt width n] := by
  unfold intSequenceAux
  rw [if_neg (by omega), if_pos rfl]

/-- A single-element letter sequence is that letter. -/
theorem letterSequenceAux_self (fuel step : Nat) (h : fuel ≠ 0) (c : Char) :
    letterSequenceAux fuel step c c = some [String.ofList [c]] := by
  unfold letterSequenceAux
  rw [if_neg (by omega), if_pos rfl]

/-- A step past the stop yields only the start. -/
theorem intSequenceAux_past_stop (width fuel step : Nat) (h : fuel ≠ 0)
    (start stop : Int) (hgt : start + (step : Int) > stop) (hlt : start < stop) :
    intSequenceAux width fuel step start stop = some [renderInt width start] := by
  unfold intSequenceAux
  rw [if_neg (by omega), if_neg (by omega), if_pos hlt, if_pos hgt]

/-- A descending step past the stop yields only the start. -/
theorem intSequenceAux_past_stop_desc (width fuel step : Nat) (h : fuel ≠ 0)
    (start stop : Int) (hlt : start - (step : Int) < stop) (hge : ¬ start < stop) :
    intSequenceAux width fuel step start stop = some [renderInt width start] := by
  unfold intSequenceAux
  rw [if_neg (by omega)]
  by_cases hne : start = stop
  · rw [if_pos hne]
  · rw [if_neg hne, if_neg hge, if_pos hlt]

/-- The literal part expands to its own bytes, so a literal-only
word list expands to the single concatenation. -/
theorem expandWordList?_literal (b : ByteArray) :
    expandWordList? (fun p => match p with | .literal b => some b.toList | _ => none)
      [.literal b] = some [b.toList] := by
  simp [expandWordList?, bracePartWords?]

mutual
/-- Whether a part contains no brace expansion at any depth. -/
def braceFree : WordPart → Bool
  | .alternatives _ _ _ => false
  | .sequence _ _ _ => false
  | .doubleQuoted ps => braceFreeList ps
  | .localized ps => braceFreeList ps
  | _ => true

def braceFreeList : List WordPart → Bool
  | [] => true
  | p :: ps => braceFree p && braceFreeList ps
end

/-- A brace-free part contributes exactly its single expansion. -/
theorem bracePartWords?_of_braceFree (env : Env) (p : WordPart) (v : List UInt8)
    (hp : expandPart env p = some v) (hf : braceFree p = true) :
    bracePartWords? (expandPart env) p = some [v] := by
  cases p with
  | alternatives a b rest => simp [braceFree] at hf
  | sequence a b step => simp [braceFree] at hf
  | _ => simp [bracePartWords?, hp]

/-- For a brace-free word, the word-list expansion agrees with the
sequential expansion: no part generates several words. -/
theorem staticWord?_of_expandParts (env : Env) (ps : List WordPart) (v : List UInt8)
    (h : expandParts env ps = some v) (hf : ps.all braceFree = true) :
    staticWord? env ⟨⟨0, 0⟩, ps⟩ = some v := by
  induction ps generalizing v with
  | nil =>
    have hnil : expandParts env ([] : List WordPart) = some [] := expandParts_nil env
    rw [hnil] at h
    injection h with hve
    subst hve
    simp [staticWord?, expandWordList?]
  | cons p ps ih =>
    have hpf : braceFree p = true := by
      simp only [List.all_cons, Bool.and_eq_true] at hf; exact hf.1
    have hrs : ps.all braceFree = true := by
      simp only [List.all_cons, Bool.and_eq_true] at hf; exact hf.2
    cases hpe : expandPart env p with
    | none => simp [expandParts, hpe] at h
    | some b =>
      cases hrest : expandParts env ps with
      | none => simp [expandParts, hpe, hrest] at h
      | some r =>
        have hb : bracePartWords? (expandPart env) p = some [b] :=
          bracePartWords?_of_braceFree env p b hpe hpf
        have hlist : expandWordList? (expandPart env) ps = some [r] := by
          have hih := ih r hrest hrs
          unfold staticWord? at hih
          cases hlp : expandWordList? (expandPart env) ps with
          | none => simp [hlp] at hih
          | some ws =>
            cases ws with
            | nil => simp [hlp] at hih
            | cons w restw =>
              cases restw with
              | nil =>
                rw [hlp] at hih
                injection hih with hwr
                rw [hwr]
              | cons w2 restw2 => rw [hlp] at hih; exact absurd hih (by simp)
        have hjoin : expandParts env (p :: ps) = some (b ++ r) := by
          simp [expandParts, hpe, hrest]
        rw [hjoin] at h
        injection h with hve
        unfold staticWord?
        rw [expandWordList?_cons_of_single _ _ hb _ hlist]
        simp only [List.map_cons, List.map_nil]
        rw [hve]

end BashLean.Semantics
