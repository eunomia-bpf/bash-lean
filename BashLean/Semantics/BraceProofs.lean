import BashLean.Semantics.StaticWord
import BashLean.Semantics.Brace
import BashLean.Semantics.StaticWordProofs

/-!
# Brace expansion proofs

Bridge lemmas between the single-word expander and the word-list
layer in `BashLean.Semantics.Brace`: on brace-free parts the list
layer collapses to the single-word expansion, and a brace part that
expands to exactly one word agrees with the word-list expansion.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Whether a part is a brace-expansion part. -/
def isBracePart : WordPart → Bool
  | .alternatives _ _ _ => true
  | .sequence _ _ _ => true
  | _ => false

/-- A non-brace part contributes its single-word expansion, or
fails, in the word-list layer. -/
theorem expandPartWords_of_notBrace {single : WordPart → Option (List UInt8)}
    {words : List WordPart → Option (List (List UInt8))} {p : WordPart}
    (h : isBracePart p = false) :
    expandPartWords single words p =
      match single p with
      | none => none
      | some bs => some [bs] := by
  unfold expandPartWords
  split
  · simp [isBracePart] at h
  · simp [isBracePart] at h
  · rfl

/-- The word-list layer on the empty part list is one empty word. -/
theorem expandPartsWords_nil (single : WordPart → Option (List UInt8))
    (parts : List WordPart → Option (List UInt8)) :
    expandPartsWords single parts [] = some [[]] := rfl

/-- One unfolding step of the fuel-bounded worker on a non-empty
list with positive fuel. -/
theorem expandPartsWordsAux_cons {single : WordPart → Option (List UInt8)}
    {parts : List WordPart → Option (List UInt8)} {fuel : Nat} {p : WordPart}
    {ps : List WordPart} :
    expandPartsWordsAux single parts (fuel + 1) (p :: ps) =
      match expandPartWords single (expandPartsWordsAux single parts fuel) p,
        expandPartsWordsAux single parts fuel ps with
      | some xs, some rest =>
          if xs.isEmpty || rest.isEmpty then none
          else some (xs.flatMap fun x => rest.map fun r => x ++ r)
      | _, _ => none := rfl

/-- The worker on the empty list is one empty word, at any fuel. -/
theorem expandPartsWordsAux_nil {single : WordPart → Option (List UInt8)}
    {parts : List WordPart → Option (List UInt8)} {fuel : Nat} :
    expandPartsWordsAux single parts fuel [] = some [[]] := by
  cases fuel <;> rfl

/-- Every part contributes at least one unit to `listMeasure`. -/
theorem partMeasure_pos (p : WordPart) : 1 ≤ partMeasure p := by
  cases p <;> simp only [partMeasure] <;> omega

/-- With enough fuel, the auxiliary word-list expansion of a
brace-free part list collapses to the single-word expansion. -/
theorem expandPartsWordsAux_eq_singleton {env : Env} {ps : List WordPart}
    {fuel : Nat} (hf : listMeasure ps + 1 ≤ fuel)
    (h : ∀ p ∈ ps, isBracePart p = false) :
    expandPartsWordsAux (fun p => expandPart env p)
        (fun ps => expandParts env ps) fuel ps =
      match expandParts env ps with
      | some bs => some [bs]
      | none => none := by
  induction ps generalizing fuel with
  | nil => unfold expandPartsWordsAux expandParts; rfl
  | cons p ps ih =>
      have hp : isBracePart p = false := h p (by simp)
      have hps : ∀ q ∈ ps, isBracePart q = false := fun q hq => h q (by simp [hq])
      have hmeas : listMeasure (p :: ps) = partMeasure p + listMeasure ps := by
        simp [listMeasure]
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hfuel' : listMeasure ps + 1 ≤ fuel := by
            have := partMeasure_pos p
            omega
          have ih' := ih hfuel' hps
          unfold expandPartsWordsAux
          simp only [expandPartWords_of_notBrace hp, ih']
          cases h1 : expandPart env p <;> cases h2 : expandParts env ps <;>
            simp only [expandParts, h1, h2, List.isEmpty_cons, Bool.false_or,
              List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, ite_false] <;> rfl

-- A brace-free part list never triggers the bare-parameter-before-
-- brace guard: there is no brace part for a name to run into.
theorem listBareBeforeBrace_of_brace_free {moreAfter : Bool} {ps : List WordPart}
    (h : ∀ p ∈ ps, isBracePart p = false) :
    listBareBeforeBrace moreAfter ps = false := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : isBracePart p = false := h p (by simp)
    have hps : ∀ q ∈ ps, isBracePart q = false := fun q hq => h q (by simp [hq])
    have hrest : ps.any isBracePartB = false := by
      rw [List.any_eq_false]
      intro q hq ht
      have hqbrace : isBracePartB q = false := by
        cases q with
        | alternatives a b rs => have hh := hps _ hq; simp [isBracePart] at hh
        | sequence a b c => have hh := hps _ hq; simp [isBracePart] at hh
        | _ => rfl
      rw [hqbrace] at ht
      simp at ht
    unfold listBareBeforeBrace
    rw [hrest]
    simp only [Bool.and_false, Bool.false_or]
    cases p with
    | alternatives a b rs =>
      simp [isBracePart] at hp
    | sequence =>
      simp [isBracePart] at hp
    | _ => exact ih hps

theorem bareBeforeBrace_of_brace_free {ps : List WordPart}
    (h : ∀ p ∈ ps, isBracePart p = false) :
    bareBeforeBrace ps = false :=
  listBareBeforeBrace_of_brace_free h

/-- A brace-free part list expands through the word-list layer to a
single word exactly when the single-word expander expands it. -/
theorem expandPartsWords_eq_singleton {env : Env} {ps : List WordPart}
    (h : ∀ p ∈ ps, isBracePart p = false) :
    expandPartsWords (fun p => expandPart env p) (fun ps => expandParts env ps) ps =
      match expandParts env ps with
      | some bs => some [bs]
      | none => none := by
  unfold expandPartsWords
  simp only [bareBeforeBrace_of_brace_free h, Bool.false_eq_true, if_false]
  exact expandPartsWordsAux_eq_singleton (Nat.le_refl _) h

/-- A successful single-word expansion rules out a brace part:
`expandPart` rejects brace parts, which the word-list layer owns. -/
theorem isBracePart_false_of_expandPart_some {env : Env} {p : WordPart}
    {v : List UInt8} (h : expandPart env p = some v) : isBracePart p = false := by
  cases p <;> simp [isBracePart, expandPart] at h ⊢

/-- A successful part-list expansion rules out brace parts
throughout the list. -/
theorem isBracePart_false_of_expandParts_some {env : Env} {ps : List WordPart}
    (h : ∃ bs, expandParts env ps = some bs) :
    ∀ p ∈ ps, isBracePart p = false := by
  induction ps with
  | nil => intro p hp; simp at hp
  | cons p ps ih =>
      obtain ⟨bs, hbs⟩ := h
      simp only [expandParts] at hbs
      cases h1 : expandPart env p with
      | none => simp [h1] at hbs
      | some v =>
          cases h2 : expandParts env ps with
          | none => simp [h1, h2] at hbs
          | some rest =>
              intro q hq
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hq
              · exact isBracePart_false_of_expandPart_some h1
              · exact ih ⟨rest, h2⟩ q hq

/-- A word whose part list is brace-free expands through `staticWord?`
exactly as through `expandParts`. -/
theorem staticWord?_of_expandParts {env : Env} {ps : List WordPart}
    (h : ∀ p ∈ ps, isBracePart p = false) :
    staticWord? env ⟨⟨0, 0⟩, ps⟩ = expandParts env ps := by
  unfold staticWord? staticWords?
  rw [expandPartsWords_eq_singleton h]
  cases expandParts env ps with
  | some bs => rfl
  | none => rfl

/-- With enough fuel, a successful single-word part-list expansion
yields exactly one word through the word-list layer. -/
theorem expandPartsWordsAux_eq_of_expandParts {env : Env} {ps : List WordPart}
    {bs : List UInt8} {fuel : Nat} (hf : listMeasure ps + 1 ≤ fuel)
    (h : expandParts env ps = some bs) :
    expandPartsWordsAux (fun p => expandPart env p)
        (fun ps => expandParts env ps) fuel ps = some [bs] := by
  induction ps generalizing bs fuel with
  | nil =>
      unfold expandParts at h
      cases hbs : bs with
      | nil => unfold expandPartsWordsAux; rfl
      | cons _ _ => rw [hbs] at h; simp at h
  | cons p ps ih =>
      unfold expandParts at h
      cases h1 : expandPart env p with
      | none => rw [h1] at h; simp at h
      | some v =>
          cases h2 : expandParts env ps with
          | none => rw [h1, h2] at h; simp at h
          | some rest =>
              have hv : v ++ rest = bs := by
                rw [h1, h2] at h
                exact Option.some.inj h
              have hp : isBracePart p = false :=
                isBracePart_false_of_expandPart_some h1
              cases fuel with
              | zero => omega
              | succ fuel =>
                  have hfuel' : listMeasure ps + 1 ≤ fuel := by
                    have hpos := partMeasure_pos p
                    have hmeas : listMeasure (p :: ps) = partMeasure p + listMeasure ps := by
                      simp [listMeasure]
                    omega
                  have ih' := ih (bs := rest) hfuel' h2
                  unfold expandPartsWordsAux
                  simp only [expandPartWords_of_notBrace hp, ih']
                  simp only [List.isEmpty_cons, Bool.false_or, List.flatMap_cons,
                    List.flatMap_nil, List.map_cons, List.map_nil, List.nil_append,
                    h1, List.append_nil]
                  split
                  · contradiction
                  · rw [← hv]

/-- The word-list layer yields a single word exactly when the
single-word expander succeeds: brace parts are the only source of
zero or several words. -/
theorem expandPartsWords_eq_of_expandParts {env : Env} {ps : List WordPart}
    {bs : List UInt8} (h : expandParts env ps = some bs) :
    expandPartsWords (fun p => expandPart env p) (fun ps => expandParts env ps) ps =
      some [bs] := by
  have hb : bareBeforeBrace ps = false :=
    bareBeforeBrace_of_brace_free
      (isBracePart_false_of_expandParts_some ⟨bs, h⟩)
  unfold expandPartsWords
  simp only [hb, Bool.false_eq_true, if_false]
  exact expandPartsWordsAux_eq_of_expandParts (Nat.le_refl _) h


/-- Bridge theorems for `staticWord?` that need the
brace-free side condition. -/
theorem staticWord?_cons {env : Env} {p : WordPart} {rest : List WordPart}
    {v : List UInt8} {r : List UInt8}
    (hp : expandPart env p = some v) (hr : expandParts env rest = some r) :
    staticWord? env ⟨⟨0, 0⟩, p :: rest⟩ = some (v ++ r) := by
  rw [staticWord?_of_expandParts
    (isBracePart_false_of_expandParts_some ⟨v ++ r, expandParts_cons hp hr⟩),
    expandParts_cons hp hr]

theorem staticWord?_nil (env : Env) :
    staticWord? env ⟨⟨0, 0⟩, []⟩ = some [] := by
  rw [staticWord?_of_expandParts (fun _ h => by simp at h), expandParts_nil]

/-- An unquoted literal expands to its own bytes, including when the
literal is the only part of the word. -/
theorem staticWord?_literal (env : Env) (b : ByteArray) :
    staticWord? env ⟨⟨0, 0⟩, [.literal b]⟩ = some b.toList := by
  have h : expandParts env [.literal b] = some b.toList := by
    simp [expandParts, expandPart]
  rw [staticWord?_of_expandParts (isBracePart_false_of_expandParts_some ⟨b.toList, h⟩), h]

/-- Top level: an unset variable takes the `${V:-word}` default. -/
theorem staticWord?_useDefault_unset (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = none) :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useDefault true operand))]⟩ =
      expandParts env operand := by
  rw [staticWord?_of_expandParts (fun _ h => by
    simp only [List.mem_singleton] at h
    subst h
    simp [isBracePart])]
  simp only [expandParts, expandPart, expandBraced,
    expandDefaulting_useDefault_unset h]
  cases expandParts env operand <;> simp

/-- A `${!ZZ*}` word joins the matching names with the UTF-8 bytes of the
first character of `IFS`. -/
theorem staticWord?_names_multibyte_sep :
    staticWord? [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")]
        ⟨⟨0, 0⟩, [.parameter (.names "ZZ".toUTF8 .star)]⟩ =
      some ("ZZ_A".toUTF8.toList ++ [196, 128] ++ "ZZ_B".toUTF8.toList) := by
  rw [staticWord?_of_expandParts (fun _ h => by
    simp only [List.mem_singleton] at h; subst h; simp [isBracePart])]
  simp only [expandParts, expandPart, expandNames_star_multibyte_sep, List.append_nil]

/-- Top level: a set, nonempty variable selects the `${V:+word}` alternate. -/
theorem staticWord?_useAlternate_set (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = some "x") :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useAlternate true operand))]⟩ =
      expandParts env operand := by
  rw [staticWord?_of_expandParts (fun _ h => by
    simp only [List.mem_singleton] at h
    subst h
    simp [isBracePart])]
  simp only [expandParts, expandPart, expandBraced,
    expandDefaulting_useAlternate_set h (by decide)]
  cases expandParts env operand <;> simp

end BashLean.Semantics
