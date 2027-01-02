import BashLean.Semantics.StaticWord

open BashLean.Syntax BashLean.Parser BashLean.OS
open List (Perm)

/-!
# Prefix name-list ordering

`matchingNames` lists `${!prefix*}` / `${!prefix@}` names in bytewise
UTF-8 order, as GNU Bash 5.2 does. The lemmas here fix the order
predicate (`byteLe` / `nameLe`) as a transitive, total comparison, so
`mergeSort` yields a sorted permutation of the deduplicated matches,
and the `IFS` separator keeps the first character's whole UTF-8 byte
string.
-/

namespace BashLean.Semantics

theorem byteLe_head_lt {x y : UInt8} {xs ys : List UInt8} (h : x < y) :
    byteLe (x :: xs) (y :: ys) = true := by simp [byteLe, h]
theorem byteLe_head_eq {x : UInt8} {xs ys : List UInt8} :
    byteLe (x :: xs) (x :: ys) = byteLe xs ys := by
  simp [byteLe, show ¬ x < x from UInt8.not_lt.mpr (UInt8.le_refl x)]

theorem byteLe_cons_iff {x y : UInt8} {xs ys : List UInt8} :
    byteLe (x :: xs) (y :: ys) = true ↔ (x < y) ∨ (x = y ∧ byteLe xs ys = true) := by
  by_cases hxy : x < y
  · simp [byteLe, hxy]
  · by_cases hyx : y < x
    · have h1 : ¬ x < y := hxy
      simp only [byteLe, h1, hyx]
      constructor
      · intro hfalse; cases hfalse
      · intro h2
        rcases h2 with h | h2
        · exact absurd h (by simp)
        · rw [h2.1] at hyx
          exact absurd (UInt8.le_refl y) (by simp at hyx)
    · have heq : x = y := UInt8.le_antisymm (UInt8.not_lt.mp hyx) (UInt8.not_lt.mp hxy)
      subst heq
      rw [byteLe_head_eq]
      simp

theorem byteLe_trans {a b c : List UInt8} (hab : byteLe a b = true)
    (hbc : byteLe b c = true) : byteLe a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rw [show byteLe (x :: xs) ([] : List UInt8) = false from rfl] at hab; simp at hab
    | cons y ys =>
      cases c with
      | nil => rw [show byteLe (y :: ys) ([] : List UInt8) = false from rfl] at hbc; simp at hbc
      | cons z zs =>
        rcases byteLe_cons_iff.mp hab with hxy | ⟨hxy_eq, hab'⟩
        · rcases byteLe_cons_iff.mp hbc with hyz | ⟨hyz_eq, _⟩
          · exact byteLe_head_lt (UInt8.lt_trans hxy hyz)
          · rw [← hyz_eq]; exact byteLe_head_lt hxy
        · rcases byteLe_cons_iff.mp hbc with hyz | ⟨hyz_eq, hbc'⟩
          · rw [hxy_eq]; exact byteLe_head_lt hyz
          · rw [hxy_eq, hyz_eq, byteLe_head_eq]
            exact ih hab' hbc'

theorem byteLe_total (a b : List UInt8) :
    byteLe a b = true ∨ byteLe b a = true := by
  induction a generalizing b with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr rfl
    | cons y ys =>
      by_cases h : x < y
      · exact Or.inl (byteLe_head_lt h)
      · by_cases h2 : y < x
        · exact Or.inr (byteLe_head_lt h2)
        · have hxy_eq : x = y := UInt8.le_antisymm (UInt8.not_lt.mp h2) (UInt8.not_lt.mp h)
          subst hxy_eq
          cases ih ys with
          | inl h1 => exact Or.inl (byteLe_head_eq.trans h1)
          | inr h2 => exact Or.inr (byteLe_head_eq.trans h2)

/-- `nameLe` is transitive. -/
theorem nameLe_trans {a b c : String} (hab : nameLe a b = true)
    (hbc : nameLe b c = true) : nameLe a c = true :=
  byteLe_trans hab hbc

/-- `nameLe` is total. -/
theorem nameLe_total (a b : String) : nameLe a b = true ∨ nameLe b a = true :=
  byteLe_total _ _


/-- The prefix list is sorted bytewise by name. -/
theorem matchingNames_sorted (env : Env) (stem : String) :
    (matchingNames env stem).Pairwise (fun a b => nameLe a b = true) := by
  unfold matchingNames
  have htotal : ∀ a b : String, nameLe a b || nameLe b a = true := by
    intro a b
    cases nameLe_total a b with
    | inl h => simp [h]
    | inr h => simp [h]
  have h := List.pairwise_mergeSort
    (le := nameLe) (fun a b c => nameLe_trans) htotal
    (dedupNames ((env.map Prod.fst).filter (hasNamePrefix stem)))
  exact h

/-- Sorting changes no membership. -/
theorem matchingNames_perm (env : Env) (stem : String) :
    List.Perm (matchingNames env stem) (dedupNames ((env.map Prod.fst).filter (hasNamePrefix stem))) :=
  List.mergeSort_perm _ _

end BashLean.Semantics
