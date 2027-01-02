import BashLean.Semantics.NameList
import BashLean.Semantics.StaticWord

/-!
# Sorted prefix name lists

Proofs that `matchingNames` is a permutation of the deduplicated
prefix-filtered environment names and is ordered bytewise by `nameLe`,
as Bash 5.2 orders `${!prefix*}` and `${!prefix@}`.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- A smaller head byte makes the whole list smaller, whatever follows. -/
theorem byteLe_of_head_lt {x y : UInt8} {xs ys : List UInt8}
    (h : x.toNat < y.toNat) : byteLe (x :: xs) (y :: ys) = true := by
  simp [byteLe, h]

/-- Equal head bytes reduce `byteLe` to the tails. -/
theorem byteLe_of_head_eq {x y : UInt8} {xs ys : List UInt8}
    (h : x.toNat = y.toNat) :
    byteLe (x :: xs) (y :: ys) = byteLe xs ys := by
  simp [byteLe, h, show ¬ x.toNat < y.toNat by omega]

/-- A larger head byte makes the whole list not smaller. -/
theorem byteLe_of_head_gt {x y : UInt8} {xs ys : List UInt8}
    (h : y.toNat < x.toNat) : byteLe (x :: xs) (y :: ys) = false := by
  simp [byteLe, show ¬ x.toNat < y.toNat by omega, show ¬ x.toNat = y.toNat by omega]

/-- `byteLe` is reflexive. -/
theorem byteLe_refl (l : List UInt8) : byteLe l l = true := by
  induction l with
  | nil => rfl
  | cons b bs ih => rw [byteLe_of_head_eq rfl]; exact ih

/-- `byteLe` is transitive. -/
theorem byteLe_trans {a b c : List UInt8} (hab : byteLe a b = true)
    (hbc : byteLe b c = true) : byteLe a c = true := by
  induction a generalizing b c with
  | nil => simp [byteLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [byteLe] at hab
    | cons y ys =>
      cases c with
      | nil => simp [byteLe] at hbc
      | cons z zs =>
        rcases Nat.lt_trichotomy x.toNat y.toNat with hxy | hxy | hxy
        · rcases Nat.lt_trichotomy y.toNat z.toNat with hyz | hyz | hyz
          · exact byteLe_of_head_lt (by omega)
          · exact byteLe_of_head_lt (by omega)
          · rw [byteLe_of_head_gt hyz] at hbc; simp at hbc
        · rw [byteLe_of_head_eq hxy] at hab
          rcases Nat.lt_trichotomy y.toNat z.toNat with hyz | hyz | hyz
          · exact byteLe_of_head_lt (by omega)
          · rw [byteLe_of_head_eq hyz] at hbc
            rw [byteLe_of_head_eq (by omega : x.toNat = z.toNat)]
            exact ih hab hbc
          · rw [byteLe_of_head_gt hyz] at hbc; simp at hbc
        · rw [byteLe_of_head_gt hxy] at hab; simp at hab

/-- `byteLe` is total. -/
theorem byteLe_total (a b : List UInt8) : byteLe a b || byteLe b a = true := by
  induction a generalizing b with
  | nil => simp [byteLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [byteLe]
    | cons y ys =>
      rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
      · simp [byteLe_of_head_lt h]
      · rw [byteLe_of_head_eq h]
        have h' := ih ys
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
        rcases h' with h' | h'
        · simp [byteLe_of_head_eq h.symm, h']
        · simp [byteLe_of_head_eq h.symm, h']
      · simp [byteLe_of_head_lt h]

/-- `nameLe` is reflexive. -/
theorem nameLe_refl (a : String) : nameLe a a = true := byteLe_refl _

/-- `nameLe` is transitive. -/
theorem nameLe_trans {a b c : String} (hab : nameLe a b = true)
    (hbc : nameLe b c = true) : nameLe a c = true :=
  byteLe_trans hab hbc

/-- `nameLe` is total. -/
theorem nameLe_total (a b : String) : nameLe a b || nameLe b a = true :=
  byteLe_total _ _

/-- The sorted name list is a permutation of the deduplicated prefix
matches, so it contains exactly the same names, once each. -/
theorem matchingNames_perm (env : Env) (stem : String) :
    (matchingNames env stem).Perm
      (dedupNames ((env.map Prod.fst).filter (hasNamePrefix stem))) :=
  List.mergeSort_perm _ nameLe

/-- The sorted name list is ordered by `nameLe`, hence bytewise. -/
theorem matchingNames_sorted (env : Env) (stem : String) :
    (matchingNames env stem).Pairwise (fun a b => nameLe a b = true) := by
  have h := List.pairwise_mergeSort (le := nameLe)
    (fun a b c hab hbc => nameLe_trans hab hbc) (fun a b => nameLe_total a b)
    (dedupNames ((env.map Prod.fst).filter (hasNamePrefix stem)))
  exact h

end BashLean.Semantics
