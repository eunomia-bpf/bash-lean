-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

/-!
# Computable Association-List Finite Map

A minimal, zero-dependency, computable finite map `AssocMap K V` backed by
`List (K × V)`, used throughout `BashLean.PosixFS` for inode tables, directory entries,
open file descriptions, process tables, and per-process fd tables.
-/

namespace BashLean.PosixFS

abbrev AssocMap (K V : Type) := List (K × V)

namespace AssocMap

def empty {K V : Type} : AssocMap K V := []

def get {K V : Type} [BEq K] : AssocMap K V → K → Option V
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else get rest k

def erase {K V : Type} [BEq K] (m : AssocMap K V) (k : K) : AssocMap K V :=
  m.filter (fun p => p.1 != k)

def set {K V : Type} [BEq K] (m : AssocMap K V) (k : K) (v : V) : AssocMap K V :=
  (k, v) :: erase m k

def keys {K V : Type} (m : AssocMap K V) : List K :=
  m.map Prod.fst

def values {K V : Type} (m : AssocMap K V) : List V :=
  m.map Prod.snd

def contains {K V : Type} [BEq K] (m : AssocMap K V) (k : K) : Bool :=
  (m.get k).isSome

@[simp]
theorem get_empty {K V : Type} [BEq K] (k : K) :
    get (empty : AssocMap K V) k = none := rfl

@[simp]
theorem get_set_eq {K V : Type} [BEq K] [LawfulBEq K] (m : AssocMap K V) (k : K) (v : V) :
    get (set m k v) k = some v := by
  simp [set, get]

theorem get_set_ne {K V : Type} [BEq K] [LawfulBEq K] (m : AssocMap K V)
    {k k' : K} (v : V) (hne : k' ≠ k) :
    get (set m k v) k' = get m k' := by
  simp only [set, get]
  have hb : (k == k') = false := by
    apply beq_false_of_ne
    exact Ne.symm hne
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    simp only [erase, List.filter_cons]
    by_cases hp : pk = k
    · subst hp
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, get, hb]
      exact ih
    · have hbn : (pk != k) = true := by
        simp [bne, beq_false_of_ne hp]
      rw [hbn]
      simp only [↓reduceIte, get]
      by_cases hp' : pk = k'
      · subst hp'; simp
      · have hbn' : (pk == k') = false := beq_false_of_ne hp'
        rw [hbn']
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem get_erase_eq {K V : Type} [BEq K] [LawfulBEq K] (m : AssocMap K V) (k : K) :
    get (erase m k) k = none := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    simp only [erase, List.filter_cons]
    by_cases hp : pk = k
    · subst hp
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have hbn : (pk != k) = true := by simp [bne, beq_false_of_ne hp]
      rw [hbn]
      simp only [↓reduceIte, get, beq_false_of_ne hp, Bool.false_eq_true]
      exact ih

theorem get_erase_ne {K V : Type} [BEq K] [LawfulBEq K] (m : AssocMap K V)
    {k k' : K} (hne : k' ≠ k) :
    get (erase m k) k' = get m k' := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    simp only [erase, List.filter_cons]
    by_cases hp : pk = k
    · subst hp
      have hb : (pk == k') = false := beq_false_of_ne (Ne.symm hne)
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, get, hb]
      exact ih
    · have hbn : (pk != k) = true := by simp [bne, beq_false_of_ne hp]
      rw [hbn]
      simp only [↓reduceIte, get]
      by_cases hp' : pk = k'
      · subst hp'; simp
      · rw [beq_false_of_ne hp']
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem get_set_cases {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K] (m : AssocMap K V)
    (k k' : K) (v : V) :
    get (set m k v) k' = if k' = k then some v else get m k' := by
  by_cases h : k' = k
  · subst h; simp [get_set_eq]
  · simp [h, get_set_ne m v h]

theorem get_erase_cases {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K] (m : AssocMap K V)
    (k k' : K) :
    get (erase m k) k' = if k' = k then none else get m k' := by
  by_cases h : k' = k
  · subst h; simp [get_erase_eq]
  · simp [h, get_erase_ne m h]

theorem mem_keys_of_get_some {K V : Type} [BEq K] [LawfulBEq K] {m : AssocMap K V}
    {k : K} {v : V} (h : get m k = some v) : k ∈ keys m := by
  induction m with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    simp only [get] at h
    simp only [keys, List.map_cons, List.mem_cons]
    by_cases hp : pk = k
    · left; exact hp.symm
    · rw [beq_false_of_ne hp] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      right; exact ih h

theorem get_some_of_mem_keys {K V : Type} [BEq K] [LawfulBEq K] {m : AssocMap K V}
    {k : K} (h : k ∈ keys m) : ∃ v, get m k = some v := by
  induction m with
  | nil => simp [keys] at h
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    simp only [keys, List.map_cons, List.mem_cons] at h
    simp only [get]
    by_cases hp : pk = k
    · subst hp; exact ⟨pv, by simp⟩
    · rw [beq_false_of_ne hp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases h with rfl | hrest
      · exact absurd rfl hp
      · exact ih hrest

theorem mem_of_get_some {K V : Type} [BEq K] [LawfulBEq K] {m : AssocMap K V}
    {k : K} {v : V} (h : get m k = some v) : (k, v) ∈ m := by
  induction m with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    simp only [get] at h
    by_cases hp : pk = k
    · subst hp
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · rw [beq_false_of_ne hp] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem erase_erase {K V : Type} [BEq K] [LawfulBEq K] (m : AssocMap K V) (k : K) :
    erase (erase m k) k = erase m k := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    simp only [erase, List.filter_cons]
    by_cases hp : pk = k
    · subst hp; simp
    · have hbn : (pk != k) = true := by simp [bne, beq_false_of_ne hp]
      simp [hbn]

theorem set_set_same {K V : Type} [BEq K] [LawfulBEq K] (m : AssocMap K V) (k : K) (v₁ v₂ : V) :
    set (set m k v₁) k v₂ = set m k v₂ := by
  simp only [set, erase, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact erase_erase m k

end AssocMap

end BashLean.PosixFS
