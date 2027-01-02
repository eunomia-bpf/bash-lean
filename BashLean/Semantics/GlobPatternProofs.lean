import BashLean.Semantics.GlobPattern

open BashLean.Syntax

/-! # Glob matcher proofs

Proofs for the glob matcher in `BashLean.Semantics.GlobPattern`: a
literal pattern matches only its own byte list, a bare `*` matches
everything, and the shortest prefix scan finds the literal prefix
when present. -/

namespace BashLean.Semantics

theorem globMatchFuel'_lits {fuel : Nat} (bs : List UInt8) (hf : bs.length < fuel) :
    globMatchFuel' fuel (bs.map GlobTok.lit) bs = true := by
  induction bs generalizing fuel with
  | nil => cases fuel with
      | zero => omega
      | succ _ => rfl
  | cons b bs ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      show (b == b && globMatchFuel' fuel (bs.map GlobTok.lit) bs) = true
      have hf' : bs.length < fuel := by
        have h1 := hf; simp only [List.length_cons] at h1; omega
      rw [ih (fuel := fuel) hf']
      simp

theorem globMatches_lits (bs : List UInt8) :
    globMatches (bs.map GlobTok.lit) bs = true := by
  unfold globMatches
  have h : bs.length < (bs.map GlobTok.lit).length + bs.length + 1 := by
    simp only [List.length_map]; omega
  exact globMatchFuel'_lits bs h

theorem globMatchFuel'_lits_inj {fuel : Nat} {pat value : List UInt8}
    (hf : value.length < fuel) (h : globMatchFuel' fuel (pat.map GlobTok.lit) value = true) :
    pat = value := by
  induction pat generalizing value fuel with
  | nil =>
    cases value with
    | nil => rfl
    | cons b bs => simp [globMatchFuel'] at h
  | cons b bs ih =>
    cases value with
    | nil => cases fuel with
        | zero => omega
        | succ _ => simp [globMatchFuel'] at h
    | cons c cs =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [List.map_cons, globMatchFuel', tokMatches] at h
        have hb : b = c := by
          cases hbc : (b == c) with
          | true => exact of_decide_eq_true hbc
          | false => rw [hbc] at h; simp at h
        subst hb
        have hrest : globMatchFuel' fuel (bs.map GlobTok.lit) cs = true := by
          have h1 : (b == b) = true := by simp
          rw [h1] at h; simp at h; exact h
        have hlen : cs.length < fuel := by
          have h1 := hf; simp only [List.length_cons] at h1; omega
        have hrest2 := ih (value := cs) (fuel := fuel) hlen hrest
        rw [hrest2]

theorem globMatchFuel'_all {fuel : Nat} (bs : List UInt8) (hf : bs.length < fuel) :
    globMatchFuel' fuel [.all] bs = true := by
  induction bs generalizing fuel with
  | nil => cases fuel with
      | zero => omega
      | succ fuel => cases fuel with
          | zero => rfl
          | succ _ => rfl
  | cons b bs ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      show globMatchFuel' fuel [] (b :: bs) || globMatchFuel' fuel [.all] bs = true
      have hf' : bs.length < fuel := by
        have h1 := hf; simp only [List.length_cons] at h1; omega
      rw [ih (fuel := fuel) hf']
      simp

theorem globMatches_all (bs : List UInt8) :
    globMatches [.all] bs = true := by
  unfold globMatches
  have h : bs.length < 1 + bs.length + 1 := by omega
  exact globMatchFuel'_all bs h

/-- `List.find?` over a `List.range` returns the least satisfying
element: if `x` satisfies `p` and every smaller element of the
range fails it, the first hit is `x`. -/
theorem find?_range_first {p : Nat → Bool} {n x : Nat}
    (hx : x < n) (hhit : p x = true)
    (hmin : ∀ k < x, k < n → p k = false) :
    (List.range n).find? p = some x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    by_cases hxn : x = n
    · subst hxn
      cases hpre : (List.range x).find? p with
      | some y =>
        have hymem : y ∈ List.range x := List.mem_of_find?_eq_some hpre
        simp only [List.mem_range] at hymem
        have hyp : p y = true := List.find?_some hpre
        have hfail := hmin y hymem (by omega)
        rw [hyp] at hfail
        simp at hfail
      | none => simp [hhit]
    · have hlt : x < n := by omega
      have h1 := ih hlt hhit (fun k hk hkn => hmin k hk (by omega))
      rw [h1]
      simp

theorem globPrefixMatch_lits {pat value : List UInt8}
    (hpre : pat = value.take pat.length) (hne : pat ≠ []) :
    globPrefixMatch (pat.map GlobTok.lit) value = some pat.length := by
  unfold globPrefixMatch
  have hhit : globMatches (pat.map GlobTok.lit) (value.take pat.length) = true := by
    have h3 : value.take pat.length = pat := hpre.symm
    rw [h3]
    exact globMatches_lits pat
  have hmin : ∀ k < pat.length, k < value.length + 1 →
      globMatches (pat.map GlobTok.lit) (value.take k) = false := by
    intro k hklt _
    cases hmatch : globMatches (pat.map GlobTok.lit) (value.take k) with
    | false => rfl
    | true =>
      have hinj := globMatchFuel'_lits_inj (pat := pat) (value := value.take k)
        (by unfold globMatches at hmatch; simp only [List.length_map] at hmatch ⊢; omega) hmatch
      have htake : value.take k = pat.take k := by
        have h3 : pat.take k = (value.take pat.length).take k := by
          rw [← hpre]
        rw [h3, List.take_take]
        have : min k pat.length = k := by omega
        rw [this]
      rw [htake] at hinj
      have hlen : (pat.take k).length = pat.length := by rw [← hinj]
      rw [List.length_take] at hlen
      omega
  have hx : pat.length < value.length + 1 := by
    have h2 : (value.take pat.length).length ≤ value.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    rw [← hpre] at h2
    omega
  exact find?_range_first hx hhit hmin

end BashLean.Semantics
