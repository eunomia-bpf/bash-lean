import Init

/-!
# POSIX paths

Lexical path normalization (`.` / `..` / empty components), symlink resolution
with an explicit loop bound, and mount-boundary clamping.  A path is a list of
components; an absolute path is rooted at the mount point of its filesystem.
-/

namespace BashLean.OS

/-- A path is a list of components. -/
abbrev Path := List String

/-- A component is normalized when it is not empty, `.`, or `..`. -/
def clean (x : String) : Bool :=
  x != "" && x != "." && x != ".."

theorem clean_iff (x : String) :
    clean x = true ↔ x ≠ "" ∧ x ≠ "." ∧ x ≠ ".." := by
  simp [clean, and_assoc]

/-- Fold one component onto the reversed stack of normalized components. -/
def normStep (acc : List String) (seg : String) : List String :=
  if seg = "" then acc
  else if seg = "." then acc
  else if seg = ".." then acc.drop 1
  else seg :: acc

/-- POSIX lexical normalization of a component list. -/
def normalize (segs : List String) : List String :=
  (segs.foldl normStep []).reverse

theorem normStep_clean (acc : List String) (seg : String)
    (h : ∀ x ∈ acc, clean x = true) :
    ∀ x ∈ normStep acc seg, clean x = true := by
  unfold normStep
  by_cases h1 : seg = ""
  · simp only [h1, ↓reduceIte]; exact h
  · by_cases h2 : seg = "."
    · simp only [h1, h2, ↓reduceIte]; exact h
    · by_cases h3 : seg = ".."
      · simp only [h1, h2, h3, ↓reduceIte]
        intro y hy
        exact h y (List.mem_of_mem_drop hy)
      · simp only [h1, h2, h3, ↓reduceIte]
        intro y hy
        rcases List.mem_cons.1 hy with hyeq | hmem
        · subst hyeq
          simp [clean, h1, h2, h3]
        · exact h y hmem

theorem foldl_normStep_clean (segs : List String) (acc : List String)
    (h : ∀ x ∈ acc, clean x = true) :
    ∀ x ∈ segs.foldl normStep acc, clean x = true := by
  induction segs generalizing acc with
  | nil => exact h
  | cons s rest ih =>
    apply ih
    exact normStep_clean acc s h

theorem normalize_clean (segs : List String) :
    ∀ x ∈ normalize segs, clean x = true := by
  intro x hx
  have h := foldl_normStep_clean segs [] (by simp)
  simp only [normalize, List.mem_reverse] at hx
  exact h x hx

theorem clean_normStep_push (acc : List String) (s : String) (hs : clean s = true) :
    normStep acc s = s :: acc := by
  rw [clean_iff] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  unfold normStep
  simp only [h1, h2, h3, ↓reduceIte]

theorem foldl_normStep_clean_push (segs : List String) (acc : List String)
    (hacc : ∀ x ∈ acc, clean x = true)
    (hsegs : ∀ x ∈ segs, clean x = true) :
    segs.foldl normStep acc = segs.reverse ++ acc := by
  induction segs generalizing acc with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons]
    rw [clean_normStep_push acc s (hsegs s (by simp))]
    have hpre : ∀ x ∈ (s :: acc), clean x = true := by
      intro x hx
      rcases List.mem_cons.1 hx with hxs | hxa
      · rw [hxs]; exact hsegs s (by simp)
      · exact hacc x hxa
    have hrest : ∀ x ∈ rest, clean x = true := by
      intro x hx
      exact hsegs x (List.mem_cons.2 (Or.inr hx))
    rw [ih (s :: acc) hpre hrest]
    simp

theorem normalize_of_clean (segs : List String)
    (h : ∀ x ∈ segs, clean x = true) : normalize segs = segs := by
  unfold normalize
  rw [foldl_normStep_clean_push segs [] (by simp) h]
  simp

theorem normalize_idempotent (segs : List String) :
    normalize (normalize segs) = normalize segs :=
  normalize_of_clean _ (normalize_clean segs)

theorem normalize_dot (segs : List String) :
    normalize (segs ++ ["."]) = normalize segs := by
  unfold normalize
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [normStep]

theorem normStep_push_pop (acc : List String) (s : String) (hs : clean s = true) :
    normStep (normStep acc s) ".." = acc := by
  rw [clean_normStep_push acc s hs]
  simp [normStep]

theorem foldl_dotdot_push (l : List String) (a : String) (rs : List String)
    (ha : clean a = true) :
    (l ++ [a, ".."] ++ rs).foldl normStep [] = (l ++ rs).foldl normStep [] := by
  have hsplit : l ++ [a, ".."] ++ rs = (l ++ [a, ".."]) ++ rs := by simp
  rw [hsplit, List.foldl_append]
  have h1 : (l ++ [a, ".."]).foldl normStep [] = l.foldl normStep [] := by
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact normStep_push_pop _ a ha
  rw [h1, List.foldl_append]

theorem normalize_dotdot_push (l : List String) (a : String) (rs : List String)
    (ha : clean a = true) :
    normalize (l ++ [a, ".."] ++ rs) = normalize (l ++ rs) := by
  unfold normalize
  rw [foldl_dotdot_push l a rs ha]

/-! ### Symlink resolution with a loop bound -/

/--
Resolve `full` through symlink table `link?`, following at most `fuel` links.
Returns the resulting component list and whether resolution succeeded without
exceeding the bound.
-/
def resolve (link? : List String → Option (List String)) :
    Nat → List String → List String × Bool
  | 0, full =>
    let p := normalize full
    match link? p with
    | some _ => (p, false)
    | none => (p, true)
  | n + 1, full =>
    let p := normalize full
    match link? p with
    | some target => resolve link? n (normalize target)
    | none => (p, true)

theorem resolve_none (fuel : Nat) (full : List String) :
    resolve (fun _ => none) fuel full = (normalize full, true) := by
  cases fuel with
  | zero => rfl
  | succ n => rfl

/-- A self-referential symlink never resolves within any loop bound. -/
def selfLoop (p : List String) : Option (List String) :=
  if p = ["a"] then some ["a"] else none

theorem normalize_single (a : String) (ha : clean a = true) :
    normalize [a] = [a] :=
  normalize_of_clean [a] (by intro x hx; simp at hx; subst hx; exact ha)

theorem resolve_selfLoop (fuel : Nat) :
    resolve selfLoop fuel ["a"] = (["a"], false) := by
  have ha : clean "a" = true := by decide +kernel
  have hn : normalize ["a"] = ["a"] := normalize_single "a" ha
  induction fuel with
  | zero =>
    simp only [resolve, hn, selfLoop, ↓reduceIte]
  | succ n ih =>
    simp only [resolve, hn, selfLoop, ↓reduceIte, ih]

/-! ### Mount boundaries -/

def isPrefixOf : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: ps, b :: qs => a == b && isPrefixOf ps qs

theorem isPrefixOf_append (a b : List String) : isPrefixOf a (a ++ b) = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp [isPrefixOf, ih]

theorem isPrefixOf_refl (a : List String) : isPrefixOf a a = true := by
  have := isPrefixOf_append a []
  simpa using this

/-- Drop mount prefix `mp` from `p`; if `p` is outside the mount, return `[]`. -/
def dropPrefix (mp p : List String) : List String :=
  if isPrefixOf mp p then p.drop mp.length else []

theorem isPrefixOf_drop (mp p : List String) (h : isPrefixOf mp p = true) :
    mp ++ p.drop mp.length = p := by
  induction mp generalizing p with
  | nil => simp
  | cons a as ih =>
    cases p with
    | nil =>
      simp [isPrefixOf] at h
    | cons b bs =>
      simp only [isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hab, hrest⟩ := h
      subst hab
      simp only [List.cons_append, List.length_cons, List.drop_succ_cons]
      congr 1
      exact ih bs hrest

/--
Resolve relative components `rel` from `cwd`, within a mount rooted at `mp`:
the result always stays under `mp`.
-/
def resolveInMount (mp cwd rel : List String) : List String :=
  mp ++ normalize (dropPrefix mp (normalize cwd) ++ rel)

theorem resolveInMount_prefix (mp cwd rel : List String) :
    isPrefixOf mp (resolveInMount mp cwd rel) = true := by
  unfold resolveInMount
  exact isPrefixOf_append mp _

end BashLean.OS
