import BashLean.Semantics.StaticWord
import BashLean.Semantics.WordStatic
import BashLean.Semantics.Tilde
import BashLean.Semantics.BraceProofs

/-!
# Tilde prefix proofs

Proofs for `expandTilde` in `BashLean.Semantics.StaticWord`: `~`
reads `HOME`, `~+` reads `PWD` and `~-` reads `OLDPWD`, each unset
directory variable falling back to the literal `~+` / `~-` spelling
except `HOME`, which rejects without a user database. Named stems
reject. The word-level lemma composes a tilde prefix with a tail
literal through `staticWord?`.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- `~` expands to `HOME` when it is set. -/
theorem expandTilde_home {env : Env} {home : String}
    (h : Env.lookup env "HOME" = some home) :
    expandTilde env ByteArray.empty = some home.toUTF8.toList := by
  have e : ByteArray.empty.isEmpty = true := rfl
  unfold expandTilde
  rw [e]
  simp [h]

/-- `~` rejects when `HOME` is unset, instead of consulting a user
database `Env` does not model. -/
theorem expandTilde_home_unset {env : Env} (h : Env.lookup env "HOME" = none) :
    expandTilde env ByteArray.empty = none := by
  have e : ByteArray.empty.isEmpty = true := rfl
  unfold expandTilde
  rw [e]
  simp [h]

/-- `~+` expands to `PWD` when it is set. -/
theorem expandTilde_plus {env : Env} {pwd : String}
    (h : Env.lookup env "PWD" = some pwd) :
    expandTilde env "+".toUTF8 = some pwd.toUTF8.toList := by
  have e : ("+".toUTF8).isEmpty = false := rfl
  have p : ("+".toUTF8 == "+".toUTF8) = true := rfl
  unfold expandTilde
  rw [e, p]
  simp [h]

/-- `~+` keeps the literal spelling when `PWD` is unset. -/
theorem expandTilde_plus_unset {env : Env} (h : Env.lookup env "PWD" = none) :
    expandTilde env "+".toUTF8 = some "~+".toUTF8.toList := by
  have e : ("+".toUTF8).isEmpty = false := rfl
  have p : ("+".toUTF8 == "+".toUTF8) = true := rfl
  unfold expandTilde
  rw [e, p]
  simp [h]

/-- `~-` expands to `OLDPWD` when it is set. -/
theorem expandTilde_minus {env : Env} {old : String}
    (h : Env.lookup env "OLDPWD" = some old) :
    expandTilde env "-".toUTF8 = some old.toUTF8.toList := by
  have e : ("-".toUTF8).isEmpty = false := rfl
  have p : ("-".toUTF8 == "+".toUTF8) = false := rfl
  have q : ("-".toUTF8 == "-".toUTF8) = true := rfl
  unfold expandTilde
  rw [e, p, q]
  simp [h]

/-- `~-` keeps the literal spelling when `OLDPWD` is unset. -/
theorem expandTilde_minus_unset {env : Env} (h : Env.lookup env "OLDPWD" = none) :
    expandTilde env "-".toUTF8 = some "~-".toUTF8.toList := by
  have e : ("-".toUTF8).isEmpty = false := rfl
  have p : ("-".toUTF8 == "+".toUTF8) = false := rfl
  have q : ("-".toUTF8 == "-".toUTF8) = true := rfl
  unfold expandTilde
  rw [e, p, q]
  simp [h]

/-- A stem other than the empty one, `+` or `-` — a user name or a
signed stem such as `+x` — rejects. -/
theorem expandTilde_named_none {env : Env} {stem : ByteArray}
    (h1 : stem.isEmpty = false) (h2 : (stem == "+".toUTF8) = false)
    (h3 : (stem == "-".toUTF8) = false) :
    expandTilde env stem = none := by
  unfold expandTilde
  rw [h1, h2, h3]
  simp

/-- A tilde part expands through `expandTilde`. -/
theorem expandPart_tilde {env : Env} {stem : ByteArray} :
    expandPart env (.tilde stem) = expandTilde env stem := by
  simp only [expandPart]

/-- A tilde prefix followed by a literal expands to the directory
bytes with the literal concatenated after them. -/
theorem expandParts_tilde_literal {env : Env} {stem : ByteArray} {tail : ByteArray}
    {v : List UInt8} (h : expandTilde env stem = some v) :
    expandParts env [.tilde stem, .literal tail] = some (v ++ tail.toList) := by
  simp only [expandParts, expandPart_tilde, h, expandPart, List.append_nil]

/-- Replacing one part by another part that expands to the same
bytes leaves the whole part-list expansion unchanged. -/
theorem expandParts_congr_single {env : Env} {xs ys : List WordPart} {p q : WordPart}
    (h : expandPart env p = expandPart env q) :
    expandParts env (xs ++ p :: ys) = expandParts env (xs ++ q :: ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, expandParts, h]
  | cons a xs ih =>
    by_cases ha : expandPart env a = none
    · simp only [List.cons_append, expandParts, ha]
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists.mp ha
      simp only [List.cons_append, expandParts, hv, ih]

/-- The same composition at the word level: the parser leaves the
`/...` after a tilde prefix as a separate literal part. -/
theorem staticWord?_tilde_literal {env : Env} {stem : ByteArray} {tail : ByteArray}
    {v : List UInt8} (h : expandTilde env stem = some v) :
    staticWord? env ⟨⟨0, 0⟩, [.tilde stem, .literal tail]⟩ =
      some (v ++ tail.toList) := by
  rw [staticWord?_of_expandParts (by simp [isBracePart]),
    expandParts_tilde_literal h]
