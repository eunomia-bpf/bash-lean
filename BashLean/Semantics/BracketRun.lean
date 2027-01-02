import BashLean.Syntax.Ast

open BashLean.Syntax

/-!
# Bracket classes in static word patterns

`consumeBracketParts` is the one boundary that consumes a
bracket class from a pattern's parts for the three pattern
compilers (`compilePattern`, `compileCondPattern`,
`compilePatSeg`), so a class's closing `]` is absorbed once
instead of becoming a literal token, and separate classes stay
separate. Kept in their own module so the compilers stay under
the line cap.
-/

namespace BashLean.Semantics

/-- Whether a bracket's parts end with an unclosed POSIX class
(`[:alpha:`) or collating element (`[[.c.`), so a following
`.bracket` part continues this class. A bracket whose parts do
not end that way is already closed: a following `.bracket`
starts a separate class that must match a second character. -/
def bracketStillOpen (parts : List WordPart) : Bool :=
  match parts.getLast? with
  | some (.literal b) =>
    (b.toList.head? == some 91 || b.toList.head? == some 58) &&
      (b.toList.getLast? == some 58 || b.toList.getLast? == some 46)
  | _ => false

/-- Consume one bracket class from the head of a pattern's parts:
the `.bracket` part plus every following part that still belongs
to the same class. `cont` marks that this `.bracket` continues a
class already started by an earlier part. Returns the class's
parts for `bracketTok`, the parts after the class, and the bytes
after the closing `]` of the literal that closed the class (empty
when the class was closed by a `.bracket` boundary or a literal
ending in `]`). The parser stops a `.bracket` read at the first
`]`, so the class's closing `]` arrives as a separate `.literal`
part, or, for `[[:alpha:][:digit:]]`, as the last byte of the
literal after the last nested `.bracket`; both forms are
absorbed here, once, so a class's `]` is never emitted as a
literal token, and the parts after the class are always a strict
sublist of the input. -/
def consumeBracketParts (cont : Bool) : List WordPart → Option (List WordPart × List WordPart × List UInt8)
  | .bracket parts :: .literal b :: rest =>
    if !cont && !bracketStillOpen parts then
      some (parts, .literal b :: rest, [])
    else if bracketStillOpen parts then
      -- The class closes at the first `]` in this literal, which may
      -- follow extra class bytes (e.g. `[[:alpha:]-]` gives
      -- `lit[45, 93]`, and `[[:alpha:]]x` gives `lit[93, 120]`).
      -- Bytes before it belong to the class; bytes after it are the
      -- next pattern's literals. A literal with no `]` at all (the
      -- `a-` in `[[:alpha:]a-[:digit:]]`) continues the class into
      -- the following parts.
      match b.toList.span (fun c => c != 93) with
      | (pre, _ :: suf) =>
        some ((if cont then [.bracket parts] else parts) ++
          (if pre.isEmpty then [] else [.literal pre.toByteArray]), rest, suf)
      | (_, []) =>
        match consumeBracketParts true rest with
        | some (inner, tail, suf) =>
          some ((if cont then [.bracket parts] else parts) ++ [.literal b] ++ inner, tail, suf)
        | none => none
    else
      some (parts, .literal b :: rest, [])
  | .bracket parts :: .bracket inner :: rest =>
    if !cont && !bracketStillOpen parts then
      some (parts, .bracket inner :: rest, [])
    else
      match consumeBracketParts true (.bracket inner :: rest) with
      | some (innerParts, tail, suf) =>
        some ((if cont then [.bracket parts] else parts) ++ innerParts, tail, suf)
      | none => none
  | .bracket parts :: rest =>
    if bracketStillOpen parts then
      none
    else
      some (if cont then [.bracket parts] else parts, rest, [])
  | _ => none

/-- A cons strictly increases `sizeOf`. -/
theorem wordPart_cons_sizeOf_lt (x : WordPart) (xs : List WordPart) :
    sizeOf xs < sizeOf (x :: xs) := by
  have hpos : 0 < sizeOf x := by
    cases x <;> simp only [sizeOf, WordPartF._sizeOf_1] <;> omega
  simp only [sizeOf, List._sizeOf_1]
  omega

/-- The remainder after a consumed bracket class is strictly
smaller than the input, since at least the `.bracket` part is
consumed. The `cont` flag is ignored for the bound: both
recursions run on strict sublists. -/
theorem consumeBracketParts_tail_lt {ps : List WordPart} {parts tail : List WordPart}
    {suf : List UInt8} (h : consumeBracketParts false ps = some (parts, tail, suf)) :
    sizeOf tail < sizeOf ps := by
  have hpos : ∀ x : WordPart, 0 < sizeOf x := fun x => by
    cases x <;> simp only [sizeOf, WordPartF._sizeOf_1] <;> omega
  have hcons : ∀ (x : WordPart) (xs : List WordPart),
      sizeOf xs < sizeOf (x :: xs) := fun x xs => by
    have h1 : 0 < sizeOf x := hpos x
    simp only [sizeOf, List._sizeOf_1]
    omega
  have key : ∀ (n : Nat) (cont : Bool) (ps : List WordPart), sizeOf ps ≤ n →
      ∀ {parts tail : List WordPart} {suf : List UInt8},
      consumeBracketParts cont ps = some (parts, tail, suf) → sizeOf tail < sizeOf ps := by
    intro n
    induction n with
    | zero =>
      intro cont ps hle parts tail suf h
      cases ps with
      | nil => simp [consumeBracketParts] at h
      | cons _ _ => simp [sizeOf, List._sizeOf_1] at hle
    | succ n ih =>
      intro cont ps hle parts tail suf h
      cases ps with
      | nil => simp [consumeBracketParts] at h
      | cons p ps =>
        match p with
        | .bracket parts =>
          cases ps with
          | nil =>
            simp only [consumeBracketParts] at h
            split at h
            · cases h
            · cases h; exact hcons _ _
          | cons q rest =>
            cases q with
            | literal b =>
              by_cases ho : bracketStillOpen parts
              · cases hspan : b.toList.span (fun c => c != 93) with
                | mk pre snd =>
                  cases snd with
                  | cons _ _ =>
                    cases cont <;> simp only [consumeBracketParts, ho, hspan] at h <;>
                      obtain ⟨-, rfl, -⟩ := h <;>
                      exact Nat.lt_trans (hcons (.literal b) _) (hcons (.bracket parts) _)
                  | nil =>
                    cases hrec : consumeBracketParts true rest with
                    | none => cases cont <;> simp [consumeBracketParts, ho, hspan, hrec] at h
                    | some triple =>
                      obtain ⟨inner, tail', suf'⟩ := triple
                      have hlt := ih true rest (by simp only [sizeOf, List._sizeOf_1, WordPartF._sizeOf_1] at hle ⊢; omega) hrec
                      cases cont <;> simp only [consumeBracketParts, ho, hspan, hrec] at h <;>
                        obtain ⟨-, rfl, -⟩ := h <;>
                        exact Nat.lt_trans hlt (Nat.lt_trans (hcons (.literal b) _)
                          (hcons (.bracket parts) _))
              · cases cont <;> simp only [consumeBracketParts, ho] at h <;> cases h <;>
                  exact hcons (.bracket parts) _
            | bracket inner =>
              by_cases hc : !cont && !bracketStillOpen parts
              · simp only [consumeBracketParts, hc] at h
                cases h
                exact hcons (.bracket parts) _
              · cases hrec : consumeBracketParts true (.bracket inner :: rest) with
                | none => simp [consumeBracketParts, hc, hrec] at h
                | some triple =>
                  obtain ⟨innerParts, tail', suf'⟩ := triple
                  have hlt := ih true _ (by simp only [sizeOf, List._sizeOf_1, WordPartF._sizeOf_1] at hle ⊢; omega) hrec
                  simp only [consumeBracketParts, hc, hrec] at h
                  cases h
                  exact Nat.lt_trans hlt (hcons (.bracket parts) _)
            | _ =>
              simp only [consumeBracketParts] at h
              split at h
              · cases h
              · cases h
                exact hcons (.bracket parts) _
  exact key (sizeOf ps) false ps (Nat.le_refl _) h

end BashLean.Semantics
