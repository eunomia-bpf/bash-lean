import BashLean.Syntax.Ast

open BashLean.Syntax

/-!
# Bracket runs in static word patterns

`bracketRun` gathers a run of consecutive `.bracket` word parts
for `compilePattern` in `BashLean.Semantics.StaticWord`, so that
classes inside one bracket share their closing `]`. Kept in their
own module so `StaticWord` stays under the line cap.
-/

namespace BashLean.Semantics

/-- Gather a run of consecutive `.bracket` parts, stopping at the
first non-`.bracket` part, returning the run and the remaining
parts. -/
def bracketRun : List WordPart → List WordPart × List WordPart
  | .bracket inner :: rest =>
    let (run, tail) := bracketRun rest
    (.bracket inner :: run, tail)
  | ps => ([], ps)

/-- The tail returned by `bracketRun` is no larger than the input. -/
theorem bracketRun_sizeOf_le (ps : List WordPart) :
    sizeOf (bracketRun ps).2 ≤ sizeOf ps := by
  induction ps with
  | nil => simp [bracketRun]
  | cons p ps ih =>
    cases p with
    | bracket inner =>
      simp only [bracketRun]
      have h2 := ih
      simp at h2 ⊢
      omega
    | _ => simp [bracketRun]


/-- The tail returned by `bracketRun` is strictly smaller than the
input when the input starts with a `.bracket` part. -/
theorem bracketRun_sizeOf_lt {inner tail : List WordPart} :
    sizeOf (bracketRun (.bracket inner :: tail)).2 < sizeOf (.bracket inner :: tail) := by
  simp only [bracketRun]
  have h2 := bracketRun_sizeOf_le tail
  simp at h2 ⊢
  omega

/-- When the tail of a bracket run is a `.literal close :: rest'`,
`rest'` is strictly smaller than the run's input. -/
theorem bracketRun_rest'_lt {inner rest : List WordPart} {close : ByteArray} {rest' : List WordPart}
    (h : (bracketRun (.bracket inner :: rest)).2 = .literal close :: rest') :
    sizeOf rest' < sizeOf (.bracket inner :: rest) := by
  have hlt := bracketRun_sizeOf_lt (inner := inner) (tail := rest)
  rw [h] at hlt
  simp at hlt ⊢
  omega

/-- Whether a bracket's parts end with an unclosed POSIX class
(`[:alpha:`) or collating element (`[[.c.`), so a following
`.bracket` part continues this class. A bracket whose parts do
not end that way is already closed: a following `.bracket`
starts a separate class that must match a second character. -/
def bracketStillOpen (parts : List WordPart) : Bool :=
  parts.any (fun p => match p with
    | .literal b => b.toList.head? == some 91 &&
        (b.toList.getLast? == some 58 || b.toList.getLast? == some 46)
    | _ => false)

/-- Parts for `bracketTok` from a literal trailing or between `.bracket`
parts, with a trailing `]` (a class's close) dropped. -/
def bracketTailParts (b : ByteArray) : List WordPart :=
  match b.toList.reverse with
  | _ :: restRev => if restRev.isEmpty then [] else [.literal restRev.reverse.toByteArray]
  | [] => []

/-- Parts for `bracketTok` from a literal between `.bracket` parts:
the literal with a trailing `]` dropped, or the literal itself
when it does not close the class. -/
def bracketMidParts (b : ByteArray) : List WordPart :=
  if b.toList.getLast? == some 93 then bracketTailParts b else [.literal b]

/-- Gather one bracket class out of a `.bracket` part's following
parts, returning the class's parts for `bracketTok` and the parts
after the class. A class still open after a nested POSIX class
(`[:alpha:`) or collating element (`[[.c.`) absorbs a following
literal or `.bracket` part, and a following literal ending in `]`
closes it, dropping the `]`. A closed bracket returns its parts
alone and leaves every following part to the caller, so two
separately closed brackets become two tokens matching two
characters. A bracket whose inner literal ends in `[` (`[a[]a]`)
or a still-open class with no closing `]` later rejects. -/
def bracketGather (parts : List WordPart) : List WordPart →
    Option (List WordPart × List WordPart)
  | .literal b :: .bracket inner :: .literal close :: rest' =>
    if b.toList.getLast? == some 93 then
      -- The literal closes this class (e.g. the `]` of
      -- `[[:alpha:]][[:digit:]]`); absorb it and leave the
      -- following bracket for a separate class.
      some (parts ++ bracketTailParts b, .bracket inner :: .literal close :: rest')
    else if bracketStillOpen parts then
      if close.toList.getLast? == some 93 then
        some (parts ++ bracketMidParts b ++ [.bracket inner]
          ++ bracketTailParts close, rest')
      else some (parts ++ bracketMidParts b ++ [.bracket inner],
        .literal close :: rest')
    else some (parts, .literal b :: .bracket inner :: .literal close :: rest')
  | .literal b :: .bracket inner :: rest' =>
    if b.toList.getLast? == some 93 then
      some (parts ++ bracketTailParts b, .bracket inner :: rest')
    else if bracketStillOpen parts then
      some (parts ++ bracketMidParts b ++ [.bracket inner], rest')
    else some (parts, .literal b :: .bracket inner :: rest')
  | .literal b :: rest' =>
    if parts.any (fun p => match p with
        | .literal c => c.toList.getLast? == some 91 | _ => false) then
      none
    else if b.toList.getLast? == some 93 then
      some (parts ++ bracketTailParts b, rest')
    else some (parts, .literal b :: rest')
  | .bracket inner :: .literal close :: rest' =>
    if bracketStillOpen parts then
      if close.toList.getLast? == some 93 then
        some (parts ++ [.bracket inner] ++ bracketTailParts close, rest')
      else some (parts ++ [.bracket inner], .literal close :: rest')
    else some (parts, .bracket inner :: .literal close :: rest')
  | .bracket inner :: rest' =>
    if bracketStillOpen parts then
      bracketGather (parts ++ [.bracket inner]) rest'
    else some (parts, .bracket inner :: rest')
  | rest' =>
    if parts.any (fun p => match p with
        | .literal b => b.toList.head? == some 91 &&
            (b.toList.getLast? == some 58 || b.toList.getLast? == some 46)
        | _ => false) && !rest'.any (fun p => match p with
            | .literal b => b.toList.getLast? == some 93 | _ => false) then
      none
    else some (parts, rest')
termination_by rest => sizeOf rest
decreasing_by
  simp
  omega

/-- The parts after a gathered bracket class are no larger than
the parts gathered from, so a consumer recursing on them stays
on a strict subterm of its input. -/
theorem bracketGather_tail_le {parts : List WordPart} :
    ∀ {ps gathered tail : List WordPart},
      bracketGather parts ps = some (gathered, tail) → sizeOf tail ≤ sizeOf ps := by
  intro ps
  induction ps generalizing parts with
  | nil =>
    intro gathered tail h
    unfold bracketGather at h
    by_cases hcond : (parts.any (fun (p : WordPart) => match p with
        | .literal b => b.toList.head? == some 91 &&
            (b.toList.getLast? == some 58 || b.toList.getLast? == some 46)
        | _ => false) && !([].any (fun (p : WordPart) => match p with
            | .literal b => b.toList.getLast? == some 93 | _ => false))) = true
    · rw [if_pos hcond] at h; simp at h
    · rw [if_neg hcond] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
  | cons p ps ih =>
    intro gathered tail h
    cases p with
    | literal b =>
      cases ps with
      | nil =>
        unfold bracketGather at h
        by_cases hopen : parts.any (fun p => match p with
            | .literal c => c.toList.getLast? == some 91 | _ => false) = true
        · rw [if_pos hopen] at h; simp at h
        · rw [if_neg hopen] at h
          by_cases hb : (b.toList.getLast? == some 93) = true
          · rw [if_pos hb] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
          · rw [if_neg hb] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
      | cons q ps' =>
        cases q with
        | bracket inner =>
          cases ps' with
          | nil =>
            unfold bracketGather at h
            by_cases hb : (b.toList.getLast? == some 93) = true
            · rw [if_pos hb] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
            · rw [if_neg hb] at h
              by_cases hop : bracketStillOpen parts = true
              · rw [if_pos hop] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
              · rw [if_neg hop] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
          | cons r ps'' =>
            cases r with
            | literal close =>
              unfold bracketGather at h
              by_cases hb : (b.toList.getLast? == some 93) = true
              · rw [if_pos hb] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
              · rw [if_neg hb] at h
                by_cases hop : bracketStillOpen parts = true
                · rw [if_pos hop] at h
                  by_cases hc : (close.toList.getLast? == some 93) = true
                  · rw [if_pos hc] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
                  · rw [if_neg hc] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
                · rw [if_neg hop] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
            | _ =>
              unfold bracketGather at h
              by_cases hb : (b.toList.getLast? == some 93) = true
              · rw [if_pos hb] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
              · rw [if_neg hb] at h
                by_cases hop : bracketStillOpen parts = true
                · rw [if_pos hop] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
                · rw [if_neg hop] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
        | _ =>
          unfold bracketGather at h
          by_cases hopen : parts.any (fun p => match p with
              | .literal c => c.toList.getLast? == some 91 | _ => false) = true
          · rw [if_pos hopen] at h; simp at h
          · rw [if_neg hopen] at h
            by_cases hb : (b.toList.getLast? == some 93) = true
            · rw [if_pos hb] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
            · rw [if_neg hb] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
    | bracket inner =>
      cases ps with
      | nil =>
        unfold bracketGather at h
        by_cases hop : bracketStillOpen parts = true
        · rw [if_pos hop] at h; have hle := ih h; simp at hle ⊢; omega
        · rw [if_neg hop] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
      | cons q ps' =>
        cases q with
        | literal close =>
          unfold bracketGather at h
          by_cases hop : bracketStillOpen parts = true
          · rw [if_pos hop] at h
            by_cases hc : (close.toList.getLast? == some 93) = true
            · rw [if_pos hc] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
            · rw [if_neg hc] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
          · rw [if_neg hop] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
        | _ =>
          unfold bracketGather at h
          by_cases hop : bracketStillOpen parts = true
          · rw [if_pos hop] at h; have hle := ih h; simp at hle ⊢; omega
          · rw [if_neg hop] at h; obtain ⟨-, rfl⟩ := h; simp <;> omega
    | _ =>
      unfold bracketGather at h
      split at h
      · simp at h
      · obtain ⟨-, rfl⟩ := h; simp <;> omega

end BashLean.Semantics
