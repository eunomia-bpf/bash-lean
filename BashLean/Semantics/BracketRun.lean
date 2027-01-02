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

end BashLean.Semantics
