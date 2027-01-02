import BashLean.Syntax.Ast

open BashLean.Syntax

/-!
# Bracket runs in static word patterns

The shared bracket boundary lives here too: `bracketRest`
consumes exactly one bracket class from a part list and reports
the class's parts, whether the class is closed by a following
literal ending in `]`, and the exact remaining parts. Every
pattern compiler (`compilePattern`, `compileCondPattern`,
`compilePatSeg`) routes `.bracket` parts through it, so a
separately closed class never absorbs a following class, and a
class still open for a POSIX class or collating element absorbs
only the parts up to its own closing `]`.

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

/-- Parts for a bracket token from a literal trailing or between
`.bracket` parts, with a trailing `]` (a class's close) dropped. -/
def bracketTailParts (b : ByteArray) : List WordPart :=
  match b.toList.reverse with
  | _ :: restRev => if restRev.isEmpty then [] else [.literal restRev.reverse.toByteArray]
  | [] => []
def bracketMidParts (b : ByteArray) : List WordPart :=
  if b.toList.getLast? == some 93 then bracketTailParts b else [.literal b]

/-- Absorb following `.bracket` parts and intervening literals
into an open class until a literal ending in `]` closes it. -/
def bracketRestOpen : List WordPart → List WordPart → Option (List WordPart × Bool × List WordPart)
  | acc, [] => some (acc, false, [])
  | acc, .bracket inner :: rest => bracketRestOpen (acc ++ [.bracket inner]) rest
  | acc, .literal b :: rest =>
    if b.toList.getLast? == some 93 then
      some (acc ++ bracketTailParts b, true, rest)
    else
      bracketRestOpen (acc ++ [.literal b]) rest
  | _, _ :: _ => none

/-- Consume exactly one bracket class from the head of a part
list, returning its parts for `bracketTok`, whether the class is
closed by a following literal ending in `]`, and the remaining
parts.

A class already closed by its own parts (`[a]`, `[a-c]`) is
returned alone; the remaining parts are untouched, so a
following `.bracket` is a separate class matching a second
character. A class still open for a POSIX class or collating
element (`[:alpha:`, `[[.c.`) absorbs following `.bracket`
parts and intervening literals until a literal ending in `]`
closes it; the closing `]` is dropped, and any other bytes of
that literal are kept as class members. If no closing literal
appears, the class is reported unclosed with all remaining
parts consumed, so callers reject instead of treating the
pattern as literal.

A trailing literal ending in `]` that does not close an open
class (e.g. the `]` of `[[:alpha:]]`) is kept verbatim in the
remaining parts, where a caller renders it as a literal byte. -/
def bracketRest : List WordPart → Option (List WordPart × Bool × List WordPart)
  | .bracket parts :: rest =>
    if bracketStillOpen parts then
      bracketRestOpen parts rest
    else
      some (parts, false, rest)
  | _ => none

/-- A class whose parts do not open a POSIX class or collating
element is returned alone: the remaining parts are untouched,
so a following `.bracket` is a separate class. -/
theorem bracketRest_closed {parts rest : List WordPart}
    (h : bracketStillOpen parts = false) :
    bracketRest (.bracket parts :: rest) = some (parts, false, rest) := by
  simp [bracketRest, h]

/-- An open class absorbs one following `.bracket` part and
continues scanning for its closing literal. -/
theorem bracketRestOpen_bracket {acc inner rest : List WordPart} :
    bracketRestOpen acc (.bracket inner :: rest) =
      bracketRestOpen (acc ++ [.bracket inner]) rest := by
  rfl

/-- An open class is closed by a following literal ending in
`]`; the `]` is dropped and the remaining parts are exact. -/
theorem bracketRestOpen_close {acc : List WordPart} {b : ByteArray}
    {rest : List WordPart} (h : b.toList.getLast? = some 93) :
    bracketRestOpen acc (.literal b :: rest) =
      some (acc ++ bracketTailParts b, true, rest) := by
  simp [bracketRestOpen, h]

/-- The remainder returned by `bracketRestOpen` is no larger
than its input parts. -/
theorem bracketRestOpen_rest_le (acc : List WordPart) :
    ∀ {rest : List WordPart} {t : List WordPart × Bool × List WordPart},
      bracketRestOpen acc rest = some t → sizeOf t.2.2 ≤ sizeOf rest := by
  intro rest
  induction rest generalizing acc with
  | nil =>
    intro t h
    have h' : t = (acc, false, []) := by simpa [bracketRestOpen] using h.symm
    rw [h']; simp
  | cons p rest ih =>
    intro t h
    cases p with
    | bracket inner =>
      have h' : bracketRestOpen (acc ++ [.bracket inner]) rest = some t := h
      have hle := ih (acc := acc ++ [.bracket inner]) h'
      have hle2 : sizeOf rest ≤ sizeOf (.bracket inner :: rest) := by
        simp at hle ⊢
      omega
    | literal b =>
      by_cases hb : b.toList.getLast? = some 93
      · have h' : t = (acc ++ bracketTailParts b, true, rest) := by
          simpa [bracketRestOpen, hb] using h.symm
        rw [h']; simp
      · have h' : bracketRestOpen (acc ++ [.literal b]) rest = some t := by
          have e : bracketRestOpen acc (.literal b :: rest) =
              bracketRestOpen (acc ++ [.literal b]) rest := by
            simp [bracketRestOpen, hb]
          rwa [e] at h
        have hle := ih (acc := acc ++ [.literal b]) h'
        have hle2 : sizeOf rest ≤ sizeOf (.literal b :: rest) := by
          simp at hle ⊢
        omega
    | _ => simp [bracketRestOpen] at h

/-- The remainder returned by `bracketRest` is no larger than
the tail after the head `.bracket` part: the boundary only
consumes parts. -/
theorem bracketRest_rest_le {parts rest : List WordPart}
    {t : List WordPart × Bool × List WordPart}
    (h : bracketRest (.bracket parts :: rest) = some t) :
    sizeOf t.2.2 ≤ sizeOf rest := by
  by_cases hopen : bracketStillOpen parts = true
  · have h' : bracketRestOpen parts rest = some t := by
      have e : bracketRest (.bracket parts :: rest) = bracketRestOpen parts rest := by
        simp [bracketRest, hopen]
      rwa [e] at h
    exact bracketRestOpen_rest_le parts h'
  · have h' : t = (parts, false, rest) := by
      have e : bracketRest (.bracket parts :: rest) = some (parts, false, rest) := by
        simp [bracketRest, hopen]
      rw [e] at h; exact (Option.some.inj h).symm
    rw [h']; simp

/-- An open class with no following parts is reported
unclosed, so callers reject instead of treating it as a
literal. -/
theorem bracketRestOpen_nil (acc : List WordPart) :
    bracketRestOpen acc [] = some (acc, false, []) := by
  rfl

/-- The length of a parts list never exceeds its `sizeOf`. -/
theorem length_le_sizeOf (ps : List WordPart) : ps.length ≤ sizeOf ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons]
    have hdecomp : sizeOf (p :: ps) = sizeOf p + 1 + sizeOf ps := by simp; omega
    omega

/-- The remainder returned by `bracketRestOpen` has no more
parts than its input parts. -/
theorem bracketRestOpen_length_le (acc : List WordPart) :
    ∀ {rest : List WordPart} {t : List WordPart × Bool × List WordPart},
      bracketRestOpen acc rest = some t → t.2.2.length ≤ rest.length := by
  intro rest
  induction rest generalizing acc with
  | nil =>
    intro t h
    have h' : t = (acc, false, []) := by simpa [bracketRestOpen] using h.symm
    rw [h']; simp
  | cons p rest ih =>
    intro t h
    cases p with
    | bracket inner =>
      have h' : bracketRestOpen (acc ++ [.bracket inner]) rest = some t := h
      have hle := ih (acc := acc ++ [.bracket inner]) h'
      simp only [List.length_cons]; omega
    | literal b =>
      by_cases hb : b.toList.getLast? = some 93
      · have h' : t = (acc ++ bracketTailParts b, true, rest) := by
          simpa [bracketRestOpen, hb] using h.symm
        rw [h']; simp
      · have h' : bracketRestOpen (acc ++ [.literal b]) rest = some t := by
          have e : bracketRestOpen acc (.literal b :: rest) =
              bracketRestOpen (acc ++ [.literal b]) rest := by
            simp [bracketRestOpen, hb]
          rwa [e] at h
        have hle := ih (acc := acc ++ [.literal b]) h'
        simp only [List.length_cons]; omega
    | _ => simp [bracketRestOpen] at h



/-- The remainder returned by `bracketRest` is strictly smaller
than the whole `.bracket parts :: rest0` input. -/
theorem bracketRest_result_lt {parts rest0 classParts : List WordPart}
    {closed : Bool} {rest : List WordPart}
    (h : bracketRest (.bracket parts :: rest0) = some (classParts, closed, rest)) :
    sizeOf rest < 1 + (1 + sizeOf parts) + sizeOf rest0 := by
  have hle : sizeOf rest ≤ sizeOf rest0 := bracketRest_rest_le h
  omega

/-- The remainder returned by `bracketRest` has no more parts
than the tail after the head `.bracket` part. -/
theorem bracketRest_length_le {parts rest : List WordPart}
    {t : List WordPart × Bool × List WordPart}
    (h : bracketRest (.bracket parts :: rest) = some t) :
    t.2.2.length ≤ rest.length := by
  by_cases hopen : bracketStillOpen parts = true
  · have h' : bracketRestOpen parts rest = some t := by
      have e : bracketRest (.bracket parts :: rest) = bracketRestOpen parts rest := by
        simp [bracketRest, hopen]
      rwa [e] at h
    exact bracketRestOpen_length_le parts h'
  · have h' : t = (parts, false, rest) := by
      have e : bracketRest (.bracket parts :: rest) = some (parts, false, rest) := by
        simp [bracketRest, hopen]
      rw [e] at h; exact (Option.some.inj h).symm
    rw [h']; simp

end BashLean.Semantics
