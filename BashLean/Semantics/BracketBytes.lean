import BashLean.Syntax.Ast

/-!
# Bracket classes read from raw pattern bytes

The byte-level reader for `[...]` classes in patterns compiled from
unquoted expansions: `bracketFromBytes` and its tail-length lemmas.
The parser-side bracket handling for case-conversion patterns lives
in `BashLean.Semantics.CaseConversion`.
-/

namespace BashLean.Semantics

open BashLean.Syntax

/-- A compiled single-character glob token: a literal byte, the
single-character wildcard, the whole-word wildcard, or a bracket
class. The bracket class keeps its raw member bytes, with the
`^`/`!` negation flag already peeled off. -/
inductive GlobTok where
  | lit (b : UInt8)
  | any
  | all
  | bracket (negated : Bool) (members : List UInt8)
  deriving Repr, DecidableEq

def bracketScan (negated : Bool) (acc : List UInt8) : List UInt8 → Option (GlobTok × List UInt8)
  | [] => none
  | b :: bs =>
    if b == 93 then some (.bracket negated acc.reverse, bs)
    else bracketScan negated (b :: acc) bs

/-- The tail returned by a successful `bracketScan` is no longer
than its input. -/
theorem bracketScan_length_le {negated : Bool} {acc l : List UInt8}
    {tok : GlobTok} {rest : List UInt8}
    (h : bracketScan negated acc l = some (tok, rest)) : rest.length ≤ l.length := by
  induction l generalizing acc with
  | nil => simp [bracketScan] at h
  | cons b bs ih =>
    simp only [bracketScan] at h
    split at h
    · injection h with hrest
      have := congrArg Prod.snd hrest
      simp at this
      subst this
      simp
    · have := ih h
      simp only [List.length_cons]
      omega

/-- Read a bracket class body after the opening `[` and any
negation flag. The first byte is a member even when it is `]`;
an empty class rejects. -/
def bracketBody (negated : Bool) : List UInt8 → Option (GlobTok × List UInt8)
  | [] => none
  | b :: bs =>
    if b == 93 then none
    else bracketScan negated [b] bs

/-- The tail returned by a successful `bracketBody` is no longer
than its input. -/
theorem bracketBody_length_le {negated : Bool} {l : List UInt8}
    {tok : GlobTok} {rest : List UInt8}
    (h : bracketBody negated l = some (tok, rest)) : rest.length ≤ l.length := by
  cases l with
  | nil => simp [bracketBody] at h
  | cons b bs =>
    simp only [bracketBody] at h
    split at h
    · simp at h
    · have := bracketScan_length_le h
      simp only [List.length_cons]
      omega

/-- Read a `[...]` class from raw bytes. Returns `none` when the class
is unterminated or empty. -/
def bracketFromBytes : List UInt8 → Option (GlobTok × List UInt8)
  | [] => none
  | b :: bs =>
    if b == 93 then none
    else if b == 94 || b == 33 then bracketBody true bs
    else bracketBody false (b :: bs)

/-- The tail returned by a successful `bracketFromBytes` is no longer
than its input. -/
theorem bracketFromBytes_length_le {bs : List UInt8} {tok : GlobTok} {rest : List UInt8}
    (h : bracketFromBytes bs = some (tok, rest)) : rest.length ≤ bs.length := by
  cases bs with
  | nil => simp [bracketFromBytes] at h
  | cons b bs' =>
    simp only [bracketFromBytes] at h
    split at h
    · simp at h
    · split at h
      · have := bracketBody_length_le h
        simp only [List.length_cons]
        omega
      · have := bracketBody_length_le h
        simp only [List.length_cons]
        omega


end BashLean.Semantics
