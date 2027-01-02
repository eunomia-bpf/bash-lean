import BashLean.Parser.Parser
import BashLean.OS.Env
import BashLean.Semantics.StaticWord

/-!
# Brace expansion

The statically determined fragment of brace expansion: the alternatives
`{a,b,...}` and the integer and single-letter sequences
`{x..y[..step]}` produced by the parser as `WordPart.alternatives` and
`WordPart.sequence`. A brace expansion yields a list of words, so this
module expands a whole word to a list of byte strings by expanding parts
left to right and combining each part's alternatives with the results so
far (prefix parts distribute over every alternative, and a brace part
multiplies the result list). `StaticWord.staticWord?` keeps the single
result only when the whole word expands to exactly one word, matching the
single-word contract its callers rely on.

Integer endpoints are decimal, with an optional sign; a leading zero in
an endpoint or in the step pads every value to the widest endpoint digit
count, and a value's sign is always written. A descending range counts
down. The step is taken by absolute value, so its sign is ignored and a
zero step means one, as Bash 5.2 does. Letter endpoints are single
ASCII letters (the parser's guard also admits non-ASCII single
characters, which fail closed here) and step through the ASCII code
order in either direction. Everything else — non-integer endpoints, a
step that is not a signed decimal integer, a sequence the parser did not
recognise, or any part that `expandParts` rejects — fails closed with
`none` rather than being approximated. Nested braces inside alternatives
expand recursively through the same entry point.

The parser produces brace parts only in unquoted word contexts, so no
quoting distinction is needed here: alternatives are expanded exactly
as unquoted parts, and a `doubleQuoted` part never contains one.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- A signed decimal integer read from a byte string: an optional sign
followed by at least one digit, nothing else. -/
def signedDec? : List UInt8 → Option Int
  | [] => none
  | b :: rest =>
    let (neg, digits) := if b == 43 || b == 45 then (b == 45, rest) else (false, b :: rest)
    if digits.isEmpty || !digits.all (fun d => 48 ≤ d && d ≤ 57) then none
    else some (if neg then
      -((digits.foldl (fun acc d => acc * 10 + (d.toNat - 48 : Int)) 0)) else
      (digits.foldl (fun acc d => acc * 10 + (d.toNat - 48 : Int)) 0))

/-- The digit count of an endpoint's magnitude spelling, excluding its
sign. -/
def endpointDigits : List UInt8 → Nat
  | [] => 0
  | b :: rest => if b == 43 || b == 45 then endpointDigits rest else (rest.length + 1)

/-- Does an endpoint's magnitude spelling begin with a zero, with more
digits to follow? Such an endpoint pads every value in the sequence to
the wider endpoint width; without one, values render unpadded. -/
def leadingZero (bs : List UInt8) : Bool :=
  let digits := match bs with
    | b :: rest => if b == 43 || b == 45 then rest else bs
    | [] => bs
  digits.length > 1 && digits.head? == some 48

/-- Render `n` in decimal, zero-padded so the whole spelling (sign
included) is at least `width` characters long, as Bash pads a sequence
whose endpoint has a leading zero to the longest endpoint spelling. -/
def paddedDec (width : Nat) (n : Int) : List UInt8 :=
  let digits := toString (Int.natAbs n) |>.toUTF8.toList
  let magWidth := if n < 0 then width - 1 else width
  let pad := List.replicate (magWidth - digits.length) 48
  (if n < 0 then [45] else []) ++ pad ++ digits

/-- The step of a sequence: an absent step is one, and a step that is
not a signed decimal integer rejects the sequence. Zero means one and
the sign is ignored, as in Bash. -/
def stepValue? : Option ByteArray → Option Nat
  | none => some 1
  | some s =>
    match signedDec? s.toList with
    | none => none
    | some v => some (if Int.natAbs v == 0 then 1 else Int.natAbs v)

/-- Fuelled integer range; the fuel is the distance between the ends, so
the recursion is structural and a zero step stops immediately. -/
def intRangeAux (fuel : Nat) (step : Nat) (start stop : Int) : List Int :=
  match fuel with
  | 0 => [start]
  | fuel + 1 =>
    if step == 0 then [start]
    else if start ≤ stop then
      if start + (step : Int) ≤ stop then
        start :: intRangeAux fuel step (start + (step : Int)) stop
      else [start]
    else if start - (step : Int) ≥ stop then
      start :: intRangeAux fuel step (start - (step : Int)) stop
    else [start]

/-- The values of an integer sequence from `start` to `stop` stepping
by `step`, including `stop` when it is reached. -/
def intRange (step : Nat) (start stop : Int) : List Int :=
  intRangeAux (Int.natAbs (stop - start) + 1) step start stop

/-- The values of a letter sequence from `start` to `stop` stepping by
`step`, in ASCII code order in either direction. -/
def letterRange (step : Nat) (start stop : Nat) : List Nat :=
  (intRange step start stop).map Int.toNat

/-- The byte strings produced by an integer or letter sequence, or
`none` when an endpoint or the step is not a statically determined
signed decimal integer, or when a letter endpoint is not a single ASCII
letter. Integer sequences pad to the wider endpoint digit count. -/
def expandSequence (start stop : ByteArray) (step : Option ByteArray) :
    Option (List (List UInt8)) :=
  match signedDec? start.toList, signedDec? stop.toList with
  | some lo, some hi =>
    match stepValue? step with
    | some step =>
      let width := if leadingZero start.toList || leadingZero stop.toList then
        Nat.max start.toList.length stop.toList.length else 1
      some ((intRange step lo hi).map (paddedDec width))
    | none => none
  | _, _ =>
    match String.fromUTF8? start, String.fromUTF8? stop with
    | some a, some b =>
      match a.toList, b.toList with
      | [ca], [cb] =>
        if ca.isAlpha && cb.isAlpha && ca.toNat < 128 && cb.toNat < 128 then
          match stepValue? step with
          | some step => some ((letterRange step ca.toNat cb.toNat).map (fun n => [n.toUInt8]))
          | none => none
        else none
      | _, _ => none
    | _, _ => none

mutual
/-- Expand one part to a list of byte strings: the brace parts expand
to their alternatives, and every other part expands as the existing
single-word fragment. -/
def expandPartWords (env : Env) : WordPart → Option (List (List UInt8))
  | .alternatives first second rest =>
    match expandPartsWords env first, expandPartsWords env second with
    | some a, some b =>
      match expandPartsWordsList env rest with
      | some alts => some (a ++ b ++ alts)
      | none => none
    | _, _ => none
  | .sequence start stop step => expandSequence start stop step
  | p =>
    match expandPart env p with
    | some v => some [v]
    | none => none
termination_by p => sizeOf p

/-- Expand a list of alternatives, concatenating each one's word lists. -/
def expandPartsWordsList (env : Env) : List (List WordPart) → Option (List (List UInt8))
  | [] => some []
  | ps :: rest =>
    match expandPartsWords env ps, expandPartsWordsList env rest with
    | some a, some b => some (a ++ b)
    | _, _ => none
termination_by alts => sizeOf alts

/-- Expand a list of parts to a list of words, distributing each part's
alternatives over the results so far. -/
def expandPartsWords (env : Env) : List WordPart → Option (List (List UInt8))
  | [] => some [[]]
  | p :: ps =>
    match expandPartWords env p with
    | none => none
    | some alts =>
      match expandPartsWords env ps with
      | none => none
      | some rest =>
        some (alts.flatMap fun a => rest.map fun r => a ++ r)
termination_by ps => sizeOf ps
end

/-- Expand a whole word to its brace-expanded list of byte strings, or
`none` when any part is dynamic. -/
def braceWords? (env : Env) (parts : List WordPart) : Option (List (List UInt8)) :=
  expandPartsWords env parts

/-- Expand a statically determined word to bytes, or `none` when any part
is dynamic. Quote removal is exact: quotes are consumed by the case
analysis, backslash escapes keep the escaped byte, and `literal` payloads
are already post-parse. Brace expansion yields a list of words, so the
single word is kept only when the whole word expands to exactly one word;
a brace part that expands to several words rejects the word. -/
def staticWord? (env : Env) (w : Word) : Option (List UInt8) :=
  match braceWords? env w.parts with
  | some [v] => some v
  | _ => none

/-- The same expansion decoded as a UTF-8 string, or `none` when the word
is dynamic or its expansion is not valid UTF-8. -/
def staticString? (env : Env) (w : Word) : Option String :=
  (staticWord? env w).bind fun bytes => String.fromUTF8? (List.toByteArray bytes)

end BashLean.Semantics
