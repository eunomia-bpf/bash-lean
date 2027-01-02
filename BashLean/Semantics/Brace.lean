import BashLean.Parser.Parser
/-!
# Brace expansion sequences

The pure sequence generation behind `{x..y[..step]}`: integer and
single-letter ranges, with Bash 5.2 padding, direction and step rules.

Integer endpoints are decimal: a leading `+` or `-` is a sign, and
leading zeroes pad every element to the longer endpoint digit width,
ignoring the sign. Letter endpoints are single characters stepped
through the whole character range. The step's sign is ignored and a
zero step is one. The sequence walks from the first endpoint toward
the second, never passing it. A non-integer, multi-character or
non-character endpoint, and a step that is not an integer, reject.

Generation is bounded by a fuel on the number of elements, so a huge
range such as `{1..100000000}` rejects instead of materialising the
list. `BashLean.Semantics.StaticWord` combines these elements with
alternatives and the surrounding parts of a word.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser

/-- The digit characters of an integer spelling, after an optional sign. -/
def intDigits (s : String) : Option String :=
  match s.toList with
  | [] => none
  | c :: rest =>
    if c == '+' || c == '-' then
      if rest.isEmpty || !rest.all Char.isDigit then none
      else some (String.ofList rest)
    else if s.toList.all Char.isDigit then some s
    else none

/-- The value of a decimal integer spelling. -/
def intValue? (s : String) : Option Int :=
  match intDigits s with
  | none => none
  | some digits =>
    let mag := digits.toList.foldl (fun acc d => acc * 10 + (d.toNat - 48 : Nat)) 0
    some (if s.toList.head? == some '-' then -((mag : Int)) else (mag : Int))

/-- The padding width for an integer sequence: the longer digit run of
the two endpoints, so every element is zero-padded to that width. -/
def padWidth (a b : String) : Nat :=
  max (intDigits a |>.map String.length |>.getD 0)
      (intDigits b |>.map String.length |>.getD 0)

/-- Render an integer element of a sequence, zero-padded to `width`
digits and carrying a minus sign when negative. -/
def renderInt (width : Nat) (n : Int) : String :=
  let digits := toString (if n < 0 then -n else n)
  let pad := List.replicate (width - digits.length) '0'
  (if n < 0 then "-" else "") ++ String.ofList (pad ++ digits.toList)

/-- A letter endpoint: exactly one alphabetic character. -/
def singleLetter? (s : String) : Option Char :=
  match s.toList with
  | [c] => if c.isAlpha then some c else none
  | _ => none

/-- The step of a sequence: an integer, its sign ignored, and zero is one. -/
def stepValue? (step : Option ByteArray) : Option Nat :=
  match step with
  | none => some 1
  | some b =>
    match String.fromUTF8? b with
    | some s => (intValue? s).map fun v => if v = 0 then 1 else v.natAbs
    | none => none

/-- Generate the elements of an integer sequence from `start` toward
`stop` by `step`, bounded by `fuel` generated elements. -/
def intSequenceAux (width fuel : Nat) (step : Nat) (start stop : Int) :
    Option (List String) :=
  if fuel = 0 then none
  else if start = stop then some [renderInt width start]
  else if start < stop then
    if start + (step : Int) > stop then some [renderInt width start]
    else (intSequenceAux width (fuel - 1) step (start + (step : Int)) stop).map
      fun rest => renderInt width start :: rest
  else
    if start - (step : Int) < stop then some [renderInt width start]
    else (intSequenceAux width (fuel - 1) step (start - (step : Int)) stop).map
      fun rest => renderInt width start :: rest

/-- Generate the elements of a letter sequence from `start` toward
`stop` by `step`, bounded by `fuel` generated elements. -/
def letterSequenceAux (fuel step : Nat) (start stop : Char) :
    Option (List String) :=
  if fuel = 0 then none
  else if start = stop then some [String.ofList [start]]
  else if start < stop then
    if start.toNat + step > stop.toNat then some [String.ofList [start]]
    else (letterSequenceAux (fuel - 1) step (Char.ofNat (start.toNat + step)) stop).map
      fun rest => String.ofList [start] :: rest
  else
    if start.toNat - step < stop.toNat then some [String.ofList [start]]
    else (letterSequenceAux (fuel - 1) step (Char.ofNat (start.toNat - step)) stop).map
      fun rest => String.ofList [start] :: rest

/-- Expand a sequence part `{x..y[..step]}` to its element spellings. -/
def expandSequence (start stop : ByteArray) (step : Option ByteArray) :
    Option (List String) :=
  match String.fromUTF8? start, String.fromUTF8? stop, stepValue? step with
  | some a, some b, some step =>
    match intValue? a, intValue? b with
    | some lo, some hi => intSequenceAux (padWidth a b) 1024 step lo hi
    | none, none =>
      match singleLetter? a, singleLetter? b with
      | some lo, some hi => letterSequenceAux 1024 step lo hi
      | _, _ => none
    | _, _ => none
  | _, _, _ => none

mutual
/-- The words a single brace part expands to, given a single-part
expander `f`. Alternatives expand each arm through `expandWordList?`
and concatenate; sequences through `expandSequence`. Any other part
contributes its single expansion. -/
def bracePartWords? (f : WordPart → Option (List UInt8)) : WordPart →
    Option (List (List UInt8))
  | .alternatives a b rest =>
    (expandWordList? f a).bind fun first =>
    (expandWordList? f b).bind fun second =>
    (rest.foldr (fun ps acc =>
      (expandWordList? f ps).bind fun one => acc.map (one ++ ·))
      (some (first ++ second)))
  | .sequence a b step =>
    (expandSequence a b step).map fun elems =>
      elems.map fun e => e.toUTF8.toList
  | p => (f p).map (· :: [])
termination_by p => sizeOf p

/-- Expand a list of word parts to the list of words Bash would
produce: a brace part contributes its generated words in turn, each
combined with the expansions of the surrounding parts, so nested
braces take the Cartesian product in order. `none` when any part is
dynamic or any brace part fails to expand. -/
def expandWordList? (f : WordPart → Option (List UInt8)) :
    List WordPart → Option (List (List UInt8))
  | [] => some [[]]
  | p :: ps =>
    match bracePartWords? f p with
    | none => none
    | some heads =>
      match expandWordList? f ps with
      | none => none
      | some tails =>
        some (heads.flatMap fun h => tails.map fun t => h ++ t)
termination_by ps => sizeOf ps
end

end BashLean.Semantics
