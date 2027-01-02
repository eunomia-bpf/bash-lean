import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# Brace expansion

The statically determined fragment of Bash 5.2 brace expansion,
`{a,b,...}` and `{x..y[..step]}`, as a pure word-list layer over the
single-word expander in `BashLean.Semantics.StaticWord`.

A brace expansion yields a *list* of words: alternatives combine with
the surrounding parts by cartesian product, and a sequence yields one
word per value. This module therefore expands a part list to a list
of byte strings, parameterized by the single-word expander (`single`)
and the part-list expander (`parts`) so it can sit below
`StaticWord` without a cycle: `expandPart` dispatches brace parts to
`expandPartWords`, and `expandPartsWords` combines the results. A
brace part that expands to no words, or a dynamic part anywhere in
the list, fails the whole expansion.

Integer sequences read signed decimal endpoints in the signed 64-bit
range. The wider endpoint digit run sets the zero-padding width (the
sign is ignored); the step's sign is ignored and a zero step is one;
the walk goes from the first endpoint toward the second without
passing it. Letter sequences walk the ASCII codes of two single
letters (mixed case included, exactly as Bash does) with the same
step rules. The parser only produces a `.sequence` part when both
endpoints are integers or single letters and the step, when present,
is an integer; anything else stays literal in the parse, so this
module need only fail closed on the values the parser admits but
this fragment cannot represent (out-of-range endpoints or steps).
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The most words one brace expansion may materialize before failing
closed. Bash itself refuses expansions over its word limit; this
bound keeps the model total on inputs like `{1..9223372036854775807}`
without depending on Bash's exact limit. -/
def braceWordBound : Nat := 4096

/-- The value of a decimal digit run, or `none` when it is empty or
contains a non-digit. -/
def decimalValue? : List UInt8 → Option Int
  | [] => none
  | bs => bs.foldl (fun acc (b : UInt8) =>
      match acc with
      | some v => if 48 ≤ b && b ≤ 57 then some (v * 10 + Int.ofNat (b.toNat - 48))
                  else none
      | none => none) (some 0)

/-- Read a signed decimal endpoint: an optional `+`/`-` followed by a
nonempty digit run. -/
def signedDecimal? : List UInt8 → Option Int
  | 43 :: bs => decimalValue? bs
  | 45 :: bs => (decimalValue? bs).map (· * -1)
  | bs => decimalValue? bs

/-- Whether an integer fits the signed 64-bit range. -/
def inI64 (n : Int) : Bool := -9223372036854775808 ≤ n && n ≤ 9223372036854775807

/-- The value of a decimal step: an optional `+`/`-` followed by a
nonempty digit run, in range. The sign is ignored; a zero step is
one. -/
def stepValue? : List UInt8 → Option Int
  | bs =>
      match signedDecimal? bs with
      | some v => if inI64 v then some (if v = 0 then 1 else Int.natAbs v) else none
      | none => none

/-- The number of decimal digits in the endpoint spelling, ignoring
an optional sign. -/
def digitRunWidth : List UInt8 → Nat
  | 43 :: bs => bs.length
  | 45 :: bs => bs.length
  | bs => bs.length

/-- Whether an endpoint spelling's digit run has a leading zero
(`01`, `-01`, `007`): padding is active exactly then. -/
def hasLeadingZero : List UInt8 → Bool
  | 43 :: 48 :: _ :: _ => true
  | 45 :: 48 :: _ :: _ => true
  | 48 :: _ :: _ => true
  | _ => false

/-- The decimal digits of a natural number, most significant first,
by fuel. Fuel above the number of digits is enough. -/
def natDigits : Nat → List Nat
  | 0 => [0]
  | n + 1 => natDigitsF (n + 2) (n + 1)
where
  natDigitsF : Nat → Nat → List Nat
    | 0, _ => [0]
    | _ + 1, 0 => [0]
    | fuel + 1, m + 1 =>
        if (m + 1) / 10 = 0 then [(m + 1) % 10]
        else natDigitsF fuel ((m + 1) / 10) ++ [(m + 1) % 10]
    termination_by fuel _ => fuel

/-- The plain decimal spelling of an integer, most significant digit
first, with a `-` prefix when negative. -/
def intDigits (n : Int) : List UInt8 :=
  let ds := (natDigits n.natAbs).map (fun d => (d + 48).toUInt8)
  if n < 0 then 45 :: ds else ds

/-- Zero-pad a byte string on the left with `48` (`0`) to width `w`,
when shorter. The sign, if any, stays outside the padding. -/
def padTo (w : Nat) : List UInt8 → List UInt8
  | bs =>
      if w ≤ bs.length then bs
      else
        match bs with
        | 45 :: rest => 45 :: List.replicate (w - 1 - rest.length) 48 ++ rest
        | _ => List.replicate (w - bs.length) 48 ++ bs

/-- Render an integer endpoint value with the sequence's padding. -/
def intRender (w : Nat) (n : Int) : List UInt8 := padTo w (intDigits n)

/-- Walk a sequence from `cur` toward `stop`, emitting `render cur`
and stepping by `step` (positive, in `dir`'s direction), until the
next value would pass `stop`. Fuel bounds the work; the sequence
fails closed when fuel runs out. -/
def seqWalk : Nat → Int → Int → Int → Bool → (Int → List UInt8) →
    Option (List (List UInt8))
  | 0, _, _, _, _, _ => none
  | fuel + 1, cur, stop, step, dir, render =>
      if (dir && cur > stop) || (!dir && cur < stop) then some []
      else
        match seqWalk fuel (if dir then cur + step else cur - step) stop step dir render with
        | none => none
        | some rest => some (render cur :: rest)

/-- Expand an integer sequence `{x..y[..step]}` to its byte strings,
or `none` when an endpoint or the step is out of range. -/
def expandIntSequence (start stop : ByteArray) (step : Option ByteArray) :
    Option (List (List UInt8)) :=
  match signedDecimal? start.toList, signedDecimal? stop.toList with
  | some a, some b =>
      if !(inI64 a) || !(inI64 b) then none
      else
        -- Padding is active only when an endpoint's digit run has a
        -- leading zero; then values are padded (sign outside) to the
        -- wider endpoint spelling, e.g. `{-01..1}` → `-01 000 001`
        -- but `{-2..2}` → `-2 -1 0 1 2`.
        let w := if hasLeadingZero start.toList || hasLeadingZero stop.toList then
          max start.toList.length stop.toList.length else 0
        match step with
        | none => seqWalk braceWordBound a b 1 (a ≤ b) (intRender w)
        | some s =>
            match stepValue? s.toList with
            | none => none
            | some st => seqWalk braceWordBound a b st (a ≤ b) (intRender w)
  | _, _ => none

/-- Whether a byte is an ASCII letter. -/
def isAsciiLetter (b : UInt8) : Bool := (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90)

/-- Expand a letter sequence `{x..y[..step]}` over ASCII codes, with
the same step rules as integer sequences. -/
def expandLetterSequence (start stop : ByteArray) (step : Option ByteArray) :
    Option (List (List UInt8)) :=
  match start.toList, stop.toList with
  | [a], [b] =>
      if !isAsciiLetter a || !isAsciiLetter b then none
      else
        let ai := Int.ofNat a.toNat
        let bi := Int.ofNat b.toNat
        match step with
        | none => seqWalk braceWordBound ai bi 1 (ai ≤ bi) (fun n => [n.toNat.toUInt8])
        | some s =>
            match stepValue? s.toList with
            | none => none
            | some st => seqWalk braceWordBound ai bi st (ai ≤ bi) (fun n => [n.toNat.toUInt8])
  | _, _ => none

/-- A letter sequence whose walk emits a byte that is not a letter:
`{Z..a}` walks through `[`, `\`, `]`, `^`, `_` and `` ` ``, and
Bash re-expands those words after the brace, so a backtick can start
a command substitution and a backslash can vanish. Such sequences
fail closed. Walks that stay within one letter case, and steps that
skip over the punctuation, emit only letters and stay accepted. -/
def letterSeqOkB (start stop : ByteArray) (step : Option ByteArray) : Bool :=
  match start.toList, stop.toList with
  | [a], [b] =>
      if isAsciiLetter a && isAsciiLetter b then
        let lo := min a.toNat b.toNat
        let hi := max a.toNat b.toNat
        let stepLen := match step with
          | none => 1
          | some s => match stepValue? s.toList with
              | some v => v.natAbs
              | none => 0
        stepLen = 0 ||
          ((List.range' lo (hi - lo + 1)).filter
            (fun n => (n - lo) % stepLen = 0)).all
            (fun n => isAsciiLetter n.toUInt8)
      else true
  | _, _ => true

def expandSequence (start stop : ByteArray) (step : Option ByteArray) :
    Option (List (List UInt8)) :=
  if !(letterSeqOkB start stop step) then none
  else if (signedDecimal? start.toList).isSome && (signedDecimal? stop.toList).isSome then
    expandIntSequence start stop step
  else if start.toList.length = 1 && stop.toList.length = 1 &&
      isAsciiLetter (start.toList.headD 0) && isAsciiLetter (stop.toList.headD 0) then
    expandLetterSequence start stop step
  else none

/-- Expand the arms of an `.alternatives` part through the word-list
expander `words`: the first two arms and each remaining arm, in
order. An arm with no parts at all (`{,b}`, `{a,}`, `{a,,b}`)
expands to one empty word; field splitting later drops empty
unquoted words, which is outside this layer. Any dynamic arm fails
the whole expansion. -/
def braceAlternatives (words : List WordPart → Option (List (List UInt8)))
    (first second : List WordPart) (rest : List (List WordPart)) :
    Option (List (List UInt8)) :=
  (first :: second :: rest).foldr (fun ps acc =>
    match words ps, acc with
    | some ws, some rest => some (ws ++ rest)
    | _, _ => none) (some [])

/-- A bare parameter whose name is followed directly by a brace group:
Bash scans the whole word for braces before any parameter expansion,
so the name runs into the group and `$V{1..1}` reads the variable
`V1`, not `V`. `${V}{1..1}` is safe, because the brace has an end. -/
def bareParamBeforeBrace : WordPart → Bool
  | .parameter (.bare (.variable _ _)) => true
  | _ => false

/-- Whether a part is a brace-expansion part. -/
def isBracePartB : WordPart → Bool
  | .alternatives _ _ _ | .sequence _ _ _ => true
  | _ => false

/-- A part list ends with a bare parameter. -/
def endsBareParam : List WordPart → Bool
  | [] => false
  | [p] => bareParamBeforeBrace p
  | _ :: ps => endsBareParam ps

-- A word containing an unquoted bare parameter directly before a
-- brace group, or at the end of an alternative with more text after
-- the group, is not statically determined: brace expansion runs
-- first, so the text the group yields joins the name (`$V{1..1}`
-- reads `V1`). Such a word fails closed instead of returning the
-- parameter-then-braces expansion. `moreAfter` records whether text
-- follows the list being checked (inside an enclosing alternative).
-- Only unquoted alternatives arms are descended into; braces do not
-- expand inside quotes.
mutual
/-- Check a part list for a bare parameter before a brace group. -/
def listBareBeforeBrace (moreAfter : Bool) : List WordPart → Bool
  | [] => false
  | p :: rest =>
      (bareParamBeforeBrace p && rest.any isBracePartB) ||
      (match p with
       | .alternatives _ _ _ => partBareBeforeBrace (moreAfter || !rest.isEmpty) p
       | _ => false) ||
      listBareBeforeBrace moreAfter rest

def partBareBeforeBrace (moreAfter : Bool) : WordPart → Bool
  | .alternatives a b rs =>
      ((endsBareParam a || endsBareParam b || rs.any endsBareParam) && moreAfter) ||
        listBareBeforeBrace moreAfter a || listBareBeforeBrace moreAfter b ||
        anyListBareBeforeBrace moreAfter rs
  | _ => false

def anyListBareBeforeBrace (moreAfter : Bool) : List (List WordPart) → Bool
  | [] => false
  | arm :: rest => listBareBeforeBrace moreAfter arm || anyListBareBeforeBrace moreAfter rest
end

def bareBeforeBrace (ps : List WordPart) : Bool := listBareBeforeBrace false ps

/-- Expand one word part to its list of byte strings. Alternatives
and sequences expand through their dedicated generators; every other
part expands through the single-word expander `single` and
contributes one word, or fails the whole list when it is dynamic. -/
def expandPartWords (single : WordPart → Option (List UInt8))
    (words : List WordPart → Option (List (List UInt8))) : WordPart → Option (List (List UInt8))
  | .alternatives first second rest => braceAlternatives words first second rest
  | .sequence start stop step => expandSequence start stop step
  | p =>
      match single p with
      | none => none
      | some bs => some [bs]

mutual
/-- A structural measure of a part: every nested part list counts
strictly less than its container. Enough fuel for
`expandPartsWordsAux`, since every recursive call is on a strictly
smaller subterm (the tail, or an `.alternatives` arm). -/
def partMeasure : WordPart → Nat
  | .alternatives a b rest =>
      1 + listMeasure a + listMeasure b +
        rest.foldr (fun arm acc => listMeasure arm + acc) 0
  | .doubleQuoted inner => 1 + listMeasure inner
  | .localized inner => 1 + listMeasure inner
  | .bracket inner => 1 + listMeasure inner
  | _ => 1

def listMeasure : List WordPart → Nat
  | [] => 0
  | p :: ps => partMeasure p + listMeasure ps
end

/-- Fuel-bounded worker for `expandPartsWords`. -/
def expandPartsWordsAux (single : WordPart → Option (List UInt8))
    (parts : List WordPart → Option (List UInt8)) (fuel : Nat) :
    List WordPart → Option (List (List UInt8))
  | [] => some [[]]
  | p :: ps => match fuel with
    | 0 => none
    | fuel + 1 =>
      match expandPartWords single (expandPartsWordsAux single parts fuel) p,
        expandPartsWordsAux single parts fuel ps with
      | some xs, some rest =>
          if xs.isEmpty || rest.isEmpty then none
          else some (xs.flatMap fun x => rest.map fun r => x ++ r)
      | _, _ => none

/-- Expand a part list to the list of byte strings the word expands
to: parts expand left to right and combine by cartesian product,
prefix parts distributing over every alternative. An empty list
expands to one empty word; a list containing a dynamic part, a
brace part that fails closed, or a brace part that expands to no
words fails the whole expansion. -/
def expandPartsWords (single : WordPart → Option (List UInt8))
    (parts : List WordPart → Option (List UInt8)) (ps : List WordPart) :
    Option (List (List UInt8)) :=
  if bareBeforeBrace ps then none
  else expandPartsWordsAux single parts (listMeasure ps + 1) ps

end BashLean.Semantics
