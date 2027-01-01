import BashLean.Semantics.CaseConversion
import BashLean.OS.Env

/-!
# Substring and `@`-transform expansion

The pure core of two more statically determined parameter fragments:
`${NAME:offset[:length]}` and `${NAME@U}`, `${NAME@L}`, `${NAME@u}`,
`${NAME@Q}`.

Substring bounds are integer literals, expanded recursively by
`expandSubstring` and read here as an optional sign followed by
digits with surrounding blanks; a leading zero makes the digits
octal. Bash evaluates the bounds as arithmetic, so the fragment
rejects anything that is not such a literal: variables, operators,
bases. A negative offset counts back from the end of the value
(and past the start gives the empty string); a negative length
drops that many characters from the end; a stop before the start
is an error, rejected with `none` rather than approximated.
Indices count characters of the UTF-8 value.

The transforms reuse the bytewise case maps of
`BashLean.Semantics.CaseConversion`: `@U` and `@L` convert every
character, `@u` only the first when it is a lowercase letter. `@Q` re-quotes the value the way
GNU Bash 5.2 does in a UTF-8 locale: when every byte is printable
ASCII or part of a valid UTF-8 sequence, the value is single-quoted
with each embedded quote becoming `'\''`, dropping the opening
quote when the value starts with a quote and the closing quote
when it ends with one; otherwise the value is emitted as `$'…'`
with the named escapes `\\`, `\'`, `\a`, `\b`, `\e`, `\f`, `\n`,
`\r`, `\t`, `\v` and three-digit octal escapes for every other
non-printable byte. The other transforms (`@E`, `@P`, `@A`, `@a`,
`@K`, `@k`) have no such pure form in this fragment and are
rejected by the caller.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Whitespace Bash's arithmetic reader skips around a bound: space
and tab. -/
def boundBlank (b : UInt8) : Bool := b == 32 || b == 9

/-- The bytes of `bs` with leading blanks removed. -/
def dropBlanks : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if boundBlank b then dropBlanks bs else b :: bs

/-- The bytes of `bs` with trailing blanks removed. -/
def dropTrailingBlanks : List UInt8 → List UInt8
  | [] => []
  | [b] => if boundBlank b then [] else [b]
  | b :: b' :: rest =>
    if boundBlank b' then dropTrailingBlanks (b :: rest) else b :: dropTrailingBlanks (b' :: rest)

/-- The bytes of `bs` with leading and trailing blanks removed. -/
def trimBlanks (bs : List UInt8) : List UInt8 := dropTrailingBlanks (dropBlanks bs)

/-- Read a decimal digit byte as its value, or `none`. -/
def digitVal? (b : UInt8) : Option Nat :=
  if 48 ≤ b.toNat && b.toNat ≤ 57 then some (b.toNat - 48) else none

/-- Whether every byte of `bs` is a decimal digit. -/
def allDigits : List UInt8 → Bool
  | [] => true
  | b :: bs => (digitVal? b).isSome && allDigits bs

/-- The value of a nonempty all-digit run in base `base`,
saturating oversized magnitudes at `cap` instead of rejecting
them, so an out-of-range bound behaves like Bash's largest value
— far past the end of any value. A non-digit byte, or a digit
outside the base, rejects the whole run. -/
def digitsToNatSat (base cap : Nat) : List UInt8 → Option Nat
  | [] => none
  | [b] =>
    match digitVal? b with
    | none => none
    | some d => if d ≥ base then none else some (min d cap)
  | b :: bs =>
    match digitVal? b with
    | none => none
    | some d =>
      if d ≥ base then none
      else
        match digitsToNatSat base cap bs with
        | none => none
        | some n => some (min (d * base ^ bs.length + n) cap)
termination_by bs => bs.length
decreasing_by simp

/-- Parse an integer literal in the form Bash's arithmetic reader
accepts for a substring bound: surrounding blanks, an optional
sign, and digits. A leading zero makes the digits octal, so an
`8` or `9` in an octal literal rejects the bound, as Bash does.
An empty operand is zero — the callers reject a syntactically
empty offset before expanding it, as Bash reports a bad
substitution there, while an empty length or an expansion that
yields nothing is zero. The value is saturated at `cap` in
magnitude. -/
def parseBound (cap : Nat) (bs : List UInt8) : Option Int :=
  match trimBlanks bs with
  | [] => some 0
    | b :: rest =>
      match digitVal? b with
      | some _ =>
        if b == 48 && !rest.isEmpty && allDigits rest then
          match digitsToNatSat 8 cap (b :: rest) with
          | none => none
          | some n => some n
        else
          match digitsToNatSat 10 cap (b :: rest) with
          | none => none
          | some n => some n
      | none =>
        if b == 43 then
          match rest with
          | [] => none
          | c :: cs =>
            if c == 48 && !cs.isEmpty && allDigits cs then
              match digitsToNatSat 8 cap (c :: cs) with
              | none => none
              | some n => some n
            else
              match digitsToNatSat 10 cap (c :: cs) with
              | none => none
              | some n => some n
        else if b == 45 then
          match rest with
          | [] => none
          | c :: cs =>
            if c == 48 && !cs.isEmpty && allDigits cs then
              match digitsToNatSat 8 cap (c :: cs) with
              | none => none
              | some n => some (-n : Int)
            else
              match digitsToNatSat 10 cap (c :: cs) with
              | none => none
              | some n => some (-n : Int)
        else none

/-- Take the first `n` characters of `bs`, counting a UTF-8
character as one unit. A continuation byte is never a boundary,
so an incomplete trailing sequence is kept whole when it starts
inside the taken prefix. -/
def takeChars : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | _, [] => []
  | n + 1, b :: bs =>
    if 128 ≤ b.toNat && b.toNat ≤ 191 then b :: takeChars n bs
    else if b < 128 then b :: takeChars n bs
    else
      match bs with
      | [] => [b]
      | b' :: bs' =>
        if 128 ≤ b'.toNat && b'.toNat ≤ 191 then b :: b' :: takeChars n bs'
        else b :: takeChars n bs

/-- Drop the first `n` characters of `bs`. -/
def dropChars : Nat → List UInt8 → List UInt8
  | 0, bs => bs
  | _, [] => []
  | n + 1, b :: bs =>
    if 128 ≤ b.toNat && b.toNat ≤ 191 then dropChars n (b :: bs)
    else if b < 128 then dropChars n bs
    else
      match bs with
      | [] => []
      | b' :: bs' =>
        if 128 ≤ b'.toNat && b'.toNat ≤ 191 then dropChars n bs'
        else dropChars n bs

/-- The character length of `bs`: bytes that do not open a UTF-8
continuation. -/
def charLen : List UInt8 → Nat
  | [] => 0
  | b :: bs => (if 128 ≤ b.toNat && b.toNat ≤ 191 then 0 else 1) + charLen bs

/-- The start index of `${NAME:offset}` in a value of character
length `len`: a negative offset counts back from the end. An
offset before the start gives a negative start, which the caller
reports as empty. -/
def substringStart (offset : Int) (len : Nat) : Int :=
  if offset < 0 then offset + len else offset

/-- The stop index of `${NAME:offset:length}` in a value of
character length `len`: a negative length drops that many
characters from the end, a nonnegative length extends from the
start. -/
def substringStop (start : Nat) (length : Int) (len : Nat) : Int :=
  if length < 0 then length + len else start + length

/-- Expand `${NAME:offset[:length]}` over the character list of
`value`. A start past the end, or before the beginning, gives
the empty string. `none` when the stop would fall before the
start — Bash reports `substring expression < 0` there and
expands nothing. -/
def substringBytes (value : List UInt8) (offset length : Option Int) : Option (List UInt8) :=
  let len := charLen value
  match offset with
  | none => none
  | some off =>
    let start := substringStart off len
    if start < 0 || len < start then some []
    else
      match length with
      | none => some (dropChars (Int.toNat start) value)
      | some lng =>
        let stop := substringStop (Int.toNat start) lng len
        if stop < start then none
        else if stop = start then some []
        else some (dropChars (Int.toNat start) (takeChars (Int.toNat stop) value))

/-- The expansion of `${NAME@U}` / `${NAME@L}`: every character
converts. -/
def applyUpperAll (v : List UInt8) : List UInt8 := upperChar v

/-- The expansion of `${NAME@L}`: every character lowercases. -/
def applyLowerAll (v : List UInt8) : List UInt8 := lowerChar v

/-- Whether `bs` opens with a letter Bash's `@u` can uppercase:
an ASCII lowercase letter, or a Latin-1 lowercase pair. -/
def upperFirstTarget? : List UInt8 → Bool
  | [] => false
  | b :: bs =>
    if (upperByte b).isSome then true
    else match bs with
      | [] => false
      | b' :: _ => latin1Lead b && latin1Lower? b'

/-- The expansion of `${NAME@u}`: only the first character
uppercases, and only when it is a lowercase letter. -/
def applyUpperFirst (v : List UInt8) : List UInt8 :=
  if upperFirstTarget? v then
    match upperOne v with | (head, rest) => head ++ rest
  else v

/-- Whether `bs` is a valid UTF-8 encoding: every continuation
byte follows a lead byte with enough continuations, and no
overlong, surrogate or out-of-range sequence occurs. -/
def utf8Valid : List UInt8 → Bool
  | [] => true
  | b :: bs =>
    if b < 128 then utf8Valid bs
    else if 194 ≤ b.toNat && b.toNat ≤ 223 then
      match bs with
      | b' :: rest => (128 ≤ b'.toNat && b'.toNat ≤ 191) && utf8Valid rest
      | [] => false
    else if 224 ≤ b.toNat && b.toNat ≤ 239 then
      match bs with
      | b' :: rest =>
        (128 ≤ b'.toNat && b'.toNat ≤ 191) &&
          match rest with
          | b'' :: rest' => (128 ≤ b''.toNat && b''.toNat ≤ 191) && utf8Valid rest'
          | [] => false
      | [] => false
    else if 240 ≤ b.toNat && b.toNat ≤ 244 then
      match bs with
      | b' :: rest =>
        (128 ≤ b'.toNat && b'.toNat ≤ 191) &&
          match rest with
          | b'' :: rest' =>
            (128 ≤ b''.toNat && b''.toNat ≤ 191) &&
              match rest' with
              | b''' :: rest'' => (128 ≤ b'''.toNat && b'''.toNat ≤ 191) && utf8Valid rest''
              | [] => false
          | [] => false
      | [] => false
    else false

/-- Whether every byte of `bs` is printable ASCII. -/
def allPrintableAscii : List UInt8 → Bool
  | [] => true
  | b :: bs => (32 ≤ b.toNat && b.toNat ≤ 126) && allPrintableAscii bs

/-- Whether `bs` re-quotes in single-quote form: every byte is
printable ASCII, or `bs` is valid UTF-8 with no control byte
(below 32 or 127). -/
def singleQuoteOk (bs : List UInt8) : Bool :=
  allPrintableAscii bs ||
    (utf8Valid bs && !(bs.any (fun b => b < 32 || b == 127)))

/-- The single-quote re-quoting of `bs`, without the wrapping
quotes: each quote becomes `'\''`. -/
def quoteBody : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if b == 39 then [39, 92, 39, 39] ++ quoteBody bs else b :: quoteBody bs

/-- Whether `bs` starts with a quote byte. -/
def startsQuote : List UInt8 → Bool
  | 39 :: _ => true
  | _ => false

/-- Whether `bs` ends with a quote byte. -/
def endsQuote : List UInt8 → Bool
  | [] => false
  | [b] => b == 39
  | _ :: b :: rest => endsQuote (b :: rest)

/-- Single-quote re-quoting: quote the body, then add the opening
quote unless the value starts with a quote and the closing quote
unless it ends with one. A value that is a single quote byte
re-quotes as the bare escape `\'`, which the two drops would
leave as the empty body. -/
def quoteSingle (bs : List UInt8) : List UInt8 :=
  if bs == [39] then [92, 39]
  else (if startsQuote bs then [] else [39]) ++ quoteBody bs ++
    (if endsQuote bs then [] else [39])

/-- The two-byte ANSI-C escape for a byte, or `none` when the byte
has no named escape. -/
def ansiNamed (b : UInt8) : Option (List UInt8) :=
  match b with
  | 92 => some [92, 92]
  | 39 => some [92, 39]
  | 7 => some [92, 97]
  | 8 => some [92, 98]
  | 27 => some [92, 101]
  | 12 => some [92, 102]
  | 10 => some [92, 110]
  | 13 => some [92, 114]
  | 9 => some [92, 116]
  | 11 => some [92, 118]
  | _ => none

/-- The three-digit octal escape of a byte: `\` followed by three
decimal digits. -/
def octalEscape (b : UInt8) : List UInt8 :=
  [92, 48 + (b.toNat / 100).toUInt8, 48 + ((b.toNat / 10) % 10).toUInt8,
    48 + (b.toNat % 10).toUInt8]

/-- The `$'…'` re-quoting of `bs`: printable bytes stay, named
escapes use their two-byte form, and every other byte becomes a
three-digit octal escape. -/
def quoteAnsi : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
    if 32 ≤ b.toNat && b.toNat ≤ 126 then
      match ansiNamed b with
      | some esc => esc ++ quoteAnsi bs
      | none => b :: quoteAnsi bs
    else
      match ansiNamed b with
      | some esc => esc ++ quoteAnsi bs
      | none => octalEscape b ++ quoteAnsi bs

/-- The expansion of `${NAME@Q}`: single-quote re-quoting when the
value is all printable ASCII or valid UTF-8, `$'…'` re-quoting
otherwise. -/
def quoteValue (bs : List UInt8) : List UInt8 :=
  if singleQuoteOk bs then quoteSingle bs else [36, 39] ++ quoteAnsi bs ++ [39]

end BashLean.Semantics
