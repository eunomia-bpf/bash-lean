import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# Parameter transforms

The statically determined `${NAME@…}` transforms on plain named
variables: the case transforms `@U`, `@L` and `@u` (in
`BashLean.Semantics.CaseConversion`), the history-escape transform
`@E`, and the re-quoting transforms `@Q`, `@K`, `@k` and `@A`.

`@E` decodes ANSI-C escape sequences in the value, as in a `$'…'`
string, except that a decoded NUL ends the result, matching Bash's
handling of NUL bytes. `@Q`, `@K` and `@k` all re-quote the value
with the same bytewise quoting, and `@A` prefixes that quoting with
`NAME=`.

All of these are bytewise: no locale or shell state is consulted, so
arbitrary bytes in the value are admitted. The remaining transforms
depend on shell state `Env` does not carry (`@P` on the prompt, `@a`
on the variable's attributes) and stay rejected.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Whether `b` is a hex digit. -/
def isHexDigit (b : UInt8) : Bool :=
  (48 ≤ b.toNat && b.toNat ≤ 57) || (97 ≤ b.toNat && b.toNat ≤ 102)
    || (65 ≤ b.toNat && b.toNat ≤ 70)

/-- The value of a hex digit, or `none` for any other byte. -/
def hexVal? (b : UInt8) : Option Nat :=
  if 48 ≤ b.toNat && b.toNat ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b.toNat && b.toNat ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b.toNat && b.toNat ≤ 70 then some (b.toNat - 55)
  else none

/-- Consume up to `n` hex digits from `bs`, accumulating their value.
Returns the value seen and the unconsumed rest. -/
def takeHexFuel : Nat → Nat → List UInt8 → Nat × List UInt8
  | 0, acc, rest => (acc, rest)
  | fuel + 1, acc, b :: rest =>
    match hexVal? b with
    | some d => takeHexFuel fuel (acc * 16 + d) rest
    | none => (acc, b :: rest)
  | _fuel + 1, acc, [] => (acc, [])

/-- Consume up to `n` hex digits, reporting whether any were present. -/
def takeHex (n : Nat) (bs : List UInt8) : Option Nat × List UInt8 :=
  let (v, rest) := takeHexFuel n 0 bs
  if rest.length < bs.length then (some v, rest) else (none, bs)

/-- Consume up to three octal digits from the head of `bs`, accumulating
their value. Returns the value and the unconsumed rest. -/
def takeOctalFuel : Nat → Nat → List UInt8 → Nat × List UInt8
  | 0, acc, rest => (acc, rest)
  | fuel + 1, acc, b :: rest =>
    if 48 ≤ b.toNat && b.toNat ≤ 55 then takeOctalFuel fuel (acc * 8 + (b.toNat - 48)) rest
    else (acc, b :: rest)
  | _fuel + 1, acc, [] => (acc, [])
/-- The value of the longest run of up to three octal digits at the
head of `bs`, and the unconsumed rest; `none` when the head is not an
octal digit. -/
def takeOctal (bs : List UInt8) : Option Nat × List UInt8 :=
  let (v, rest) := takeOctalFuel 3 0 bs
  if rest.length < bs.length then (some v, rest) else (none, bs)

/-- The three-digit octal digits of a byte value, most significant first. -/
def octDigit (d : Nat) : UInt8 := (48 + d).toUInt8

def octal3 (n : Nat) : List UInt8 := [octDigit (n / 64), octDigit ((n / 8) % 8), octDigit (n % 8)]

/-- Encode a value as UTF-8 bytes, generalising to any 32-bit value
the way Bash does: the value is written with as many 6-bit groups as
its magnitude needs, so values above `U+10FFFF` produce overlong
forms and values above `U+7FFFFFFF` lose the high bit, as Bash's
32-bit accumulator does. -/
def utf8Encode : Nat → List UInt8
  | n =>
    let n := n % 2147483648
    if n < 128 then [n.toUInt8]
    else if n < 2048 then [0xC0.toUInt8 + (n / 64).toUInt8, 0x80.toUInt8 + (n % 64).toUInt8]
    else if n < 65536 then
      [0xE0.toUInt8 + (n / 4096).toUInt8, 0x80.toUInt8 + ((n / 64) % 64).toUInt8,
       0x80.toUInt8 + (n % 64).toUInt8]
    else if n < 0x200000 then
      [0xF0.toUInt8 + (n / 262144).toUInt8, 0x80.toUInt8 + ((n / 4096) % 64).toUInt8,
       0x80.toUInt8 + ((n / 64) % 64).toUInt8, 0x80.toUInt8 + (n % 64).toUInt8]
    else if n < 0x10000000 then
      [0xF8.toUInt8 + (n / 16777216).toUInt8, 0x80.toUInt8 + ((n / 262144) % 64).toUInt8,
       0x80.toUInt8 + ((n / 4096) % 64).toUInt8, 0x80.toUInt8 + ((n / 64) % 64).toUInt8,
       0x80.toUInt8 + (n % 64).toUInt8]
    else
      [0xFC.toUInt8 + (n / 1073741824).toUInt8, 0x80.toUInt8 + ((n / 16777216) % 64).toUInt8,
       0x80.toUInt8 + ((n / 262144) % 64).toUInt8, 0x80.toUInt8 + ((n / 4096) % 64).toUInt8,
       0x80.toUInt8 + ((n / 64) % 64).toUInt8, 0x80.toUInt8 + (n % 64).toUInt8]

/-- Decode one `$'…'` escape after the backslash. On success returns
the decoded bytes and the rest; on failure returns `none` with the
input unchanged, so the caller emits the backslash literally. A NUL
decodes to the empty list, ending the result. -/
def escapeAfter : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    match b with
    | 97 => some ([7], rest)
    | 98 => some ([8], rest)
    | 101 => some ([27], rest)
    | 102 => some ([12], rest)
    | 110 => some ([10], rest)
    | 114 => some ([13], rest)
    | 116 => some ([9], rest)
    | 118 => some ([11], rest)
    | 92 => some ([92], rest)
    | 39 => some ([39], rest)
    | 63 => some ([63], rest)
    | 120 =>
      let (v, rest') := takeHex 2 rest
      match v with
      | some n => some (if n == 0 then [] else [n.toUInt8], rest')
      | none => none
    | 117 | 85 =>
      let (v, rest') := takeHex (if b == 117 then 4 else 8) rest
      match v with
      | some n => some (if n == 0 then [] else utf8Encode n, rest')
      | none => none
    | 99 =>
      match rest with
      | [] => none
      | c :: rest' => some ([if c == 63 then 127 else (c.toNat % 32).toUInt8], rest')
    | _ =>
      if 48 ≤ b.toNat && b.toNat ≤ 55 then
        let (v, rest') := takeOctal (b :: rest)
        match v with
        | some n => some (if n == 0 then [] else [n.toUInt8], rest')
        | none => none
      else none

/-- Decode the ANSI-C escapes in `bs` for `${NAME@E}`, with fuel. A lone
trailing backslash and escapes with no digit are kept literally.
Decoding stops at the first decoded NUL. -/
def decodeEscapeFuel : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, 92 :: rest =>
    match escapeAfter rest with
    | some ([], _) => []
    | some (out, rest') => out ++ decodeEscapeFuel fuel rest'
    | none =>
      match rest with
      | [] => [92]
      | b :: rest' => 92 :: b :: decodeEscapeFuel fuel rest'
  | fuel + 1, b :: rest => b :: decodeEscapeFuel fuel rest

/-- Decode the ANSI-C escapes in `bs` for `${NAME@E}`. -/
def decodeEscape (bs : List UInt8) : List UInt8 := decodeEscapeFuel (bs.length + 1) bs

/-- Is `b` a continuation byte? -/
def isCont (b : UInt8) : Bool := 128 ≤ b.toNat && b.toNat ≤ 191

/-- Whether the UTF-8 sequence at the head of `bs` is a valid,
non-overlong, non-surrogate encoding of a scalar value at most
`U+10FFFF`, consuming the lead byte and the continuations it
requires. Returns the number of bytes consumed, or `0` when the head
is not a valid sequence. A lone ASCII byte is valid and consumes 1. -/
def utf8SeqLen : List UInt8 → Nat
  | [] => 0
  | b :: bs =>
    if b.toNat < 128 then 1
    else if b.toNat < 194 then 0
    else if b.toNat < 224 then
      match bs with
      | c :: _ => if isCont c then 2 else 0
      | [] => 0
    else if b.toNat < 240 then
      match bs with
      | c :: d :: _ =>
        if isCont c && isCont d then
          if b == 224 && c.toNat < 160 then 0
          else if b == 237 && c.toNat > 159 then 0
          else 3
        else 0
      | _ => 0
    else if b.toNat < 245 then
      match bs with
      | c :: d :: e :: _ =>
        if isCont c && isCont d && isCont e then
          if b == 240 && c.toNat < 144 then 0
          else if b == 244 && c.toNat > 143 then 0
          else 4
        else 0
      | _ => 0
    else 0

/-- The code point of the UTF-8 sequence of length `len` at the head of
`bs`. Only called when `utf8SeqLen bs = len`. -/
def seqCodePoint : Nat → List UInt8 → Nat
  | 1, bs => (bs.head?.getD 0).toNat
  | 2, bs => ((bs.head?.getD 0).toNat % 32) * 64 + ((bs[1]?).getD 0).toNat % 64
  | 3, bs => ((bs.head?.getD 0).toNat % 16) * 4096
      + (((bs[1]?).getD 0).toNat % 64) * 64 + (((bs[2]?).getD 0).toNat % 64)
  | _, bs => ((bs.head?.getD 0).toNat % 8) * 262144
      + (((bs[1]?).getD 0).toNat % 64) * 4096
      + (((bs[2]?).getD 0).toNat % 64) * 64 + (((bs[3]?).getD 0).toNat % 64)

/-- Whether a code point is printable: not below `0x20` and not in
`0x7F..0x9F`. -/
def printableCp (cp : Nat) : Bool := 32 ≤ cp && ¬ (127 ≤ cp && cp ≤ 159)

/-- Whether `bs` is entirely printable: every byte is printable ASCII
or part of a valid UTF-8 sequence whose code point is printable. -/
def allPrintableFuel : Nat → List UInt8 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | fuel + 1, bs =>
    match utf8SeqLen bs with
    | 0 => false
    | len => printableCp (seqCodePoint len bs) && allPrintableFuel fuel (bs.drop len)

/-- Whether `bs` is entirely printable. -/
def allPrintable (bs : List UInt8) : Bool := allPrintableFuel (bs.length + 1) bs

/-- Escape one byte inside a `$'…'` ANSI-C string: the named escapes
Bash prints, `\'` and `\\`, and a three-digit octal escape for every
other byte. -/
def quoteByteAnsi (b : UInt8) : List UInt8 :=
  match b with
  | 7 => [92, 97] | 8 => [92, 98] | 9 => [92, 116] | 10 => [92, 110]
  | 11 => [92, 118] | 12 => [92, 102] | 13 => [92, 114] | 27 => [92, 69]
  | 39 => [92, 39] | 92 => [92, 92]
  | _ => if 32 ≤ b.toNat && b.toNat ≤ 126 then [b] else 92 :: octal3 b.toNat

/-- Single-quoted form: every embedded quote becomes `'\''`, other bytes
pass through unchanged. -/
def plainQuoted (bytes : List UInt8) : List UInt8 :=
  39 :: bytes.flatMap (fun b => if b = 39 then [39, 92, 39, 39] else [b]) ++ [39]

/-- `$'…'` form with each byte escaped by `quoteByteAnsi`. -/
def ansiQuoted (bytes : List UInt8) : List UInt8 :=
  [36, 39] ++ bytes.flatMap quoteByteAnsi ++ [39]

/-- Re-quote a value byte-wise as GNU Bash does for `${NAME@Q}`,
`${NAME@K}`, `${NAME@k}` and, prefixed with `NAME=`, `${NAME@A}`: a
single-quoted string when the value is entirely printable, otherwise
a `$'…'` ANSI-C string. A value that is exactly one single quote is
the exception: Bash prints `\'` there, not the close-escape-reopen
form. -/
def quoteBytes (bytes : List UInt8) : List UInt8 :=
  if bytes == [39] then [92, 39]
  else if allPrintable bytes then plainQuoted bytes else ansiQuoted bytes

end BashLean.Semantics
