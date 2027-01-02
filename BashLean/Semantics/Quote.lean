import BashLean.Parser.AnsiC

/-!
# Bytewise quoting and ANSI-C escape decoding for transforms

The `@Q` and `@A` transforms re-quote a value byte-wise, and `@E` decodes
ANSI-C escapes in it. For a value whose UTF-8 bytes are valid (every
`Env` string is), both are locale-independent: printable ASCII bytes and
whole printable UTF-8 characters pass through, every other byte is
escaped, and a lone single quote prints as `\'`. The definitions here
work on the value's UTF-8 bytes directly, so they apply to non-ASCII
values too, unlike the case transforms, whose result depends on the
locale.

`quoteBytes` is a thin front end over `ansiQuoted` for the `$'…'`
form: a value that needs the `$'…'` form keeps its printable UTF-8
characters unescaped and escapes only non-printable or invalid bytes,
as GNU Bash 5.2 does in a UTF-8 locale.
-/

namespace BashLean.Semantics

open BashLean.Parser

/-- Whether a byte is printable ASCII. -/
def isPrintableByte (b : UInt8) : Bool := 32 ≤ b && b ≤ 126

/-- The three-digit octal digits of a byte value, most significant first. -/
def octDigit (d : Nat) : UInt8 := (48 + d).toUInt8

def octal3 (n : Nat) : List UInt8 := [octDigit (n / 64), octDigit ((n / 8) % 8), octDigit (n % 8)]

/-- Escape one byte inside a `$'…'` ANSI-C string: the named escapes
Bash prints, `\'` and `\\`, and a three-digit octal escape for every
other non-printable byte. Printable bytes pass through. -/
def quoteByteAnsi (b : UInt8) : List UInt8 :=
  match b with
  | 7 => [92, 97] | 8 => [92, 98] | 9 => [92, 116] | 10 => [92, 110]
  | 11 => [92, 118] | 12 => [92, 102] | 13 => [92, 114] | 27 => [92, 69]
  | 39 => [92, 39] | 92 => [92, 92]
  | _ => if 32 ≤ b && b ≤ 126 then [b] else 92 :: octal3 b.toNat

/-- Single-quoted form: every embedded quote becomes `'\''`, other bytes
pass through unchanged. -/
def plainQuoted (bytes : List UInt8) : List UInt8 :=
  39 :: bytes.flatMap (fun b => if b = 39 then [39, 92, 39, 39] else [b]) ++ [39]

/-- A UTF-8 lead byte's continuation count, or `none` when the byte
cannot start a multi-byte sequence. -/
def utf8ContCount (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 194 ≤ n && n ≤ 223 then some 1
  else if 224 ≤ n && n ≤ 239 then some 2
  else if 240 ≤ n && n ≤ 244 then some 3
  else none

/-- Whether `x` is a UTF-8 continuation byte. -/
def isCont (x : UInt8) : Bool := 128 ≤ x && x ≤ 191

/-- The first continuation byte of a three-byte sequence must keep the
sequence out of the overlong and surrogate ranges; the same holds for
the four-byte range above U+10FFFF. -/
def firstByteOk (b c1 : UInt8) : Bool :=
  match b.toNat with
  | 224 => 160 ≤ c1
  | 237 => c1 ≤ 159
  | 240 => 144 ≤ c1
  | 244 => c1 ≤ 143
  | _ => true

/-- Quote bytes in the `$'…'` form, without the `$'…'` wrapper: a
well-formed UTF-8 character that is not an ASCII control byte passes
through unescaped; every other byte is escaped by `quoteByteAnsi`.
A multi-byte character is consumed by matching on the input list's
length, so the recursion is structural. -/
def ansiQuotedBody : List UInt8 → List UInt8
  | [] => []
  | [b] => if b < 128 && isPrintableByte b then [b] else quoteByteAnsi b
  | b :: c :: d :: e :: rest =>
    if b < 128 then
      if isPrintableByte b then b :: ansiQuotedBody (c :: d :: e :: rest)
      else quoteByteAnsi b ++ ansiQuotedBody (c :: d :: e :: rest)
    else if utf8ContCount b == some 3 && isCont c && isCont d && isCont e && firstByteOk b c then
      (b :: c :: d :: [e]) ++ ansiQuotedBody rest
    else quoteByteAnsi b ++ ansiQuotedBody (c :: d :: e :: rest)
  | b :: c :: d :: rest =>
    if b < 128 then
      if isPrintableByte b then b :: ansiQuotedBody (c :: d :: rest)
      else quoteByteAnsi b ++ ansiQuotedBody (c :: d :: rest)
    else if utf8ContCount b == some 1 && isCont c && firstByteOk b c then
      (b :: [c]) ++ ansiQuotedBody (d :: rest)
    else if utf8ContCount b == some 2 && isCont c && isCont d && firstByteOk b c then
      (b :: c :: [d]) ++ ansiQuotedBody rest
    else quoteByteAnsi b ++ ansiQuotedBody (c :: d :: rest)
  | b :: c :: rest =>
    if b < 128 then
      if isPrintableByte b then b :: ansiQuotedBody (c :: rest)
      else quoteByteAnsi b ++ ansiQuotedBody (c :: rest)
    else if utf8ContCount b == some 1 && isCont c && firstByteOk b c then
      (b :: [c]) ++ ansiQuotedBody rest
    else quoteByteAnsi b ++ ansiQuotedBody (c :: rest)

/-- Quote bytes in the `$'…'` form. -/
def ansiQuoted (bytes : List UInt8) : List UInt8 :=
  [36, 39] ++ ansiQuotedBody bytes ++ [39]

/-- Whether `bs` is entirely printable for quoting purposes: ASCII
printable bytes, and well-formed UTF-8 characters whose first byte is
not a continuation. This decides between the single-quoted form and
the `$'…'` form, as in Bash. -/
def allPrintableUtf8 : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if b < 128 then isPrintableByte b && allPrintableUtf8 rest
    else match utf8ContCount b with
      | none => false
      | some 1 => match rest with
          | c :: rest' => isCont c && firstByteOk b c && allPrintableUtf8 rest'
          | [] => false
      | some 2 => match rest with
          | c :: d :: rest' => isCont c && isCont d && firstByteOk b c && allPrintableUtf8 rest'
          | _ => false
      | some 3 => match rest with
          | c :: d :: e :: rest' => isCont c && isCont d && isCont e && firstByteOk b c && allPrintableUtf8 rest'
          | _ => false
      | some _ => false

/-- Re-quote a value byte-wise as GNU Bash 5.2 does for `${NAME@Q}`:
a single-quoted string when every byte is printable ASCII, otherwise
a `$'…'` ANSI-C string. A value that is exactly one single quote is
the exception: Bash prints `\'` there, not the close-escape-reopen
form. -/
def quoteBytes (bytes : List UInt8) : List UInt8 :=
  if bytes == [39] then [92, 39]
  else if allPrintableUtf8 bytes then plainQuoted bytes else ansiQuoted bytes

/-- The value of a hexadecimal digit byte, or `16` when `b` is not one. -/
def hexValue (b : UInt8) : Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else if 97 ≤ n && n ≤ 102 then n - 97 + 10
  else 16

/-- The single-byte escapes of ANSI-C quoting for `${NAME@E}`. -/
def escapeByteE : UInt8 → Option UInt8
  | 97 => some 7 | 98 => some 8 | 101 => some 27 | 69 => some 27
  | 102 => some 12 | 110 => some 10 | 114 => some 13 | 116 => some 9
  | 118 => some 11 | 92 => some 92 | 39 => some 39 | 34 => some 34
  | 63 => some 63 | _ => none

/-- Encode a Unicode code point as UTF-8 bytes, including the
surrogate range, which Bash prints as its three-byte form. -/
def utf8OfCode (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8]
  else if n < 2048 then [(192 + n / 64).toUInt8, (128 + n % 64).toUInt8]
  else if n < 65536 then
    [(224 + n / 4096).toUInt8, (128 + (n / 64) % 64).toUInt8,
     (128 + n % 64).toUInt8]
  else
    [(240 + n / 262144).toUInt8, (128 + (n / 4096) % 64).toUInt8,
     (128 + (n / 64) % 64).toUInt8, (128 + n % 64).toUInt8]

/-- How many digits of `base` (8 or 16) occur at the head of `bs`,
capped at `limit`. -/
def digitCount : Nat → Nat → List UInt8 → Nat
  | _, 0, _ => 0
  | _, _, [] => 0
  | base, limit, b :: bs =>
    let d := if base = 8 then
      if b.toNat < 48 || 56 < b.toNat then 8 else b.toNat - 48
      else hexValue b
    if d < base then digitCount base (limit - 1) bs + 1 else 0

/-- The value of up to `limit` digits of `base` at the head of `bs`,
reading most-significant first and stopping at the first non-digit. -/
def digitValueOf (base limit : Nat) (bs : List UInt8) : Nat :=
  let rec go : Nat → List UInt8 → Nat → Nat
    | 0, _, acc => acc
    | _, [], acc => acc
    | k, b :: rest, acc =>
      let d := if base = 8 then
        if b.toNat < 48 || 56 < b.toNat then 8 else b.toNat - 48
        else hexValue b
      if d < base then go (k - 1) rest (acc * base + d) else acc
  go limit bs 0

/-- Decode ANSI-C escapes in a byte string for `${NAME@E}`, following
the same rules as `decodeAnsiC` on the value's bytes: named escapes,
`\cX` control bytes, up to three octal digits, up to two hexadecimal
digits, and `\u`/`\U` code points (encoded as UTF-8, surrogates
included). An escape with no valid digit stays literal, as does a
trailing backslash or an unknown escape letter; a NUL byte ends the
value, and everything after it is dropped. -/
def decodeEscapes : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
    if b != 92 then if b == 0 then [] else b :: decodeEscapes bs
    else match bs with
      | [] => [92]
      | c :: cs =>
        match escapeByteE c with
        | some e => if e == 0 then [] else e :: decodeEscapes cs
        | none =>
          if c == 99 then
            match cs with
            | [] => [92, 99]
            | x :: xs =>
              let ctrl := if x == 63 then 127 else x &&& 31
              ctrl :: decodeEscapes
                (if x == 92 && xs.head? == some 92 then xs.tail else xs)
          else if c == 120 then
            let k := digitCount 16 2 cs
            if k == 0 then 92 :: c :: decodeEscapes cs
            else if digitValueOf 16 2 cs == 0 then []
            else (digitValueOf 16 2 cs).toUInt8 :: decodeEscapes (cs.drop k)
          else if c == 117 || c == 85 then
            let k := digitCount 16 (if c == 117 then 4 else 8) cs
            if k == 0 then 92 :: c :: decodeEscapes cs
            else if digitValueOf 16 (if c == 117 then 4 else 8) cs == 0 then []
            else utf8OfCode (digitValueOf 16 (if c == 117 then 4 else 8) cs) ++
              decodeEscapes (cs.drop k)
          else if c.toNat < 48 || 56 < c.toNat then
            92 :: c :: decodeEscapes cs
          else
            let k := digitCount 8 3 (c :: cs)
            if digitValueOf 8 3 (c :: cs) == 0 then []
            else (digitValueOf 8 3 (c :: cs)).toUInt8 :: decodeEscapes ((c :: cs).drop k)
termination_by bs => bs.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    first
      | (split <;> cases xs <;> simp_all <;> omega)
      | (split <;> omega)
      | omega

end BashLean.Semantics
