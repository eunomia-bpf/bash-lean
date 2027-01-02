import BashLean.Parser.Parser

/-!
# Transform quoting

The bytewise quoting and ANSI-C escape decoding behind the
`${NAME@Q}`, `${NAME@K}`, `${NAME@k}` and `${NAME@E}` transforms in
`BashLean.Semantics.StaticWord`: re-quoting a value as GNU Bash 5.2
prints it, and decoding the escapes of a value as `decodeAnsiC`
does. These helpers depend on nothing but `UInt8` lists and `Nat`.
-/

namespace BashLean.Semantics

/-- Whether every byte is ASCII. -/
def asciiBytes (bs : List UInt8) : Bool := bs.all (· < 128)

/-- The three-digit octal digits of a byte value, most significant first. -/
def octDigit (d : Nat) : UInt8 := (48 + d).toUInt8

def octal3 (n : Nat) : List UInt8 := [octDigit (n / 64), octDigit ((n / 8) % 8), octDigit (n % 8)]

/-- Escape one byte inside a `$'…'` ANSI-C string: the named escapes Bash prints, `\'` and `\\`, and a three-digit octal escape for every other non-printable byte. -/
def quoteByteAnsi (b : UInt8) : List UInt8 :=
  match b with
  | 7 => [92, 97] | 8 => [92, 98] | 9 => [92, 116] | 10 => [92, 110]
  | 11 => [92, 118] | 12 => [92, 102] | 13 => [92, 114] | 27 => [92, 69]
  | 39 => [92, 39] | 92 => [92, 92]
  | _ => if 32 ≤ b && b ≤ 126 then [b] else 92 :: octal3 b.toNat

/-- Is a byte printable ASCII?. -/
def isPrintableByte (b : UInt8) : Bool := 32 ≤ b && b ≤ 126

/-- Single-quoted form: every embedded quote becomes `'\''`, other bytes pass through unchanged. -/
def plainQuoted (bytes : List UInt8) : List UInt8 :=
  39 :: bytes.flatMap (fun b => if b = 39 then [39, 92, 39, 39] else [b]) ++ [39]

/-- `$'…'` form with each byte escaped by `quoteByteAnsi`. -/
def ansiQuoted (bytes : List UInt8) : List UInt8 :=
  [36, 39] ++ bytes.flatMap quoteByteAnsi ++ [39]

/-- A byte is a UTF-8 continuation byte when it is `128..191`. -/
def isContinuationByte (b : UInt8) : Bool := 128 ≤ b && b ≤ 191

/-- Length of the UTF-8 character a lead byte opens, in bytes. -/
def charLength (lead : UInt8) : Nat :=
  if lead < 128 then 1
  else if lead ≤ 191 then 0
  else if lead ≤ 223 then 2
  else if lead ≤ 239 then 3
  else 4

/-- Length of the character the head of `bytes` forms when the bytes
after the lead are all continuation bytes, or `0` when the head is
not a well-formed UTF-8 character. -/
def charLen? : List UInt8 → Nat
  | [] => 0
  | lead :: rest =>
    let n := charLength lead
    if n == 0 || rest.length < n - 1 then 0
    else if (rest.take (n - 1)).all isContinuationByte then n else 0

/-- Whether every character in `bytes` prints unchanged in a
single-quoted string: a printable ASCII byte, or a well-formed
multibyte character that is not a C1 control (a two-byte character
`194` with a second byte `128..159`). A control byte (below `32`
or `127`) or a malformed head forces the `$'…'` form instead. -/
def allPlainQuote : List UInt8 → Bool
  | [] => true
  | b :: bs =>
    match charLen? (b :: bs) with
    | 0 => false
    | 1 => (32 ≤ b && b ≤ 126) && allPlainQuote bs
    | 2 => (b != 194 || 159 < bs.getD 0 0) && allPlainQuote ((b :: bs).drop 2)
    | 3 => allPlainQuote ((b :: bs).drop 3)
    | _ => allPlainQuote ((b :: bs).drop 4)
termination_by bytes => bytes.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    omega

/-- The body of a `$'…'` string for a value: printable ASCII bytes
print unchanged, control bytes escape through `quoteByteAnsi`, and
multibyte characters print unchanged except for C1 controls
(`194` with a second byte `128..159`), whose second byte escapes
as three-digit octal. -/
def ansiQuoteBytes : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
    match charLen? (b :: bs) with
    | 0 => quoteByteAnsi b ++ ansiQuoteBytes bs
    | 1 => (if isPrintableByte b then [b] else quoteByteAnsi b) ++ ansiQuoteBytes bs
    | 2 =>
      let c := bs.getD 0 0
      let head := if b == 194 && c ≤ 159 then [b, 92] ++ octal3 c.toNat else [b, c]
      head ++ ansiQuoteBytes ((b :: bs).drop 2)
    | 3 => [b, bs.getD 0 0, ((bs.drop 1).getD 0 0)] ++ ansiQuoteBytes ((b :: bs).drop 3)
    | _ => [b, bs.getD 0 0, ((bs.drop 1).getD 0 0), ((bs.drop 2).getD 0 0)] ++
             ansiQuoteBytes ((b :: bs).drop 4)
termination_by bytes => bytes.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    omega

/-- Re-quote a value as GNU Bash 5.2 prints it for `${NAME@Q}`:
a single-quoted string when every character is printable,
otherwise a `$'…'` ANSI-C string whose multibyte characters print
unchanged except for C1 controls. A lone single quote prints
as `\'`. -/
def quoteBytesUtf8 (bytes : List UInt8) : List UInt8 :=
  if bytes == [39] then [92, 39]
  else if allPlainQuote bytes then plainQuoted bytes
  else [36, 39] ++ ansiQuoteBytes bytes ++ [39]

/-- Whether the value's characters can be case-converted by the
bytewise maps in `CaseConversion`: ASCII bytes, Latin-1 pairs
(`194`/`195` with a second byte in `128..190`, excluding `183` and
`151`), and three- and four-byte characters, which the maps leave
unchanged. A lead byte outside `194`/`195`/`224..247` (a bare
continuation, or a two-byte character such as U+0100 or U+0178,
whose uppercase is a different three-byte form) rejects. -/
def transformCaseOk : List UInt8 → Bool
  | [] => true
  | b :: bs =>
    if b < 128 then transformCaseOk bs
    else if b == 194 || b == 195 then
      match bs with
      | b' :: rest =>
        if b' < 128 || 190 < b'.toNat || b'.toNat == 183 || b'.toNat == 151 then false
        else transformCaseOk rest
      | [] => false
    else if b < 224 then false
    else if b ≤ 239 then
      match bs with
      | b1 :: b2 :: rest => if b1 < 128 || b1 > 191 || b2 < 128 || b2 > 191 then false else transformCaseOk rest
      | _ => false
    else if b ≤ 247 then
      match bs with
      | b1 :: b2 :: b3 :: rest =>
        if b1 < 128 || b1 > 191 || b2 < 128 || b2 > 191 || b3 < 128 || b3 > 191 then false
        else transformCaseOk rest
      | _ => false
    else false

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

/-- Encode a Unicode code point as UTF-8 bytes, including the surrogate range, which Bash prints as its three-byte form. GNU Bash 5.2 uses the pre-2010 UTF-8 forms with five- and six-byte sequences for values that need them: `248` (payload `n / 16777216`) with four continuation bytes for `n < 2^26`, and `252` (payload `n / 1073741824`) with five continuation bytes for `n < 2^31`. A value of `2^31` or above has no such form: Bash drops the escape and keeps decoding the suffix, so it encodes as no bytes. -/
def utf8OfCode (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8]
  else if n < 2048 then [(192 + n / 64).toUInt8, (128 + n % 64).toUInt8]
  else if n < 65536 then
    [(224 + n / 4096).toUInt8, (128 + (n / 64) % 64).toUInt8,
     (128 + n % 64).toUInt8]
  else if n < 2097152 then
    [(240 + n / 262144).toUInt8, (128 + (n / 4096) % 64).toUInt8,
     (128 + (n / 64) % 64).toUInt8, (128 + n % 64).toUInt8]
  else if n < 67108864 then
    [(248 + n / 16777216).toUInt8, (128 + (n / 262144) % 64).toUInt8,
     (128 + (n / 4096) % 64).toUInt8, (128 + (n / 64) % 64).toUInt8,
     (128 + n % 64).toUInt8]
  else if n < 2147483648 then
    [(252 + n / 1073741824).toUInt8, (128 + (n / 16777216) % 64).toUInt8,
     (128 + (n / 262144) % 64).toUInt8, (128 + (n / 4096) % 64).toUInt8,
     (128 + (n / 64) % 64).toUInt8, (128 + n % 64).toUInt8]
  else []

/-- How many digits of `base` (8 or 16) occur at the head of `bs`, capped at `limit`. -/
def digitCount : Nat → Nat → List UInt8 → Nat
  | _, 0, _ => 0
  | _, _, [] => 0
  | base, limit, b :: bs =>
    let d := if base = 8 then
      if b.toNat < 48 || 56 < b.toNat then 8 else b.toNat - 48
      else hexValue b
    if d < base then digitCount base (limit - 1) bs + 1 else 0

/-- The value of up to `limit` digits of `base` at the head of `bs`, reading most-significant first and stopping at the first non-digit. -/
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

/-- Whether a `${NAME@P}` escape reads shell, user, host, time,
history, job, working-directory or version state, or, for `D`,
formats a date: `!`, `#`, `@`, `A`, `D`, `H`, `T`, `V`, `W`, `d`,
`h`, `j`, `l`, `s`, `t`, `u`, `v` and `w`. A bare `D` without a
following `{` stays literal in Bash, but rejecting it keeps one
state-free fragment; the `{...}` form reads the current time. -/
def isStateEscapeP (c : UInt8) : Bool :=
  [33, 35, 64, 65, 68, 72, 84, 86, 87, 100, 104, 106, 108, 115, 116, 117, 118, 119].contains c.toNat

/-- Whether an octal escape in `${NAME@P}` decodes to a byte Bash
re-expands or treats specially once it is produced: a space or
punctuation byte (`32`–`47`, including the dollar sign `044` and
the quote `047`), a backslash (`134`), a readline marker
(`133`/`135`) or a backtick (`140`). Bash expands a produced `$`
or backtick under `promptvars`, so the static fragment rejects
all of them. Digits, letters, control bytes and high bytes stay
supported, as do values of `0` or above `256`, which are dropped
instead. -/
def isPromptOctalReject (val : Nat) : Bool :=
  32 ≤ val ∧ val ≤ 47 ∨ val == 92 ∨ val == 91 ∨ val == 93 ∨ val == 96

/-- Whether a `${NAME@P}` escape is one of the four named control
escapes Bash decodes in a prompt string. -/
def promptEscapeByte : UInt8 → Option UInt8
  | 97 => some 7 | 101 => some 27 | 110 => some 10 | 114 => some 13
  | _ => none

/-- Decode the state-free fragment of `${NAME@P}` on a byte string,
returning `none` when the value reads shell state, depends on the
effective user, or runs a substitution. Every raw `$` or backtick
would be expanded by Bash, so it rejects. A backslash before a
state escape rejects; before `a`, `e`, `n` or `r` it yields the
control byte; before `[` or `]` it is dropped (the readline
marker); before a newline it is dropped; before `\` it yields one
backslash; before `"` or `'` it yields the quote; before a backtick
it yields the bare character; before `$` it rejects, since Bash
yields `#` only for root and `$` otherwise; before an octal digit
it decodes exactly three digits, or one or two digits only at the
end of the value, dropping an escape whose value is `0` or above
`256` and rejecting one whose value is a control byte, a space,
a dollar sign, a quote, a backslash, a readline marker or a
backtick (see `isPromptOctalReject`); before any other byte it
stays literal, except that a control byte (`0`, `1`, `127`) or a
byte above `127` is dropped, keeping the backslash. A trailing
backslash stays literal, as do all other bytes. -/
def decodePrompt : List UInt8 → Option (List UInt8)
  | [] => some []
  | b :: bs =>
    if b != 92 then
      if b == 36 || b == 96 then none
      else (b :: ·) <$> decodePrompt bs
    else match bs with
      | [] => some [92]
      | c :: cs =>
        if isStateEscapeP c then none
        else if c == 36 then none
        else if c == 96 then (c :: ·) <$> decodePrompt cs
        else if c == 10 || c == 91 || c == 93 then decodePrompt cs
        else match promptEscapeByte c with
          | some e => (e :: ·) <$> decodePrompt cs
          | none =>
            if c.toNat < 48 || 56 < c.toNat then
              if c == 92 || c == 34 || c == 39 then (c :: ·) <$> decodePrompt cs
              else if c == 0 || c == 1 || c == 127 || 127 < c.toNat then
                (92 :: ·) <$> decodePrompt cs
              else (92 :: c :: ·) <$> decodePrompt cs
            else
              let k := digitCount 8 3 (c :: cs)
              let val := digitValueOf 8 3 (c :: cs)
              let rest := (c :: cs).drop k
              if k == 0 || k < 3 && !rest.isEmpty then
                (92 :: c :: ·) <$> decodePrompt cs
              else if val == 0 || 256 ≤ val then decodePrompt rest
              else if isPromptOctalReject val then none
              else (val.toUInt8 :: ·) <$> decodePrompt rest
termination_by bs => bs.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    first
      | (split <;> cases xs <;> simp_all <;> omega)
      | (split <;> omega)
      | omega

/-- Decode ANSI-C escapes in a byte string for `${NAME@E}`, following the same rules as `decodeAnsiC` on the value's bytes: named escapes, `\cX` control bytes, up to three octal digits, up to two hexadecimal digits, and `\u`/`\U` code points (encoded as UTF-8, surrogates included). An escape that produces a NUL byte — a raw NUL, a `\c` control whose byte is `0`, an octal or hexadecimal escape whose value is `0`, a `\u`/`\U` escape whose code point is `0`, or an octal escape whose low byte is `0` (value `0` or `256`, as in `\0` or `\400`) — ends the decoded value, discarding the rest of the value, as Bash truncates the result at the first NUL. An octal value whose low byte is nonzero keeps that byte, so `\401` decodes to `1` and `\777` to `255`. -/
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
              if ctrl == 0 then []
              else ctrl :: decodeEscapes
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
            let val := digitValueOf 8 3 (c :: cs)
            if val.toUInt8 == 0 then []
            else val.toUInt8 :: decodeEscapes ((c :: cs).drop k)
termination_by bs => bs.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    first
      | (split <;> cases xs <;> simp_all <;> omega)
      | (split <;> omega)
      | omega
end BashLean.Semantics
