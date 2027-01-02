import BashLean.Parser.Parser

/-!
# Transform quoting

The bytewise quoting and ANSI-C escape decoding behind the
`${NAME@Q}`, `${NAME@A}` and `${NAME@E}` transforms in
`BashLean.Semantics.StaticWord`: re-quoting an ASCII value as GNU
Bash 5.2 prints it, and decoding the escapes of a value as
`decodeAnsiC` does. These helpers depend on nothing but `UInt8`
lists and `Nat`.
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

/-- Re-quote an ASCII value byte-wise as GNU Bash 5.2 does for `${NAME@Q}`: a single-quoted string when every byte is printable ASCII, otherwise a `$'…'` ANSI-C string. -/
def quoteBytes (bytes : List UInt8) : List UInt8 :=
  if bytes == [39] then [92, 39]
  else if bytes.all isPrintableByte then plainQuoted bytes else ansiQuoted bytes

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

/-- Encode a Unicode code point as UTF-8 bytes, including the surrogate range, which Bash prints as its three-byte form. -/
def utf8OfCode (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8]
  else if n < 2048 then [(192 + n / 64).toUInt8, (128 + n % 64).toUInt8]
  else if n < 65536 then
    [(224 + n / 4096).toUInt8, (128 + (n / 64) % 64).toUInt8,
     (128 + n % 64).toUInt8]
  else
    [(240 + n / 262144).toUInt8, (128 + (n / 4096) % 64).toUInt8,
     (128 + (n / 64) % 64).toUInt8, (128 + n % 64).toUInt8]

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
history, job or working-directory state, so it is not statically
determined: `!`, `#`, `@`, `A`, `H`, `T`, `V`, `W`, `d`, `h`, `j`,
`l`, `s`, `t`, `u` and `w`. -/
def isStateEscapeP (c : UInt8) : Bool :=
  [33, 35, 64, 65, 72, 84, 86, 87, 100, 104, 106, 108, 115, 116, 117, 119].contains c.toNat

/-- Whether a `${NAME@P}` escape is one of the four named control
escapes Bash decodes in a prompt string. -/
def promptEscapeByte : UInt8 → Option UInt8
  | 97 => some 7 | 101 => some 27 | 110 => some 10 | 114 => some 13
  | _ => none

/-- Decode the state-free fragment of `${NAME@P}` on a byte string,
returning `none` when the value reads shell state or runs a
substitution. Every raw `$` or backtick would be expanded by Bash, so
it rejects. A backslash before a state escape rejects; before `a`,
`e`, `n` or `r` it yields the control byte; before `[` or `]` it is
dropped (the readline marker); before a newline it is dropped; before
`\` it yields one backslash; before `"` or `'` it yields the quote;
before `$` it yields `#` (Bash's prompt escape for a dollar sign) and
before a backtick it yields the bare character; before an
octal digit it decodes exactly three digits, or one or two digits
only at the end of the value, dropping an escape whose value is
`0` or above `256`; before any other byte it stays literal,
except that a control byte (`0`, `1`, `127`) or a byte above `127`
is dropped, keeping the backslash. A trailing backslash stays
literal, as do all other bytes. -/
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
        else if c == 36 then (35 :: ·) <$> decodePrompt cs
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
              else (val.toUInt8 :: ·) <$> decodePrompt rest
termination_by bs => bs.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    first
      | (split <;> cases xs <;> simp_all <;> omega)
      | (split <;> omega)
      | omega

/-- Decode ANSI-C escapes in a byte string for `${NAME@E}`, following the same rules as `decodeAnsiC` on the value's bytes: named escapes, `\cX` control bytes, up to three octal digits, up to two hexadecimal digits, and `\u`/`\U` code points (encoded as UTF-8, surrogates included). -/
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
