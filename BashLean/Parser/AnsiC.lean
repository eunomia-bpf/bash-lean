import Init

namespace BashLean.Parser

/-- The locale class an ANSI-C decoder runs under. Bash decodes a `\u`
or `\U` escape by the multibyte charset of the effective locale: in a
UTF-8 locale the code point is written as its UTF-8 bytes (surrogates
and values above `U+10FFFF` included, `U+FFFFFFFF` excepted, which
decodes to nothing), while in a single-byte locale such as `C` or
`POSIX` the escape is kept as its ASCII spelling, with the hex digits
uppercased, unless its value is a single ASCII byte, which decodes to
that byte. Every other escape, and every ordinary byte, decodes the
same in both classes. -/
inductive LocaleKind where
  | ascii
  | utf8
  deriving Repr, DecidableEq, BEq

/-- The locale class named by a `--locale` value: a UTF-8 charset
(`UTF-8` or `.utf8`, case-insensitively) selects `utf8`; `C`, `POSIX`
and `ascii` select `ascii`; any other spelling is rejected. -/
def localeKind? : String → Option LocaleKind
  | "utf8" | "UTF8" | "UTF-8" | "utf-8" | ".utf8" | ".UTF8" => some .utf8
  | "C" | "POSIX" | "ascii" | "ASCII" => some .ascii
  | _ => none

/-- The digit value of a byte, or `16` when the byte is not a hex digit. -/
def digitValue (b : UInt8) : Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else if 97 ≤ n && n ≤ 102 then n - 97 + 10
  else 16

/-- The value of up to `limit` digits of `base` at the head of `bs`,
reading most-significant first and stopping at the first non-digit. -/
def digitValueOf (base limit : Nat) (bs : List UInt8) : Nat :=
  let rec go : Nat → List UInt8 → Nat → Nat
    | 0, _, acc => acc
    | _, [], acc => acc
    | k, b :: rest, acc =>
      let d := digitValue b
      if d < base then go (k - 1) rest (acc * base + d) else acc
  go limit bs 0

/-- How many digits of `base` occur at the head of `bs`, capped at `limit`. -/
def digitCount : Nat → Nat → List UInt8 → Nat
  | _, 0, _ => 0
  | _, _, [] => 0
  | base, limit, b :: bs =>
    if digitValue b < base then digitCount base (limit - 1) bs + 1 else 0

/-- The byte a named escape denotes, or `none` for any other letter. -/
def escapeByte? : UInt8 → Option UInt8
  | 97 => some 7 | 98 => some 8 | 101 | 69 => some 27
  | 102 => some 12 | 110 => some 10 | 114 => some 13
  | 116 => some 9 | 118 => some 11
  | 92 => some 92 | 39 => some 39 | 34 => some 34 | 63 => some 63
  | _ => none

/-- The UTF-8 bytes of a code point as Bash prints them, with no range
restriction: surrogates take the three-byte form and values above
`U+10FFFF` take the extended four-, five- and six-byte forms. -/
def utf8BytesOf (n : Nat) : List UInt8 :=
  if n < 0x80 then [n.toUInt8]
  else if n < 0x800 then
    [(0xC0 + (n >>> 6)).toUInt8, (0x80 + (n &&& 0x3F)).toUInt8]
  else if n < 0x10000 then
    [(0xE0 + (n >>> 12)).toUInt8, (0x80 + ((n >>> 6) &&& 0x3F)).toUInt8,
      (0x80 + (n &&& 0x3F)).toUInt8]
  else if n < 0x200000 then
    [(0xF0 + (n >>> 18)).toUInt8, (0x80 + ((n >>> 12) &&& 0x3F)).toUInt8,
      (0x80 + ((n >>> 6) &&& 0x3F)).toUInt8, (0x80 + (n &&& 0x3F)).toUInt8]
  else if n < 0x4000000 then
    [(0xF8 + (n >>> 24)).toUInt8, (0x80 + ((n >>> 18) &&& 0x3F)).toUInt8,
      (0x80 + ((n >>> 12) &&& 0x3F)).toUInt8, (0x80 + ((n >>> 6) &&& 0x3F)).toUInt8,
      (0x80 + (n &&& 0x3F)).toUInt8]
  else
    [(0xFC + (n >>> 30)).toUInt8, (0x80 + ((n >>> 24) &&& 0x3F)).toUInt8,
      (0x80 + ((n >>> 18) &&& 0x3F)).toUInt8, (0x80 + ((n >>> 12) &&& 0x3F)).toUInt8,
      (0x80 + ((n >>> 6) &&& 0x3F)).toUInt8, (0x80 + (n &&& 0x3F)).toUInt8]

/-- Keep a `\u`/`\U` escape as its ASCII spelling under a single-byte
locale: the backslash and letter, then the digits it was read from,
uppercased. -/
def asciiUnicodeSpelling (letter : UInt8) (digits : List UInt8) : List UInt8 :=
  92 :: letter :: digits.map fun d =>
    if 97 ≤ d.toNat && d.toNat ≤ 102 then (d.toNat - 32).toUInt8 else d

/-- Decode the contents of a dollar-single-quoted fragment under
`locale`, as a byte list. Octal and hexadecimal escapes produce
bytes. A NUL ends the fragment. Ordinary words retain their original
escape spelling in the AST. -/
def decodeAnsiCList (locale : LocaleKind) : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
    if b != 92 then if b == 0 then [] else b :: decodeAnsiCList locale bs
    else match bs with
      | [] => [92]
      | c :: cs =>
        match escapeByte? c with
        | some e => if e == 0 then [] else e :: decodeAnsiCList locale cs
        | none =>
          if c == 99 then
            match cs with
            | [] => [92, 99]
            | x :: xs =>
              let ctrl := if x == 63 then 127 else x &&& 31
              ctrl :: decodeAnsiCList locale
                (if x == 92 && xs.head? == some 92 then xs.tail else xs)
          else if c == 120 || c == 117 || c == 85 then
            let limit := if c == 120 then 2 else if c == 117 then 4 else 8
            let k := digitCount 16 limit cs
            if k == 0 then 92 :: c :: decodeAnsiCList locale cs
            else
              let n := digitValueOf 16 limit cs
              if n == 0 then []
              else if c == 120 then n.toUInt8 :: decodeAnsiCList locale (cs.drop k)
              else match locale with
              | .utf8 =>
                if n == 0xffffffff then decodeAnsiCList locale (cs.drop k)
                else utf8BytesOf n ++ decodeAnsiCList locale (cs.drop k)
              | .ascii =>
                if n ≤ 127 then n.toUInt8 :: decodeAnsiCList locale (cs.drop k)
                else asciiUnicodeSpelling c (cs.take k) ++
                  decodeAnsiCList locale (cs.drop k)
          else if digitValue c < 8 then
            let k := digitCount 8 3 (c :: cs)
            if k == 0 then 92 :: c :: decodeAnsiCList locale cs
            else if digitValueOf 8 3 (c :: cs) == 0 then []
            else (digitValueOf 8 3 (c :: cs)).toUInt8 :: decodeAnsiCList locale ((c :: cs).drop k)
          else 92 :: c :: decodeAnsiCList locale cs
termination_by bs => bs.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    first
      | (split <;> cases xs <;> simp_all <;> omega)
      | (split <;> omega)
      | omega

/-- Decode the contents of a dollar-single-quoted fragment under
`locale`. -/
def decodeAnsiC (locale : LocaleKind) (src : ByteArray) :
    Except String ByteArray :=
  .ok (decodeAnsiCList locale src.toList).toByteArray

/-- Under a UTF-8 locale, `\u`/`\U` escapes decode to their UTF-8
bytes, surrogates and values above `U+10FFFF` included. -/
theorem decodeAnsiC_utf8_escapes :
    decodeAnsiCList .utf8
        [92, 117, 48, 48, 101, 57, 92, 85, 48, 48, 48, 49, 70, 54, 48, 48, 92, 117, 68, 56, 48, 48, 92, 85, 48, 48, 49, 49, 48, 48, 48, 48] =
      [195, 169, 240, 159, 152, 128, 237, 160, 128, 244, 144, 128, 128] := by
  have h1 : digitValueOf.go 16 4 [48, 48, 101, 57, 92, 85, 48, 48, 48, 49, 70, 54, 48, 48, 92, 117, 68, 56, 48, 48, 92, 85, 48, 48, 49, 49, 48, 48, 48, 48] 0 = 233 := by decide
  have h2 : digitValueOf.go 16 8 [48, 48, 48, 49, 70, 54, 48, 48, 92, 117, 68, 56, 48, 48, 92, 85, 48, 48, 49, 49, 48, 48, 48, 48] 0 = 128512 := by decide
  have h3 : digitValueOf.go 16 4 [68, 56, 48, 48, 92, 85, 48, 48, 49, 49, 48, 48, 48, 48] 0 = 55296 := by decide
  have h4 : digitValueOf.go 16 8 [48, 48, 49, 49, 48, 48, 48, 48] 0 = 1114112 := by decide
  simp [decodeAnsiCList, digitCount, digitValueOf, utf8BytesOf, asciiUnicodeSpelling,
    escapeByte?, digitValue, h1, h2, h3, h4]

/-- Under a single-byte locale, a `\u`/`\U` escape whose value exceeds
the ASCII range keeps its ASCII spelling with uppercased digits. -/
theorem decodeAnsiC_ascii_u_00e9 :
    decodeAnsiCList .ascii [92, 117, 48, 48, 101, 57] = [92, 117, 48, 48, 69, 57] := by
  have h : digitValueOf.go 16 4 [48, 48, 101, 57] 0 = 233 := by decide
  have k : digitCount 16 4 [48, 48, 101, 57] = 4 := by decide
  simp [decodeAnsiCList, digitValueOf, digitCount, utf8BytesOf, asciiUnicodeSpelling,
    escapeByte?, digitValue, h, k]

theorem decodeAnsiC_ascii_U_000000e9 :
    decodeAnsiCList .ascii [92, 85, 48, 48, 48, 48, 48, 48, 101, 57] =
      [92, 85, 48, 48, 48, 48, 48, 48, 69, 57] := by
  have h : digitValueOf.go 16 8 [48, 48, 48, 48, 48, 48, 101, 57] 0 = 233 := by decide
  have k : digitCount 16 8 [48, 48, 48, 48, 48, 48, 101, 57] = 8 := by decide
  simp [decodeAnsiCList, digitValueOf, digitCount, utf8BytesOf, asciiUnicodeSpelling,
    escapeByte?, digitValue, h, k]

theorem decodeAnsiC_ascii_u_03bb :
    decodeAnsiCList .ascii [92, 117, 48, 51, 98, 98] = [92, 117, 48, 51, 66, 66] := by
  have h : digitValueOf.go 16 4 [48, 51, 98, 98] 0 = 955 := by decide
  have k : digitCount 16 4 [48, 51, 98, 98] = 4 := by decide
  simp [decodeAnsiCList, digitValueOf, digitCount, utf8BytesOf, asciiUnicodeSpelling,
    escapeByte?, digitValue, h, k]

/-- Under a single-byte locale, a `\u`/`\U` escape whose value exceeds
the ASCII range keeps its ASCII spelling with uppercased digits. -/
theorem decodeAnsiC_ascii_escapes :
    decodeAnsiCList .ascii [92, 117, 48, 48, 101, 57, 92, 85, 48, 48, 48, 48, 48, 48, 101, 57, 92, 117, 48, 51, 98, 98] =
      [92, 117, 48, 48, 69, 57, 92, 85, 48, 48, 48, 48, 48, 48, 69, 57, 92, 117, 48, 51, 66, 66] := by
  have h1 : digitValueOf.go 16 4 [48, 48, 101, 57, 92, 85, 48, 48, 48, 48, 48, 48, 101, 57, 92, 117, 48, 51, 98, 98] 0 = 233 := by decide
  have h2 : digitValueOf.go 16 8 [48, 48, 48, 48, 48, 48, 101, 57, 92, 117, 48, 51, 98, 98] 0 = 233 := by decide
  have h3 : digitValueOf.go 16 4 [48, 51, 98, 98] 0 = 955 := by decide
  have k1 : digitCount 16 4 [48, 48, 101, 57, 92, 85, 48, 48, 48, 48, 48, 48, 101, 57, 92, 117, 48, 51, 98, 98] = 4 := by decide
  have k2 : digitCount 16 8 [48, 48, 48, 48, 48, 48, 101, 57, 92, 117, 48, 51, 98, 98] = 8 := by decide
  have k3 : digitCount 16 4 [48, 51, 98, 98] = 4 := by decide
  simp [decodeAnsiCList, digitValueOf, digitCount, utf8BytesOf, asciiUnicodeSpelling,
    escapeByte?, digitValue, h1, h2, h3, k1, k2, k3]

/-- Under a single-byte locale, a `\u`/`\U` escape whose value fits in
one ASCII byte decodes to that byte. -/
theorem decodeAnsiC_ascii_byte :
    decodeAnsiCList .ascii [92, 117, 48, 48, 55, 102, 92, 85, 48, 48, 48, 48, 48, 48, 52, 49] = [127, 65] := by
  have h1 : digitValueOf.go 16 4 [48, 48, 55, 102, 92, 85, 48, 48, 48, 48, 48, 48, 52, 49] 0 = 127 := by decide
  have h2 : digitValueOf.go 16 8 [48, 48, 48, 48, 48, 48, 52, 49] 0 = 65 := by decide
  have k1 : digitCount 16 4 [48, 48, 55, 102, 92, 85, 48, 48, 48, 48, 48, 48, 52, 49] = 4 := by decide
  have k2 : digitCount 16 8 [48, 48, 48, 48, 48, 48, 52, 49] = 8 := by decide
  simp [decodeAnsiCList, digitCount, digitValueOf, utf8BytesOf, asciiUnicodeSpelling,
    escapeByte?, digitValue, h1, h2, k1, k2]

/-- Octal, hexadecimal and named escapes, and the NUL ending, decode
the same under both locale classes. -/
theorem decodeAnsiC_locale_independent :
    decodeAnsiCList .ascii [92, 120, 52, 49, 92, 49, 48, 49, 92, 110, 92, 99, 65, 92, 117, 48, 48, 48, 48, 114, 101, 115, 116] =
        [65, 65, 10, 1] ∧
      decodeAnsiCList .utf8 [92, 120, 52, 49, 92, 49, 48, 49, 92, 110, 92, 99, 65, 92, 117, 48, 48, 48, 48, 114, 101, 115, 116] =
        [65, 65, 10, 1] := by
  have h1 : digitValueOf.go 16 2 [52, 49, 92, 49, 48, 49, 92, 110, 92, 99, 65, 92, 117, 48, 48, 48, 48, 114, 101, 115, 116] 0 = 65 := by decide
  have h2 : digitValueOf.go 8 3 [49, 48, 49, 92, 110, 92, 99, 65, 92, 117, 48, 48, 48, 48, 114, 101, 115, 116] 0 = 65 := by decide
  have h3 : digitValueOf.go 16 4 [48, 48, 48, 48, 114, 101, 115, 116] 0 = 0 := by decide
  have k1 : digitCount 16 2 [52, 49, 92, 49, 48, 49, 92, 110, 92, 99, 65, 92, 117, 48, 48, 48, 48, 114, 101, 115, 116] = 2 := by decide
  have k2 : digitCount 8 3 [49, 48, 49, 92, 110, 92, 99, 65, 92, 117, 48, 48, 48, 48, 114, 101, 115, 116] = 3 := by decide
  have k3 : digitCount 16 4 [48, 48, 48, 48, 114, 101, 115, 116] = 4 := by decide
  constructor <;> simp [decodeAnsiCList, digitCount, digitValueOf, utf8BytesOf, asciiUnicodeSpelling,
    escapeByte?, digitValue, h1, h2, h3, k1, k2, k3, show (65 : UInt8) &&& 31 = 1 from by decide]

end BashLean.Parser
