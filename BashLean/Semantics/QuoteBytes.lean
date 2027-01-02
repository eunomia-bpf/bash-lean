/-!
# Re-quoting a value for `${NAME@Q}` / `${NAME@A}`

The bytewise quoting behind `${NAME@Q}` and `${NAME@A}`: a
single-quoted string when every byte is printable ASCII or part of a
well-formed UTF-8 character, otherwise a `$'…'` ANSI-C string in which
only non-printable or invalid bytes are escaped. Well-formed means
what Bash prints unescaped in a UTF-8 locale: no overlong form, no
surrogate, at most `0x10FFFF`, and no control, line or paragraph
separator, or noncharacter (`…FFFE` / `…FFFF`).
-/

namespace BashLean.Semantics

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

/-- Is a byte printable ASCII? -/
def isPrintableByte (b : UInt8) : Bool := 32 ≤ b && b ≤ 126

/-- Single-quoted form: every embedded quote becomes `'\''`, other bytes
pass through unchanged. -/
def plainQuoted (bytes : List UInt8) : List UInt8 :=
  39 :: bytes.flatMap (fun b => if b = 39 then [39, 92, 39, 39] else [b]) ++ [39]

/-- Is `b` a UTF-8 continuation byte? -/
def contByte (b : UInt8) : Bool := 128 ≤ b.toNat && b.toNat ≤ 191

/-- Does the two-byte sequence starting at `b` (with second byte `c`)
name a printable character? `194` needs at least `160`, which
excludes both the overlong `192`/`193` leads and the C1 controls. -/
def utf8TwoOk (b c : UInt8) : Bool :=
  194 ≤ b.toNat && contByte c && (b.toNat ≠ 194 ∨ 160 ≤ c.toNat)

/-- Does the three-byte sequence starting at `b` (second byte `c`,
third `d`) name a printable character? `224` needs at least `160`
(overlong), `237` stays at or below `159` (surrogates), and the
line and paragraph separators `2028`/`2029` and the noncharacters
`FFFE`/`FFFF` are excluded. -/
def utf8ThreeOk (b c d : UInt8) : Bool :=
  contByte c && contByte d &&
    (224 < b.toNat ∨ (b.toNat = 224 && 160 ≤ c.toNat)) &&
    (b.toNat ≠ 237 ∨ c.toNat ≤ 159) &&
    !(b.toNat = 226 && c.toNat = 128 && (d.toNat = 168 ∨ d.toNat = 169)) &&
    !(b.toNat = 239 && c.toNat = 191 && (d.toNat = 190 ∨ d.toNat = 191))

/-- Does the four-byte sequence starting at `b` (second byte `c`,
third `d`, fourth `e`) name a printable character? `240` needs at
least `144` (overlong), `244` stays at or below `143`
(`0x10FFFF`), and the noncharacters ending in `FFFE`/`FFFF` are
excluded. -/
def utf8FourOk (b c d e : UInt8) : Bool :=
  contByte c && contByte d && contByte e &&
    (240 < b.toNat ∨ (b.toNat = 240 && 144 ≤ c.toNat)) &&
    (b.toNat ≠ 244 ∨ c.toNat ≤ 143) &&
    !(c.toNat = 191 && d.toNat = 191 && (e.toNat = 190 ∨ e.toNat = 191))

/-- Every byte of `bs` belongs to a printable, well-formed UTF-8
character, with fuel. A head byte that starts no such character
fails the whole run. -/
def allPrintableUtf8Fuel : Nat → List UInt8 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | fuel + 1, b :: bs =>
    match bs with
    | [] => isPrintableByte b
    | c :: cs =>
      if b < 128 then isPrintableByte b && allPrintableUtf8Fuel fuel bs
      else if b < 192 then false
      else if b < 224 then utf8TwoOk b c && allPrintableUtf8Fuel fuel cs
      else if b < 240 then
        match cs with
        | d :: cs' => utf8ThreeOk b c d && allPrintableUtf8Fuel fuel cs'
        | [] => false
      else if b < 245 then
        match cs with
        | d :: e :: cs' => utf8FourOk b c d e && allPrintableUtf8Fuel fuel cs'
        | _ => false
      else false

/-- Every byte of `bs` belongs to a printable, well-formed UTF-8
character. -/
def allPrintableUtf8 (bs : List UInt8) : Bool := allPrintableUtf8Fuel (bs.length + 1) bs

/-- `$'…'` body with fuel: printable, well-formed UTF-8 characters
pass through whole, ASCII bytes go through `quoteByteAnsi`, and
every invalid byte is escaped on its own as a three-digit octal
escape. -/
def quoteAnsiSegmentsFuel : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: bs =>
    match bs with
    | [] => quoteByteAnsi b
    | c :: cs =>
      if b < 128 then quoteByteAnsi b ++ quoteAnsiSegmentsFuel fuel bs
      else if b < 192 then quoteByteAnsi b ++ quoteAnsiSegmentsFuel fuel bs
      else if b < 224 then
        if utf8TwoOk b c then [b, c] ++ quoteAnsiSegmentsFuel fuel cs
        else quoteByteAnsi b ++ quoteAnsiSegmentsFuel fuel bs
      else if b < 240 then match cs with
        | d :: cs' =>
          if utf8ThreeOk b c d then [b, c, d] ++ quoteAnsiSegmentsFuel fuel cs'
          else quoteByteAnsi b ++ quoteAnsiSegmentsFuel fuel bs
        | [] => quoteByteAnsi b ++ quoteByteAnsi c
      else if b < 245 then match cs with
        | d :: e :: cs' =>
          if utf8FourOk b c d e then [b, c, d, e] ++ quoteAnsiSegmentsFuel fuel cs'
          else quoteByteAnsi b ++ quoteAnsiSegmentsFuel fuel bs
        | d :: [] => quoteByteAnsi b ++ quoteByteAnsi c ++ quoteByteAnsi d
        | [] => quoteByteAnsi b ++ quoteByteAnsi c
      else quoteByteAnsi b ++ quoteAnsiSegmentsFuel fuel bs

/-- `$'…'` body of a value. -/
def quoteAnsiSegments (bs : List UInt8) : List UInt8 :=
  quoteAnsiSegmentsFuel (bs.length + 1) bs

/-- Re-quote a value byte-wise as GNU Bash 5.2 does for
`${NAME@Q}`: a single-quoted string when every byte is printable
ASCII or part of a well-formed UTF-8 character, otherwise a
`$'…'` ANSI-C string in which only non-printable or invalid bytes
are escaped. A value that is exactly one single quote is the
exception: Bash prints `\'` there, not the close-escape-reopen
form. -/
def quoteBytes (bytes : List UInt8) : List UInt8 :=
  if bytes == [39] then [92, 39]
  else if allPrintableUtf8 bytes then plainQuoted bytes
  else [36, 39] ++ quoteAnsiSegments bytes ++ [39]

end BashLean.Semantics
