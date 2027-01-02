import Init

namespace BashLean.Parser



/-- The encoding an effective locale uses for `\u` and `\U` escapes.
A single-byte locale has no multi-byte encoding for code points above
127, so such an escape fails closed instead of guessing a byte. -/
inductive AnsiCLocale where
  | utf8
  | singleByte
  deriving BEq, Repr

/-- The encoding a locale name selects. Only the names whose byte
encoding is known are accepted; anything else is rejected rather
than silently treated as UTF-8. -/
def ansiCLocaleOfName : String → Option AnsiCLocale
  | "C" => some .singleByte
  | "POSIX" => some .singleByte
  | "C.UTF-8" => some .utf8
  | "C.utf8" => some .utf8
  | "en_US.UTF-8" => some .utf8
  | "en_US.utf8" => some .utf8
  | _ => none

private def digitValue (b : UInt8) : Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else if 97 ≤ n && n ≤ 102 then n - 97 + 10
  else 16

/-- Read at most `limit` digits of `base` starting at `start`,
stopping at the first non-digit. Returns the value and the first
unread position. Written as a fold over the digit budget so the
decoder reduces definitionally and its contract can be checked by
the kernel. -/
private def readDigits (src : ByteArray) (start base limit : Nat) : Nat × Nat :=
  (List.range limit).foldl (fun acc k =>
    let (value, _) := acc
    let i := start + k
    if i ≥ src.size || i ≥ start + limit || digitValue src[i]! ≥ base then acc
    else (value * base + digitValue src[i]!, i + 1)) (0, start)

private def escapeByte? : Char → Option UInt8
  | 'a' => some 7 | 'b' => some 8 | 'e' | 'E' => some 27
  | 'f' => some 12 | 'n' => some 10 | 'r' => some 13
  | 't' => some 9 | 'v' => some 11
  | '\\' => some 92 | '\'' => some 39 | '"' => some 34 | '?' => some 63
  | _ => none

/-- Decode the contents of a dollar-single-quoted fragment under an
effective locale. Octal and hexadecimal escapes, named escapes and
control escapes produce bytes identically in every locale. A `\u` or
`\U` code point above 127 is encoded as UTF-8 under `.utf8` and
rejected under `.singleByte`; a code point at or below 127 is the
same single byte in both. Surrogates and code points above
`0x10ffff` are rejected in both. A NUL ends this fragment. Ordinary
words retain their original escape spelling in the AST. -/
def decodeAnsiCIn (loc : AnsiCLocale) (src : ByteArray) : Except String ByteArray :=
  let rec go (fuel i : Nat) (out : ByteArray) : Except String ByteArray :=
    match fuel with
    | 0 => .ok out
    | fuel + 1 =>
      if i ≥ src.size then .ok out
      else
        let b := src[i]!
        if b == 92 && i + 1 < src.size then
          let c := Char.ofNat src[i + 1]!.toNat
          match escapeByte? c with
          | some e => go fuel (i + 2) (out.push e)
          | none =>
            if c == 'c' && i + 2 < src.size then
              let ctrl := src[i + 2]!
              let b2 := if ctrl == 63 then 127 else ctrl &&& 31
              let j := if ctrl == 92 && src[i + 3]? == some 92 then i + 4 else i + 3
              if b2 == 0 then .ok out else go fuel j (out.push b2)
            else if digitValue src[i + 1]! < 8 || c == 'x' || c == 'u' || c == 'U' then
              let octal := digitValue src[i + 1]! < 8
              let start := if octal then i + 1 else i + 2
              let limit := if octal then 3 else if c == 'x' then 2
                else if c == 'u' then 4 else 8
              let (n, stop) := readDigits src start (if octal then 8 else 16) limit
              -- Without digits the slash and the following letter stay literal.
              if stop > start then
                if (c == 'u' || c == 'U') && n > 127 then
                  if n > 0x10ffff || (0xd800 ≤ n && n ≤ 0xdfff) then
                    .error "non-scalar Unicode escape"
                  else match loc with
                    | .utf8 => go fuel stop (out ++ (String.singleton (Char.ofNat n)).toUTF8)
                    | .singleByte =>
                      .error "non-ASCII Unicode escape in a single-byte locale"
                else if n.toUInt8 == 0 then .ok out
                else go fuel stop (out.push n.toUInt8)
              -- No digits: the slash and the following letter stay literal.
              else go fuel (i + 1) (out.push 92)
            -- An unknown escape keeps the backslash and the letter.
            else go fuel (i + 1) (out.push 92)
        else if b == 0 then .ok out
        else go fuel (i + 1) (out.push b)
  go src.size 0 ByteArray.empty

/-- Decode under the UTF-8 locale, as used for word expansion.
Heredoc delimiter binding uses `decodeAnsiCIn` with the effective
locale instead, so a single-byte locale does not accept a UTF-8
delimiter spelling. -/
def decodeAnsiC (src : ByteArray) : Except String ByteArray :=
  decodeAnsiCIn .utf8 src

/-- The UTF-8 wrapper is definitionally the locale-parameterized
decoder. -/
theorem decodeAnsiCIn_utf8_is_decodeAnsiC (src : ByteArray) :
    decodeAnsiCIn .utf8 src = decodeAnsiC src := by
  rfl

/-- Byte escapes are locale-independent: this spelling exercises
octal, hexadecimal, named and control escapes and decodes to the
same bytes in both locales. -/
theorem decodeAnsiCIn_singleByte_byteEscapes :
    decodeAnsiCIn .singleByte "\\xE9\\351\\n\\cA\\c?\\t".toUTF8 =
      .ok (ByteArray.mk #[233, 233, 10, 1, 127, 9]) := rfl

theorem decodeAnsiCIn_utf8_byteEscapes :
    decodeAnsiCIn .utf8 "\\xE9\\351\\n\\cA\\c?\\t".toUTF8 =
      .ok (ByteArray.mk #[233, 233, 10, 1, 127, 9]) := rfl

/-- ASCII code points are one byte in both locales. -/
theorem decodeAnsiCIn_ascii (loc : AnsiCLocale) :
    decodeAnsiCIn loc "\\u0041\\U00000042".toUTF8 =
      .ok (ByteArray.mk #[65, 66]) := by
  cases loc <;> rfl

/-- A code point above 127 is UTF-8 under `.utf8` and rejected
under `.singleByte`. -/
theorem decodeAnsiCIn_utf8_nonAscii :
    decodeAnsiCIn .utf8 "\\u00e9".toUTF8 =
      .ok (ByteArray.mk #[195, 169]) := rfl

theorem decodeAnsiCIn_singleByte_rejects_nonAscii :
    decodeAnsiCIn .singleByte "\\u00e9".toUTF8 =
      .error "non-ASCII Unicode escape in a single-byte locale" := rfl

/-- Surrogates are rejected in both locales. -/
theorem decodeAnsiCIn_rejects_surrogate (loc : AnsiCLocale) :
    decodeAnsiCIn loc "\\ud800".toUTF8 =
      .error "non-scalar Unicode escape" := by
  cases loc <;> rfl

/-- The hex control example used by the parser tests decodes
identically in both locales, since it uses no `\u` escape. -/
theorem decodeAnsiCIn_hex_control (loc : AnsiCLocale) :
    decodeAnsiCIn loc "\\x4e\\104".toUTF8 =
      .ok (ByteArray.mk #[78, 68]) := by
  cases loc <;> rfl

end BashLean.Parser
