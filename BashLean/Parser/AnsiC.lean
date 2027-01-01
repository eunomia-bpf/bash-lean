import Init

namespace BashLean.Parser

private def digitValue (b : UInt8) : Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else if 97 ≤ n && n ≤ 102 then n - 97 + 10
  else 16

private def readDigits (src : ByteArray) (start base limit : Nat) : Nat × Nat := Id.run do
  let mut value := 0
  let mut endPos := start
  for i in [start:min src.size (start + limit)] do
    let d := digitValue src[i]!
    if d >= base then break
    value := value * base + d
    endPos := i + 1
  return (value, endPos)

private def escapeByte? : Char → Option UInt8
  | 'a' => some 7 | 'b' => some 8 | 'e' | 'E' => some 27
  | 'f' => some 12 | 'n' => some 10 | 'r' => some 13
  | 't' => some 9 | 'v' => some 11
  | '\\' => some 92 | '\'' => some 39 | '"' => some 34 | '?' => some 63
  | _ => none

/-- Decode the contents of a dollar-single-quoted fragment for a UTF-8
locale. Octal and hexadecimal escapes produce bytes. A NUL ends this
fragment. Ordinary words retain their original escape spelling in the AST. -/
def decodeAnsiC (src : ByteArray) : Except String ByteArray := do
  let mut out := ByteArray.empty
  let mut i := 0
  for _ in [:src.size] do
    if i >= src.size then break
    let mut b := src[i]!
    i := i + 1
    if b == 92 && i < src.size then
      let c := Char.ofNat src[i]!.toNat
      if let some escaped := escapeByte? c then
        b := escaped
        i := i + 1
      else if c == 'c' && i + 1 < src.size then
        let ctrl := src[i + 1]!
        b := if ctrl == 63 then 127 else ctrl &&& 31
        i := i + 2
        if ctrl == 92 && src[i]? == some 92 then i := i + 1
      else if digitValue src[i]! < 8 || "xuU".contains c then
        let octal := digitValue src[i]! < 8
        let start := if octal then i else i + 1
        let limit := if octal then 3 else if c == 'x' then 2 else if c == 'u' then 4 else 8
        let (n, stop) := readDigits src start (if octal then 8 else 16) limit
        -- Without digits the slash and the following letter stay literal.
        if stop > start then
          i := stop
          if (c == 'u' || c == 'U') && n > 127 then
            if n > 0x10ffff || (0xd800 ≤ n && n ≤ 0xdfff) then
              throw "non-scalar Unicode escape"
            out := out ++ (String.singleton (Char.ofNat n)).toUTF8
            continue
          b := n.toUInt8
    if b == 0 then break
    out := out.push b
  return out

end BashLean.Parser
