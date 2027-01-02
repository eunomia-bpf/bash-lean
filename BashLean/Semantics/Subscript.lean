/-!
# Subscript constants

The pure arithmetic-constant reading behind a scalar subscript
`NAME[idx]`: the integer a bare constant literal reads as, shared by
`BashLean.Semantics.StaticWord`'s subscript selection. These helpers
depend on nothing but `String` and `Int`.
-/

namespace BashLean.Semantics

/-- The value of a hexadecimal digit character, or `16` when it is not one. -/
def hexDigitValue (d : Char) : Nat :=
  let n := d.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else if 97 ≤ n && n ≤ 102 then n - 97 + 10
  else 16

/-- The arithmetic constant a subscript literal reads as, or `none` when
it is not a bare constant: optional surrounding spaces, an optional
sign, then a decimal, octal (leading `0`) or hexadecimal (`0x`)
literal. A non-digit, a missing digit, or a magnitude of `2 ^ 63` or
more is rejected, as Bash rejects it. -/
def subscriptValue? (s : String) : Option Int :=
  let trimmed := (s.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ' ') |>.reverse
  match trimmed with
  | [] => some 0
  | c :: rest =>
    let (neg, digits) := if c == '+' || c == '-' then (c == '-', rest) else (false, c :: rest)
    match digits with
    | [] => none
    | '0' :: 'x' :: ds | '0' :: 'X' :: ds =>
      if ds.isEmpty || !ds.all (fun d => hexDigitValue d < 16) then none
      else
        let mag := ds.foldl (fun acc d => min (2 ^ 63) (acc * 16 + hexDigitValue d)) 0
        if mag < 2 ^ 63 then some (if neg then -((mag : Int)) else (mag : Int)) else none
    | _ =>
      if !(digits.head? == some '0' && digits.length > 1 →
          digits.all (fun d => d.isDigit && d.toNat < 56)) ||
          !digits.all (fun d => d.isDigit) then none
      else
        let base := if digits.head? == some '0' && digits.length > 1 then 8 else 10
        let mag := digits.foldl (fun acc d => min (2 ^ 63) (acc * base + (d.toNat - 48 : Nat))) 0
        if mag < 2 ^ 63 then some (if neg then -((mag : Int)) else (mag : Int)) else none


end BashLean.Semantics
