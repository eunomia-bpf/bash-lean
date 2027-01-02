import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# Scalar subscripts

The statically determined integer-literal subscript fragment: reading a
subscript as an integer, in the same bases as Bash arithmetic, and
selecting the scalar value it names. `Env` models a variable as a single
string, which Bash reads as a one-element array: index `0` (and `-1`, by
the negative-index rule) selects the value, and every other index is
unset. The length form rejects negative indices, as Bash does.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Only unquoted literal and continuation parts may occur in a subscript
that is read as an integer. Bash keeps quotes and backslashes in a
subscript and reports an arithmetic error there. -/
def indexPartsOk : List WordPart → Bool
  | [] => true
  | .literal _ :: ps | .continuation :: ps => indexPartsOk ps
  | _ :: _ => false

/-- The bytes of a subscript made only of unquoted literals and
continuations, or `none` for any other part. Bash keeps quotes and
backslashes in a subscript and reports an arithmetic error there, so
they are not read as their expanded bytes. -/
def indexBytes : List WordPart → Option (List UInt8)
  | [] => some []
  | .literal b :: ps =>
    match indexBytes ps with
    | some rest => some (b.data.toList ++ rest)
    | none => none
  | .continuation :: ps => indexBytes ps
  | _ :: _ => none

/-- The digit value of `b` in `base` (8, 10 or 16), or a sentinel at or
above `base` when `b` is not a digit of that base. -/
def subscriptDigit (base : Nat) (b : UInt8) : Nat :=
  let n := b.toNat
  if base == 8 then if n < 48 ∨ 55 < n then 8 else n - 48
  else if base == 16 then
    if 48 ≤ n ∧ n ≤ 57 then n - 48 else if 65 ≤ n ∧ n ≤ 70 then n - 55
    else if 97 ≤ n ∧ n ≤ 102 then n - 87 else 16
  else if n < 48 ∨ 57 < n then 10 else n - 48

/-- The value of a nonempty list of digits of `base`, or `none` when any
byte is not a digit of that base. -/
def subscriptDigits (base : Nat) (ds : List UInt8) : Option Nat :=
  if ds.isEmpty || !ds.all (fun b => subscriptDigit base b < base) then none
  else some (ds.foldl (fun acc b => acc * base + subscriptDigit base b) 0)

/-- Read subscript bytes as an integer, as Bash arithmetic does: after
trimming surrounding spaces, an optional sign, then hex (`0x`/`0X`),
octal (a leading zero with more digits) or decimal digits. Empty and
all-space subscripts read as `0`. Magnitudes of `2 ^ 63` or more
overflow in Bash. -/
def subscriptInt? (bs : List UInt8) : Option Int :=
  let trimmed := (bs.dropWhile (· == 32)).reverse.dropWhile (· == 32) |>.reverse
  match trimmed with
  | [] => some 0
  | b :: rest =>
    let (neg, digits) := if b == 43 || b == 45 then (b == 45, rest) else (false, b :: rest)
    match digits with
    | 48 :: x :: ds =>
      if x == 120 || x == 88 then
        match subscriptDigits 16 ds with
        | some mag => if mag < 2 ^ 63 then some (if neg then -(mag : Int) else mag) else none
        | none => none
      else if digits.head? == some 48 && digits.length > 1 then
        match subscriptDigits 8 digits with
        | some mag => if mag < 2 ^ 63 then some (if neg then -(mag : Int) else mag) else none
        | none => none
      else match subscriptDigits 10 digits with
        | some mag => if mag < 2 ^ 63 then some (if neg then -(mag : Int) else mag) else none
        | none => none
    | _ =>
      if digits.head? == some 48 && digits.length > 1 then
        match subscriptDigits 8 digits with
        | some mag => if mag < 2 ^ 63 then some (if neg then -(mag : Int) else mag) else none
        | none => none
      else match subscriptDigits 10 digits with
        | some mag => if mag < 2 ^ 63 then some (if neg then -(mag : Int) else mag) else none
        | none => none

/-- The statically determined integer value of a subscript, or `none`.
Only unquoted literal and continuation parts are read; names,
operators, quotes and other parts reject. -/
def indexValue? (parts : List WordPart) : Option Int :=
  (indexBytes parts).bind subscriptInt?

/-- The scalar value selected by an integer index, or `none` for an
undecodable index. `Env` models a variable as a single string, which
Bash reads as a one-element array: index `0` selects the value (and so
does `-1`, by the negative-index rule), and every other index is
unset. An unset variable is unset at every index. -/
def scalarAt (env : Env) (n : String) (idx : Int) : Option (Option String) :=
  match idx with
  | 0 => some (Env.lookup env n)
  | -1 => some (Env.lookup env n)
  | _ => some none

/-- The scalar value selected by a subscript, for every parameter form
the static fragment accepts. A plain named variable without a subscript
is `0`. The length form rejects negative indices (`${#NAME[-1]}` is a
bad array subscript in Bash), but the value form does not. -/
def lookupScalarAt (env : Env) (p : Parameter (List WordPart)) (negOk : Bool) :
    Option (Option String) :=
  match p with
  | .variable name none =>
    match String.fromUTF8? name with
    | some n => some (Env.lookup env n)
    | none => none
  | .variable name (some (.index parts)) =>
    match String.fromUTF8? name with
    | some n =>
      match indexValue? parts with
      | some idx => if idx < 0 && !negOk then none else scalarAt env n idx
      | none => none
    | none => none
  | _ => none

/-- Expand a statically determined parameter: a plain named variable, or
a plain named variable with a statically determined integer-literal
subscript. All other parameters are not statically determined. -/
def expandParam (env : Env) : Parameter (List WordPart) → Option (List UInt8)
  | p =>
    match lookupScalarAt env p true with
    | some val => some (Option.getD (val.map (fun s => s.toUTF8.toList)) [])
    | none => none


end BashLean.Semantics
