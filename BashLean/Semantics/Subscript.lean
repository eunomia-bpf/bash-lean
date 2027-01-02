import BashLean.OS.Env
import BashLean.Parser.Parser

/-!
# Scalar subscripts

The pure index arithmetic behind `${NAME[i]}`: reading a statically
determined integer-literal subscript and selecting one element of a
scalar. A scalar in `Env` has only index `0`, which selects the value;
every other positive index is unset. Any negative index is a bad
subscript in Bash — unlike a real array, a scalar does not count from
the end — and rejects, in the value form and the length form alike.
These helpers depend only on `String`, `Int` and the word-part syntax;
`BashLean.Semantics.StaticWord` wires them into word expansion through
one lookup path.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The bytes of a subscript written only from unquoted literals and
continuations; any other part (quotes, escapes, expansions) is not a
statically determined integer literal. The bytes come from the
literal's `Array` directly, which the kernel reduces for literals. -/
def subscriptBytes? : List WordPart → Option (List UInt8)
  | [] => some []
  | .literal b :: ps => (subscriptBytes? ps).map (b.data.toList ++ ·)
  | .continuation :: ps => subscriptBytes? ps
  | _ :: _ => none

/-- The value of a hexadecimal digit byte. -/
def hexDigitValue (d : UInt8) : Nat :=
  let n := d.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else n - 97 + 10

/-- Whether a byte is a hexadecimal digit. -/
def isHexDigit (d : UInt8) : Bool :=
  (48 ≤ d.toNat && d.toNat ≤ 57) || (65 ≤ d.toNat && d.toNat ≤ 70) ||
    (97 ≤ d.toNat && d.toNat ≤ 102)

/-- Whether a subscript's expanded bytes are a statically determined
integer: after trimming surrounding spaces and tabs, an optional sign
followed by digits. A leading zero with more digits reads as octal, as
in Bash arithmetic, and an 8 or 9 there is an error; `0x` reads as
hexadecimal. Empty, all-space, named or non-digit subscripts are
dynamic. So is a magnitude of `2 ^ 63` or more, which overflows in
Bash. -/
def intIndex? (bs : List UInt8) : Option Int :=
  let trimmed := (bs.dropWhile (fun d => d == 32 || d == 9)).reverse.dropWhile
    (fun d => d == 32 || d == 9) |>.reverse
  match trimmed with
  | [] => none
  | b :: rest =>
    let (neg, digits) := if b == 43 || b == 45 then (b == 45, rest) else (false, b :: rest)
    match digits with
    | 48 :: 120 :: ds | 48 :: 88 :: ds =>
      if !ds.isEmpty && ds.all isHexDigit then
        let mag := ds.foldl (fun acc d => acc * 16 + hexDigitValue d) 0
        if mag < 2 ^ 63 then some (if neg then -(mag : Int) else (mag : Int)) else none
      else none
    | _ =>
      if !digits.isEmpty && digits.all (fun d => 48 ≤ d.toNat && d.toNat ≤ 57) &&
          (digits.head? != some 48 || digits.length ≤ 1 || digits.all (fun d => 48 ≤ d.toNat && d.toNat ≤ 55)) then
        let base := if digits.head? == some 48 && digits.length > 1 then 8 else 10
        let mag := digits.foldl (fun acc d => acc * base + (d.toNat - 48 : Nat)) 0
        if mag < 2 ^ 63 then some (if neg then -(mag : Int) else (mag : Int)) else none
      else none

/-- The statically determined integer index of a subscript, or `none`
when it is not an integer literal. -/
def subscriptIndex? (expr : List WordPart) : Option Int :=
  (subscriptBytes? expr).bind intIndex?

/-- Select one element of a scalar value, in the shape of `lookupVar`:
`some (some v)` selects a set value, `some none` selects an unset
element, and `none` rejects the subscript as Bash errors. Index `0`
selects the value itself, a negative index is a bad subscript, and a
positive index above `0` selects the unset element. -/
def selectScalar (val : Option String) (idx : Int) :
    Option (Option String) :=
  if idx = 0 then some val
  else if idx < 0 then none
  else some none

/-- The name and integer index of a scalar parameter: an unsubscripted
named variable is index `0`, and a subscripted one needs a
statically determined integer index. Array forms, positional and
special parameters have no scalar index. -/
@[simp]
def scalarNameAndIndex? : Parameter (List WordPart) → Option (String × Int)
  | .variable name none => (String.fromUTF8? name).map (·, 0)
  | .variable name (some (.index expr)) =>
    match String.fromUTF8? name, subscriptIndex? expr with
    | some n, some i => some (n, i)
    | _, _ => none
  | _ => none

/-- Look up a named variable at a statically determined scalar index. -/
@[simp]
def lookupScalar (env : Env) (p : Parameter (List WordPart)) :
    Option (Option String) :=
  match scalarNameAndIndex? p with
  | some (n, idx) => selectScalar (Env.lookup env n) idx
  | none => none

/-- Index `0` reads as zero. -/
theorem intIndex?_zero : intIndex? [48] = some 0 := by decide

/-- Index `-1` reads as minus one. -/
theorem intIndex?_neg_one : intIndex? [45, 49] = some (-1) := by decide

/-- Index `1` reads as one. -/
theorem intIndex?_one : intIndex? [49] = some 1 := by decide

/-- A leading-zero index reads as octal. -/
theorem intIndex?_octal_010 : intIndex? [48, 49, 48] = some 8 := by decide

/-- An 8 in an octal index is an error. -/
theorem intIndex?_octal_bad : intIndex? [48, 56] = none := by decide

/-- A `0x` index reads as hexadecimal. -/
theorem intIndex?_hex_one : intIndex? [48, 120, 49] = some 1 := by decide

/-- A name is not an integer index. -/
theorem intIndex?_name : intIndex? [120] = none := by decide

/-- An empty subscript is not an integer index. -/
theorem intIndex?_empty : intIndex? [] = none := by decide

/-- Surrounding spaces do not change an index. -/
theorem intIndex?_spaced : intIndex? [32, 48, 32] = some 0 := by decide

/-- Index `0` selects the value, set or unset. -/
@[simp]
theorem selectScalar_zero (val : Option String) :
    selectScalar val 0 = some val := by rfl

/-- A negative index is a bad subscript, set value or not. -/
theorem selectScalar_negative (val : Option String) :
    selectScalar val (-1) = none := by rfl

/-- A positive index above `0` selects the unset element. -/
theorem selectScalar_positive (val : Option String) (i : Nat) :
    selectScalar val ((i + 1 : Nat) : Int) = some none := by
  have h0 : ((i + 1 : Nat) : Int) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have h2 : ¬ ((i + 1 : Nat) : Int) < 0 := by omega
  simp only [selectScalar, h0, h2, if_false]

end BashLean.Semantics
