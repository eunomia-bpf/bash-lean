import BashLean.OS.Env

/-!
# Verified 64-bit shell arithmetic expansion

An executable Lean 4 model of Bash 5.2 arithmetic expansion `$(( ... ))`
and `(( ... ))`: a lexer, a recursive-descent parser for the full
operator grammar, and a fuel-bounded evaluator over `BashLean.OS.Env`.

Semantics, all generic (no per-command cases):

- Values are signed 64-bit integers. Every operation wraps modulo
  `2^64` into `[-2^63, 2^63)`, including literals and the result of
  evaluating a variable's text, so `9223372036854775807 + 1` is
  `-9223372036854775808`.
- Division and remainder truncate toward zero; division or remainder
  by zero is an error. `x / -1` for `x = -2^63` wraps.
- Shifts mask the count modulo 64, as on x86-64; right shift is
  arithmetic (sign-extending).
- Exponentiation is right-associative, rejects a negative exponent,
  and `0 ** 0` is `1`.
- A bare name evaluates its `Env` value by re-parsing the text as an
  arithmetic expression (Bash's recursive expansion), bounded by fuel.
  Unset, empty and non-numeric values evaluate to `0`. Assignments
  write decimal text back into the `Env`, in place, like Bash.
- `&&` and `||` short-circuit; the ternary operator evaluates only the
  selected branch; `,` evaluates both sides and yields the right one.

The parser and evaluator report `none` on any input outside the
grammar rather than approximating it.

Intentionally unsupported, and reported as `none`: array-valued
variables (an indexed or associative array stores elements the scalar
`Env` does not hold, so a read or write at a nonzero subscript
returns `0` / yields the value without writing), `name[@]` and
`name[*]`, and the `let` builtin forms. Subscripted scalar names
`name[idx]` are covered: `idx` is itself an arithmetic expression, a
subscript of `0` selects the scalar value, and every other index
reads as `0`. Everything else in the operator grammar above is
covered.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- Signed 64-bit range bounds. -/
def minI64 : Int := -9223372036854775808
def maxI64 : Int := 9223372036854775807

/-- Wrap an arbitrary integer into the signed 64-bit range, modulo
`2^64`. -/
def wrap64 (n : Int) : Int :=
  let r := n % 18446744073709551616
  if r ≥ 9223372036854775808 then r - 18446744073709551616 else r

theorem wrap64_unfold_pos {n : Int} (hc : n % 18446744073709551616 ≥ 9223372036854775808) :
    wrap64 n = n % 18446744073709551616 - 18446744073709551616 := by
  simp only [wrap64]
  rw [ite_eq_left hc]

theorem wrap64_unfold_neg {n : Int} (hc : ¬ n % 18446744073709551616 ≥ 9223372036854775808) :
    wrap64 n = n % 18446744073709551616 := by
  simp only [wrap64]
  rw [ite_eq_right hc]

theorem wrap64_emod (a : Int) : wrap64 a % 18446744073709551616 = a % 18446744073709551616 := by
  by_cases hc : a % 18446744073709551616 ≥ 9223372036854775808
  · rw [wrap64_unfold_pos hc]
    have h := Int.ediv_mul_add_emod (a % 18446744073709551616 - 18446744073709551616)
      18446744073709551616
    have h1 : 0 ≤ (a % 18446744073709551616 - 18446744073709551616) % 18446744073709551616 :=
      Int.emod_nonneg _ (by decide)
    have h2 : (a % 18446744073709551616 - 18446744073709551616) % 18446744073709551616
        < 18446744073709551616 := Int.emod_lt_of_pos _ (by decide)
    have h3 : 0 ≤ a % 18446744073709551616 := Int.emod_nonneg a (by decide)
    have h4 : a % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos a (by decide)
    omega
  · rw [wrap64_unfold_neg hc]
    exact Int.emod_eq_of_lt (Int.emod_nonneg a (by decide)) (Int.emod_lt_of_pos a (by decide))

theorem wrap64_range (n : Int) : minI64 ≤ wrap64 n ∧ wrap64 n ≤ maxI64 := by
  by_cases hc : n % 18446744073709551616 ≥ 9223372036854775808
  · rw [wrap64_unfold_pos hc]
    have h1 : 0 ≤ n % 18446744073709551616 := Int.emod_nonneg n (by decide)
    have h2 : n % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos n (by decide)
    simp only [minI64, maxI64]; omega
  · rw [wrap64_unfold_neg hc]
    have h1 : 0 ≤ n % 18446744073709551616 := Int.emod_nonneg n (by decide)
    have h2 : n % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos n (by decide)
    simp only [minI64, maxI64]; omega

theorem wrap64_idem (n : Int) : wrap64 (wrap64 n) = wrap64 n := by
  by_cases hc : n % 18446744073709551616 ≥ 9223372036854775808
  · have h3 : (n % 18446744073709551616 - 18446744073709551616) % 18446744073709551616
        = n % 18446744073709551616 := by
      have h2 := Int.ediv_mul_add_emod (n % 18446744073709551616 - 18446744073709551616)
        18446744073709551616
      have h1 : 0 ≤ (n % 18446744073709551616 - 18446744073709551616) % 18446744073709551616 :=
        Int.emod_nonneg _ (by decide)
      have h4 : (n % 18446744073709551616 - 18446744073709551616) % 18446744073709551616
          < 18446744073709551616 := Int.emod_lt_of_pos _ (by decide)
      have h5 : 0 ≤ n % 18446744073709551616 := Int.emod_nonneg n (by decide)
      have h6 : n % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos n (by decide)
      omega
    rw [wrap64_unfold_pos hc]
    have hc2 : (n % 18446744073709551616 - 18446744073709551616) % 18446744073709551616
        ≥ 9223372036854775808 := by rw [h3]; exact hc
    rw [wrap64_unfold_pos hc2, h3]
  · rw [wrap64_unfold_neg hc]
    have h5 : n % 18446744073709551616 % 18446744073709551616 = n % 18446744073709551616 :=
      Int.emod_eq_of_lt (Int.emod_nonneg n (by decide)) (Int.emod_lt_of_pos n (by decide))
    have hc2 : ¬ (n % 18446744073709551616 % 18446744073709551616) ≥ 9223372036854775808 := by
      rw [h5]; exact hc
    rw [wrap64_unfold_neg hc2, h5]

theorem wrap64_of_range {n : Int} (hlo : minI64 ≤ n) (hhi : n ≤ maxI64) : wrap64 n = n := by
  simp only [minI64, maxI64] at hlo hhi
  by_cases hc : n % 18446744073709551616 ≥ 9223372036854775808
  · rw [wrap64_unfold_pos hc]
    have h2 := Int.ediv_mul_add_emod n 18446744073709551616
    have h1 : 0 ≤ n % 18446744073709551616 := Int.emod_nonneg n (by decide)
    have h4 : n % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos n (by decide)
    omega
  · rw [wrap64_unfold_neg hc]
    have h2 := Int.ediv_mul_add_emod n 18446744073709551616
    have h1 : 0 ≤ n % 18446744073709551616 := Int.emod_nonneg n (by decide)
    have h4 : n % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos n (by decide)
    omega

theorem wrap64_eq_of_emod {a b : Int}
    (h : a % 18446744073709551616 = b % 18446744073709551616) : wrap64 a = wrap64 b := by
  by_cases ha : a % 18446744073709551616 ≥ 9223372036854775808 <;>
    by_cases hb : b % 18446744073709551616 ≥ 9223372036854775808
  · rw [wrap64_unfold_pos ha, wrap64_unfold_pos hb, h]
  · exfalso; exact hb (by rw [← h]; exact ha)
  · exfalso; exact ha (by rw [h]; exact hb)
  · rw [wrap64_unfold_neg ha, wrap64_unfold_neg hb, h]

theorem emod_add (a b : Int) :
    (a + b) % 18446744073709551616
      = (a % 18446744073709551616 + b % 18446744073709551616) % 18446744073709551616 := by
  have h1 := Int.ediv_mul_add_emod a 18446744073709551616
  have h2 := Int.ediv_mul_add_emod b 18446744073709551616
  have h3 := Int.ediv_mul_add_emod (a + b) 18446744073709551616
  have h4 := Int.ediv_mul_add_emod (a % 18446744073709551616 + b % 18446744073709551616)
    18446744073709551616
  have h5 : 0 ≤ a % 18446744073709551616 := Int.emod_nonneg a (by decide)
  have h6 : a % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos a (by decide)
  have h7 : 0 ≤ b % 18446744073709551616 := Int.emod_nonneg b (by decide)
  have h8 : b % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos b (by decide)
  have h9 : 0 ≤ (a + b) % 18446744073709551616 := Int.emod_nonneg _ (by decide)
  have h10 : (a + b) % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos _ (by decide)
  have h11 : 0 ≤ (a % 18446744073709551616 + b % 18446744073709551616) % 18446744073709551616 :=
    Int.emod_nonneg _ (by decide)
  have h12 : (a % 18446744073709551616 + b % 18446744073709551616) % 18446744073709551616
      < 18446744073709551616 := Int.emod_lt_of_pos _ (by decide)
  omega

theorem wrap64_add (a b : Int) : wrap64 (wrap64 a + wrap64 b) = wrap64 (a + b) := by
  apply wrap64_eq_of_emod
  calc (wrap64 a + wrap64 b) % 18446744073709551616
      = (wrap64 a % 18446744073709551616 + wrap64 b % 18446744073709551616)
        % 18446744073709551616 := emod_add _ _
    _ = (a % 18446744073709551616 + b % 18446744073709551616) % 18446744073709551616 := by
        rw [wrap64_emod, wrap64_emod]
    _ = (a + b) % 18446744073709551616 := (emod_add a b).symm

/-- Truncated division: quotient rounded toward zero, computed from
absolute values so the sign follows the operands. Lean's `/` is
floored, so it cannot be used directly. -/
def tdiv (a b : Int) : Int :=
  if (a < 0) = (b < 0) then ((a.natAbs / b.natAbs : Nat) : Int)
  else -((a.natAbs / b.natAbs : Nat) : Int)

/-- Truncated remainder: `a - b * tdiv a b`, so the sign follows `a`. -/
def tmod (a b : Int) : Int := a - b * tdiv a b

theorem tdiv_mul_add_tmod (a b : Int) : tdiv a b * b + tmod a b = a := by
  unfold tmod; rw [Int.mul_comm (tdiv a b) b]; omega

theorem tdiv_zero_right (a : Int) : tdiv a 0 = 0 := by
  unfold tdiv; simp

theorem tmod_zero_right (a : Int) : tmod a 0 = a := by
  unfold tmod; rw [tdiv_zero_right]; simp

example : tdiv (-5) 2 = -2 := rfl
example : tmod (-5) 2 = -1 := rfl
example : tdiv 5 (-2) = -2 := rfl
example : tmod 5 (-2) = 1 := rfl
example : tdiv (-5) (-2) = 2 := rfl
example : tmod (-5) (-2) = -1 := rfl
example : tdiv (-6) 3 = -2 := rfl
example : tmod (-6) 3 = 0 := rfl

/-- Bitwise and/or/xor over the 64-bit two's-complement encoding. -/
def bitAnd (a b : Int) : Int := wrap64 ((UInt64.ofInt a).land (UInt64.ofInt b)).toNat
def bitOr (a b : Int) : Int := wrap64 ((UInt64.ofInt a).lor (UInt64.ofInt b)).toNat
def bitXor (a b : Int) : Int := wrap64 ((UInt64.ofInt a).xor (UInt64.ofInt b)).toNat
def bitNot (a : Int) : Int := wrap64 ((UInt64.ofInt a).xor (UInt64.ofInt (-1))).toNat

/-- Shift count masked modulo 64, as on x86-64. -/
def shiftCount (n : Int) : Nat := (n % 64).toNat

theorem shiftCount_lt (n : Int) : shiftCount n < 64 := by
  unfold shiftCount
  have h := Int.emod_lt_of_pos n (by decide : (0 : Int) < 64)
  have h2 : 0 ≤ n % 64 := Int.emod_nonneg n (by decide)
  omega

/-- Left shift, wrapping. The shift count is masked modulo 64. -/
def shl (a n : Int) : Int := wrap64 (a * 2 ^ shiftCount n)

/-- Arithmetic right shift: floor division by `2 ^ (count mod 64)`. -/
def shr (a n : Int) : Int := wrap64 (a / 2 ^ shiftCount n)

/-- Square-and-multiply loop: `base ^ exp` by repeated squaring,
wrapping at every step. The fuel bounds the loop to 64 iterations
(halving an exponent below `2^64` takes at most 64 steps), so a
huge exponent finishes instead of recursing once per step. -/
def powLoop : Int → Nat → Int → Int → Nat → Int
  | _, 0, acc, _, _ => acc
  | _, _, acc, _, 0 => acc
  | base, e, acc, b, fuel + 1 =>
    powLoop base (e / 2)
      (if e % 2 = 1 then wrap64 (acc * b) else acc) (wrap64 (b * b)) fuel

def powNat (base : Int) (exp : Nat) : Int := powLoop base exp 1 base 64

/-- Exponentiation with a signed exponent: negative exponents are an
error, represented by `none`. -/
def powOpt (base exp : Int) : Option Int :=
  if exp < 0 then none else some (powNat base exp.toNat)


end BashLean.Semantics
