import BashLean.Semantics.StaticWord

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Substring expansion proofs

Bridges between `expandIndirect`'s `${NAME:offset[:length]}` handling
and the pure `substringOf` cut in `BashLean.Semantics.Substring`.
-/

namespace BashLean.Semantics

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toUTF8 (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

/-- Decoding a byte array's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n :=
  fromUTF8?_toUTF8 n

/-- Substring with no length applies to the resolved value, whether
the start is in range, past the end, or before the value. -/
theorem expandIndirect_substring_none {env : Env} {n target v : String}
    {offset : List WordPart} {obs : List UInt8} {off : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hbo : boundsOk offset none = true) (ho : expandParts env offset = some obs)
    (hio : intBound? obs = some off) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset none) =
      substringOf off none v := by
  by_cases h1 : ((if off < 0 then (v.length : Int) + off else off) < 0)
  · have hd1 : decide (((if off < 0 then (v.length : Int) + off else off) < 0)) = true :=
      decide_eq_true h1
    simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hd1]
    exact (substringOf_start_neg_none v h1).symm
  · by_cases h2 : ((v.length : Int) <
        (if off < 0 then (v.length : Int) + off else off))
    · have hd1 : decide (((if off < 0 then (v.length : Int) + off else off) < 0)) = false :=
        decide_eq_false h1
      have hd2 : decide (((v.length : Int) <
          (if off < 0 then (v.length : Int) + off else off))) = true :=
        decide_eq_true h2
      simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
        fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hd1, hd2]
      exact (substringOf_start_past_none v h2).symm
    · have hd1 : decide (((if off < 0 then (v.length : Int) + off else off) < 0)) = false :=
        decide_eq_false h1
      have hd2 : decide (((v.length : Int) <
          (if off < 0 then (v.length : Int) + off else off))) = false :=
        decide_eq_false h2
      simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
        fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hd1, hd2]

/-- Substring with a length applies to the resolved value when the
start is in range. -/
theorem expandIndirect_substring_some {env : Env} {n target v : String}
    {offset lenParts : List WordPart} {obs lbs : List UInt8} {off : Int} {len : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hbo : boundsOk offset (some lenParts) = true)
    (ho : expandParts env offset = some obs) (hio : intBound? obs = some off)
    (hlb : expandParts env lenParts = some lbs) (hilb : intBound? lbs = some len)
    (hstart : ¬ ((if off < 0 then (v.length : Int) + off else off) < 0) ∧
      ¬ ((v.length : Int) <
        (if off < 0 then (v.length : Int) + off else off))) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset (some lenParts)) =
      substringOf off (some len) v := by
  have hd1 : decide (((if off < 0 then (v.length : Int) + off else off) < 0)) = false :=
    decide_eq_false hstart.1
  have hd2 : decide (((v.length : Int) <
      (if off < 0 then (v.length : Int) + off else off))) = false :=
    decide_eq_false hstart.2
  simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
    fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hlb, hilb, hd1, hd2]

/-- A start strictly past the end is empty without reading the length
at all, so the length may be dynamic or not read as a constant. -/
theorem expandIndirect_substring_past {env : Env} {n target v : String}
    {offset lenParts : List WordPart} {obs : List UInt8} {off : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hbo : boundsOk offset (some lenParts) = true)
    (ho : expandParts env offset = some obs) (hio : intBound? obs = some off)
    (hstart : ((if off < 0 then (v.length : Int) + off else off) < 0) ∨
      ((v.length : Int) < (if off < 0 then (v.length : Int) + off else off))) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset (some lenParts)) =
      some [] := by
  cases hstart with
  | inl h1 =>
      have hd1 : decide (((if off < 0 then (v.length : Int) + off else off) < 0)) = true :=
        decide_eq_true h1
      simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
        fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hd1]
  | inr h2 =>
      have hd2 : decide (((v.length : Int) <
          (if off < 0 then (v.length : Int) + off else off))) = true :=
        decide_eq_true h2
      simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
        fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hd2]


end BashLean.Semantics
