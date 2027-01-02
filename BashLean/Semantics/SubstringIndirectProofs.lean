import BashLean.Semantics.StaticWord

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Indirect substring proofs

The indirect `${!REF:offset[:length]}` forms apply `substringOf` to the
resolved value; a start strictly past the end (or before the value)
is empty without reading the length, as in Bash.
-/

namespace BashLean.Semantics

theorem fromUTF8?_toByteArray_substring (n : String) :
    String.fromUTF8? n.toByteArray = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

/-- Substring with no length applies to the resolved value. -/
theorem expandIndirect_substring_none {env : Env} {n target v : String}
    {offset : List WordPart} {obs : List UInt8} {off : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hbo : boundsOk offset none = true) (ho : expandParts env offset = some obs)
    (hio : intBound? obs = some off) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset none) =
      substringOf off none v := by
  by_cases hrange : startOf off v < 0 || (v.length : Int) < startOf off v
  · simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
      fromUTF8?_toByteArray_substring, h, hname, hv, hbo, ho, hio, hrange, substringOf]
  · simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
      fromUTF8?_toByteArray_substring, h, hname, hv, hbo, ho, hio, hrange]

/-- Substring with a length applies to the resolved value. -/
theorem expandIndirect_substring_some {env : Env} {n target v : String}
    {offset lenParts : List WordPart} {obs lbs : List UInt8} {off : Int} {len : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hbo : boundsOk offset (some lenParts) = true)
    (ho : expandParts env offset = some obs) (hio : intBound? obs = some off)
    (hlb : expandParts env lenParts = some lbs) (hilb : intBound? lbs = some len) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset (some lenParts)) =
      substringOf off (some len) v := by
  by_cases hrange : startOf off v < 0 || (v.length : Int) < startOf off v
  · simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
      fromUTF8?_toByteArray_substring, h, hname, hv, hbo, ho, hio, hrange, substringOf]
  · simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
      fromUTF8?_toByteArray_substring, h, hname, hv, hbo, ho, hio, hlb, hilb, hrange]

end BashLean.Semantics
