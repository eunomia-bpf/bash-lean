import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Substring expansion proofs

The indirect `${!REF:offset[:length]}` forms delegate to
`expandSubstring`, with the length skipped when the start is
before the value or strictly past its end.
-/

namespace BashLean.Semantics

/-- Substring with no length applies to the resolved value. -/
theorem expandIndirect_substring_none {env : Env} {n target v : String}
    {offset : List WordPart} {obs : List UInt8} {off : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hbo : boundsOk offset none = true) (ho : expandParts env offset = some obs)
    (hio : intBound? obs = some off) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset none) =
      substringOf off none v := by
  by_cases hg : (if off < 0 then (v.length : Int) + off else off) < 0 ||
      (v.length : Int) < (if off < 0 then (v.length : Int) + off else off)
  · have hg' : ((if off < 0 then (v.length : Int) + off else off) < 0 ||
        (v.length : Int) < (if off < 0 then (v.length : Int) + off else off)) = true := by
      simp [hg]
    simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hg']
    unfold substringOf
    show some [] = (if ((if off < 0 then (v.length : Int) + off else off) < 0 ||
      (v.length : Int) < (if off < 0 then (v.length : Int) + off else off)) = true
      then some [] else _)
    rw [hg']
    simp
  · have hg' : ((if off < 0 then (v.length : Int) + off else off) < 0 ||
        (v.length : Int) < (if off < 0 then (v.length : Int) + off else off)) = false := by
      simp [hg]
    simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hg']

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
  by_cases hg : (if off < 0 then (v.length : Int) + off else off) < 0 ||
      (v.length : Int) < (if off < 0 then (v.length : Int) + off else off)
  · have hg' : ((if off < 0 then (v.length : Int) + off else off) < 0 ||
        (v.length : Int) < (if off < 0 then (v.length : Int) + off else off)) = true := by
      simp [hg]
    simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hg']
    unfold substringOf
    show some [] = (if ((if off < 0 then (v.length : Int) + off else off) < 0 ||
      (v.length : Int) < (if off < 0 then (v.length : Int) + off else off)) = true
      then some [] else _)
    rw [hg']
    simp
  · have hg' : ((if off < 0 then (v.length : Int) + off else off) < 0 ||
        (v.length : Int) < (if off < 0 then (v.length : Int) + off else off)) = false := by
      simp [hg]
    simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hlb, hilb, hg']

end BashLean.Semantics
