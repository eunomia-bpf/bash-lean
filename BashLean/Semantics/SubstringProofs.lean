import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Substring length gating

Proofs that `expandSubstring` reads the length only when the start
is inside the value, matching Bash's short-circuit for a start
before the value or strictly past its end.
-/

namespace BashLean.Semantics

/-- Substring with an out-of-range start expands to empty without
reading the length: its parts may be dynamic or invalid. -/
theorem expandIndirect_substring_some_out_of_range {env : Env} {n target v : String}
    {offset lenParts : List WordPart} {obs : List UInt8} {off : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hbo : boundsOk offset (some lenParts) = true)
    (ho : expandParts env offset = some obs) (hio : intBound? obs = some off)
    (hrange : substringStartInRange off v = false) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset (some lenParts)) =
      some [] := by
  simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, lookupScalar,
    fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hrange]

end BashLean.Semantics
