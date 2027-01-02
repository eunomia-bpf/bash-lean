import BashLean.Semantics.StaticWord
import BashLean.Semantics.NameLists
import BashLean.Semantics.StaticWordQuery
import BashLean.Semantics.StaticWordProofs
import BashLean.OS.Env

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Indirect case-conversion proofs

Proofs that indirect `${!NAME^pat}` / `${!NAME~pat}` expansions apply
case conversion and toggling to the resolved variable through the
same expanders as the direct forms. Kept in their own module so
`StaticWordProofs` stays under the 800-line cap.
-/

namespace BashLean.Semantics

/-- Case conversion applies to the resolved value, with no pattern. -/
theorem expandIndirect_changeCase_none {env : Env} {n target v : String}
    {upper all : Bool} (h : Env.lookup env n = some target)
    (hname : isVarName target = true) (hv : Env.lookup env target = some v)
    (hs : caseSupported none v.toByteArray.toList = true) :
    expandIndirect env (.variable n.toUTF8 none) (.changeCase upper all none) =
      some (applyCase upper all none v.toUTF8.toList) := by
  simp [expandIndirect, resolveIndirect, expandChangeCase, lookupVar, varName?,
    fromUTF8?_toByteArray, h, hname, hv, hs]

/-- Case conversion applies to the resolved value, with a compiled
pattern. -/
theorem expandIndirect_changeCase_pattern {env : Env} {n target v : String}
    {upper all : Bool} {pattern : List WordPart} {toks : List GlobTok}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v) (hp : compilePattern env pattern = some toks)
    (hs : caseSupported (some toks) v.toByteArray.toList = true)
    (hne : toks ≠ []) :
    expandIndirect env (.variable n.toUTF8 none) (.changeCase upper all (some pattern)) =
      some (applyCase upper all (some toks) v.toByteArray.toList) := by
  cases toks with
  | nil => exact absurd rfl hne
  | cons t ts => simp [expandIndirect, resolveIndirect, expandChangeCase, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hname, hv, hp, hs]

/-- Toggle case applies to the resolved value, with no pattern. -/
theorem expandIndirect_toggleCase_none {env : Env} {n target v : String}
    {all : Bool} (h : Env.lookup env n = some target)
    (hname : isVarName target = true) (hv : Env.lookup env target = some v)
    (hs : caseSupported none v.toByteArray.toList = true) :
    expandIndirect env (.variable n.toUTF8 none) (.toggleCase all none) =
      some (toggleApply all none v.toUTF8.toList) := by
  simp [expandIndirect, resolveIndirect, expandToggleCase, lookupVar, varName?,
    fromUTF8?_toByteArray, h, hname, hv, hs]

/-- Toggle case applies to the resolved value, with a compiled pattern. -/
theorem expandIndirect_toggleCase_pattern {env : Env} {n target v : String}
    {all : Bool} {pattern : List WordPart} {toks : List GlobTok}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v) (hp : compilePattern env pattern = some toks)
    (hs : caseSupported (some toks) v.toByteArray.toList = true)
    (hne : toks ≠ []) :
    expandIndirect env (.variable n.toUTF8 none) (.toggleCase all (some pattern)) =
      some (toggleApply all (some toks) v.toByteArray.toList) := by
  cases toks with
  | nil => exact absurd rfl hne
  | cons t ts => simp [expandIndirect, resolveIndirect, expandToggleCase, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hname, hv, hp, hs]

end BashLean.Semantics
