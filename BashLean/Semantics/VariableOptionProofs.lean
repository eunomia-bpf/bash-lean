import BashLean.Semantics.ControlFlow
import BashLean.Semantics.BraceLiteralProofs

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## `[[ -v name ]]` and `[[ -o name ]]`

`variableSet` and `shellOption` answer the two remaining
statically determined unary conditionals from the current
environment and the shell options the evaluator tracks. These
proofs are unbounded: they hold for every environment and every
name, not for sampled instances. -/

/-- A bound plain variable name answers `true` for `[[ -v … ]]`,
whatever its value, including the empty value. -/
theorem variableSet_of_lookup (env : Env) {n v : String}
    (hn : isVarName n = true) (hl : Env.lookup env n = some v) :
    variableSet env n = true := by
  simp [variableSet, hn, hl]

/-- An unbound name answers `false`, whatever its spelling. -/
theorem variableSet_of_not_lookup (env : Env) {n : String}
    (hl : Env.lookup env n = none) :
    variableSet env n = false := by
  simp [variableSet, hl]

/-- A spelling that is not a plain variable name answers `false`,
bound or not: empty, digit-led, space-containing and subscripted
names are not plain names. -/
theorem variableSet_of_not_name (env : Env) {n : String}
    (hn : isVarName n = false) :
    variableSet env n = false := by
  simp [variableSet, hn]

/-- The empty name is not a plain variable name, so it answers
`false` in every environment. -/
theorem variableSet_empty_name (env : Env) : variableSet env "" = false :=
  variableSet_of_not_name env (by decide)

/-- `braceexpand` is the one option the evaluator tracks as on. -/
theorem shellOption_braceexpand : shellOption "braceexpand" = true := rfl

/-- Every other option name answers `false`: off or unknown. -/
theorem shellOption_ne_braceexpand {n : String} (h : n ≠ "braceexpand") :
    shellOption n = false := by
  simp [shellOption, h]

/-- A literal operand expands to its own spelling. -/
theorem staticString?_of_lit (env : Env) (s : String) :
    staticString? env ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩ = some s := by
  have h : staticWord? env ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩ = some s.toUTF8.toList := by
    rw [staticWord?_of_expandParts (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; rfl)]
    simp [expandParts, expandPart]
  rw [staticString?, h]
  simp [fromUTF8?_toByteArray_toList]

/-- Evaluating `[[ -v x ]]` on a bound plain name yields `true`
and leaves the environment unchanged, at any fuel above zero. -/
theorem evalConditionalBool_variableSet_true (fuel : Nat) (world : World)
    {env : Env} {n : String}
    (hn : isVarName n = true) (hl : Env.lookup env n = some "1") :
    evalConditionalBool (fuel + 1) world env
        (.unary .variableSet ⟨⟨0, 0⟩, [.literal n.toUTF8]⟩) =
      some (true, env) := by
  simp only [evalConditionalBool, isFileTest, staticString?_of_lit]
  simp [variableSet, hn, hl]

/-- Evaluating `[[ -v x ]]` on an unbound plain name yields
`false` and leaves the environment unchanged. -/
theorem evalConditionalBool_variableSet_unset (fuel : Nat) (world : World)
    {env : Env} {n : String}
    (hn : isVarName n = true) (hl : Env.lookup env n = none) :
    evalConditionalBool (fuel + 1) world env
        (.unary .variableSet ⟨⟨0, 0⟩, [.literal n.toUTF8]⟩) =
      some (false, env) := by
  simp only [evalConditionalBool, isFileTest, staticString?_of_lit]
  simp [variableSet, hn, hl]

/-- Evaluating `[[ -v 1x ]]` (a digit-led spelling) yields
`false` even when a binding of that spelling is present, since
the spelling is not a plain variable name. -/
theorem evalConditionalBool_variableSet_bad_name (fuel : Nat) (world : World)
    {env : Env} {n : String}
    (hn : isVarName n = false) :
    evalConditionalBool (fuel + 1) world env
        (.unary .variableSet ⟨⟨0, 0⟩, [.literal n.toUTF8]⟩) =
      some (false, env) := by
  simp only [evalConditionalBool, isFileTest, staticString?_of_lit]
  simp [variableSet, hn]

/-- Evaluating `[[ -o braceexpand ]]` yields `true` and leaves
the environment unchanged. -/
theorem evalConditionalBool_option_braceexpand (fuel : Nat) (world : World)
    (env : Env) :
    evalConditionalBool (fuel + 1) world env
        (.unary .option ⟨⟨0, 0⟩, [.literal "braceexpand".toUTF8]⟩) =
      some (true, env) := by
  simp only [evalConditionalBool, isFileTest, staticString?_of_lit]
  rfl

/-- Evaluating `[[ -o name ]]` for any name other than
`braceexpand` yields `false` and leaves the environment
unchanged. -/
theorem evalConditionalBool_option_other (fuel : Nat) (world : World)
    {env : Env} {n : String} (h : n ≠ "braceexpand") :
    evalConditionalBool (fuel + 1) world env
        (.unary .option ⟨⟨0, 0⟩, [.literal n.toUTF8]⟩) =
      some (false, env) := by
  simp only [evalConditionalBool, isFileTest, staticString?_of_lit]
  simp [shellOption, h]

end BashLean.Semantics
