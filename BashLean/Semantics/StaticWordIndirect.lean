import BashLean.Semantics.StaticWord
import BashLean.OS.Env

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Indirect expansion theorems

The `expandBraced` lemmas for indirect parameters `${!NAME…}` over the
environment lookup in `BashLean.Semantics.StaticWord`, kept here so that
module stays under the line cap. An indirect expansion resolves the
value of `NAME` as a plain variable name and applies the operator to
that variable through the same helpers as the non-indirect forms.
-/

namespace BashLean.Semantics

/-- The empty string is not a plain variable name. -/
theorem isPlainName_empty : isPlainName "" = false := by
  decide

/-- A single ASCII letter is a plain variable name. -/
theorem isPlainName_letter : isPlainName "A" = true := by
  decide

/-- A name with digits after the first character is a plain name. -/
theorem isPlainName_digits : isPlainName "A1_b" = true := by
  decide

/-- A digit-led value is not a plain variable name. -/
theorem isPlainName_digit_first : isPlainName "1BAD" = false := by
  decide

/-- A value containing a space is not a plain variable name. -/
theorem isPlainName_space : isPlainName "a b" = false := by
  decide

/-- A set variable whose value is a plain name resolves to that name. -/
theorem resolveIndirectName_of_lookup {env : Env} {n t : String}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true) :
    resolveIndirectName env (.variable n.toUTF8 none) = some t := by
  simp [resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht]

/-- An unset variable has no indirect target. -/
theorem resolveIndirectName_unset {env : Env} {n : String}
    (h : Env.lookup env n = none) :
    resolveIndirectName env (.variable n.toUTF8 none) = none := by
  simp [resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set variable whose value is not a plain name has no target. -/
theorem resolveIndirectName_invalid {env : Env} {n t : String}
    (h : Env.lookup env n = some t) (ht : isPlainName t = false) :
    resolveIndirectName env (.variable n.toUTF8 none) = none := by
  simp [resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht]

/-- A subscripted parameter is not a scalar indirect target. -/
theorem resolveIndirectName_subscripted (env : Env) (n : String) :
    resolveIndirectName env (.variable n.toUTF8 (some (.index []))) = none := by
  simp [resolveIndirectName, lookupVar, varName?]

/-- A positional parameter is not an indirect target. -/
theorem resolveIndirectName_positional (env : Env) (i : Nat) :
    resolveIndirectName env (.positional i) = none := by
  simp [resolveIndirectName, lookupVar, varName?]

/-- `${!NAME}` expands to the resolved variable's value. -/
theorem expandBraced_indirect_value {env : Env} {n t v : String}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = some v) :
    expandBraced env true (.variable n.toUTF8 none) .value = some v.toUTF8.toList := by
  simp [expandBraced, resolveIndirectName, lookupVar, varName?,
    fromUTF8?_toByteArray, expandParam, h, ht, hv]

/-- `${!NAME}` expands to empty when the resolved variable is unset. -/
theorem expandBraced_indirect_value_unset_target {env : Env} {n t : String}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = none) :
    expandBraced env true (.variable n.toUTF8 none) .value = some [] := by
  simp [expandBraced, resolveIndirectName, lookupVar, varName?,
    fromUTF8?_toByteArray, expandParam, h, ht, hv]

/-- An unset indirect variable rejects every operator. -/
theorem expandBraced_indirect_unset {env : Env} {n : String} {op : ParamOp (List WordPart)}
    (h : Env.lookup env n = none) :
    expandBraced env true (.variable n.toUTF8 none) op = none := by
  simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A variable whose value is not a plain name rejects every operator. -/
theorem expandBraced_indirect_invalid {env : Env} {n t : String} {op : ParamOp (List WordPart)}
    (h : Env.lookup env n = some t) (ht : isPlainName t = false) :
    expandBraced env true (.variable n.toUTF8 none) op = none := by
  simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht]

/-- The length of a resolved variable is the length of its value. -/
theorem expandBraced_indirect_length {env : Env} {n t v : String}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = some v) :
    expandBraced env true (.variable n.toUTF8 none) .length =
      some ((toString v.length).toUTF8.toList) := by
  simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht, hv]

/-- An unset resolved variable has indirect length zero. -/
theorem expandBraced_indirect_length_unset {env : Env} {n t : String}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = none) :
    expandBraced env true (.variable n.toUTF8 none) .length = some "0".toUTF8.toList := by
  simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht, hv]
  rfl

/-- `${!NAME-word}` with an unset resolved variable takes the operand. -/
theorem expandBraced_indirect_useDefault_unset_target {env : Env} {n t : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = none) :
    expandBraced env true (.variable n.toUTF8 none)
        (.defaulting .useDefault testNull operand) = expandParts env operand := by
  have heq : expandBraced env true (.variable n.toUTF8 none)
        (.defaulting .useDefault testNull operand) =
      expandDefaulting env (.variable t.toUTF8 none) .useDefault testNull operand := by
    simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht]
  rw [heq]
  exact expandDefaulting_useDefault_unset hv

/-- `${!NAME-word}` with a set, nonempty resolved variable keeps its value. -/
theorem expandBraced_indirect_useDefault_set {env : Env} {n t v : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = some v) (hnev : v ≠ "") :
    expandBraced env true (.variable n.toUTF8 none)
        (.defaulting .useDefault testNull operand) = some v.toUTF8.toList := by
  have heq : expandBraced env true (.variable n.toUTF8 none)
        (.defaulting .useDefault testNull operand) =
      expandDefaulting env (.variable t.toUTF8 none) .useDefault testNull operand := by
    simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht]
  rw [heq]
  exact expandDefaulting_useDefault_set hv hnev

/-- `${!NAME#pat}` applies literal pattern removal to the resolved value. -/
theorem expandBraced_indirect_remove_of_literal {env : Env} {n t v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart} {pat : List UInt8}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = some v)
    (hp : expandParts env pattern = some pat)
    (hl : pat ≠ [] ∧ literalBytesOk pat = true) (hparts : literalPartsOk pattern = true) :
    expandBraced env true (.variable n.toUTF8 none) (.remove side longest pattern) =
      some (match side with
        | .start => removePrefix pat v.toUTF8.toList
        | .finish => removeSuffix pat v.toUTF8.toList) := by
  have heq : expandBraced env true (.variable n.toUTF8 none) (.remove side longest pattern) =
      expandRemove env (.variable t.toUTF8 none) side longest pattern := by
    simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht]
  rw [heq]
  exact expandRemove_of_literal hv hp hl hparts

/-- `${!NAME/pat/repl}` on an unset resolved variable expands to empty. -/
theorem expandBraced_indirect_replace_unset {env : Env} {n t : String}
    {mode : ReplaceMode} {pattern : List WordPart}
    {replacement : Option (List WordPart)}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = none) :
    expandBraced env true (.variable n.toUTF8 none) (.replace mode pattern replacement) =
      some [] := by
  have heq : expandBraced env true (.variable n.toUTF8 none) (.replace mode pattern replacement) =
      expandReplace env (.variable t.toUTF8 none) mode pattern replacement := by
    simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht]
  rw [heq]
  exact expandReplace_unset hv

/-- `${!NAME/pat/repl}` applies literal replacement to the resolved value. -/
theorem expandBraced_indirect_replace_of_literal {env : Env} {n t v : String}
    {mode : ReplaceMode} {pattern : List WordPart}
    {replacement : Option (List WordPart)} {pat : List UInt8}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = some v)
    (hp : expandParts env pattern = some pat)
    (hl : pat ≠ [] ∧ literalBytesOk pat = true) (hparts : literalPartsOk pattern = true)
    (hr : ∀ replParts, replacement = some replParts →
      ∃ repl, expandParts env replParts = some repl ∧ replacementBytesOk repl = true ∧
        literalPartsOk replParts = true) :
    (∃ repl, expandBraced env true (.variable n.toUTF8 none)
      (.replace mode pattern replacement) =
      some (replaceMode mode pat repl v.toUTF8.toList)) ∨
      (replacement = none ∧ expandBraced env true (.variable n.toUTF8 none)
        (.replace mode pattern replacement) =
        some (replaceMode mode pat [] v.toUTF8.toList)) := by
  have heq : expandBraced env true (.variable n.toUTF8 none) (.replace mode pattern replacement) =
      expandReplace env (.variable t.toUTF8 none) mode pattern replacement := by
    simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht]
  rw [heq]
  exact expandReplace_of_literal hv hp hl hparts hr

/-- Case conversion on a resolved variable is not modelled yet. -/
theorem expandBraced_indirect_changeCase_none {env : Env} {n t v : String}
    {upper all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = some t) (ht : isPlainName t = true)
    (hv : Env.lookup env t = some v) :
    expandBraced env true (.variable n.toUTF8 none) (.changeCase upper all pattern) = none := by
  simp [expandBraced, resolveIndirectName, lookupVar, varName?, fromUTF8?_toByteArray, h, ht, hv]

end BashLean.Semantics
