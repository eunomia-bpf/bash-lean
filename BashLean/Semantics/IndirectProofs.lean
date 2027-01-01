import BashLean.Semantics.StaticWord

/-!
# Indirect expansion proofs

Lookup theorems for the indirect braced fragment `${!NAME…}` in
`BashLean.Semantics.StaticWord`: resolution of the reference value to a
plain variable name, the fail-closed rejections for unset references,
invalid names, subscripted references and positional or special
parameters, and the `.value`, `.length`, `.defaulting`, `.remove` and
`.replace` operators applied to the resolved variable. Subscripted and
all-elements indirection is not modelled by `Env` and stays rejected.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS

/-- An indirect reference whose value names a valid variable resolves to
that name and its lookup. -/
theorem resolveIndirect_of_valid {env : Env} {ref target : String}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true) :
    resolveIndirect env (.variable ref.toUTF8 none) =
      some (target, Env.lookup env target) := by
  simp [resolveIndirect, fromUTF8?_toByteArray, h, hv]

/-- An unset reference fails closed. -/
theorem resolveIndirect_unset {env : Env} {ref : String}
    (h : Env.lookup env ref = none) :
    resolveIndirect env (.variable ref.toUTF8 none) = none := by
  simp [resolveIndirect, fromUTF8?_toByteArray, h]

/-- A reference whose value is not a plain variable name fails closed. -/
theorem resolveIndirect_invalid {env : Env} {ref target : String}
    (h : Env.lookup env ref = some target) (hv : isValidName target = false) :
    resolveIndirect env (.variable ref.toUTF8 none) = none := by
  simp [resolveIndirect, fromUTF8?_toByteArray, h, hv]

/-- Empty names are not valid. -/
theorem isValidName_empty : isValidName "" = false := rfl

/-- A leading digit is not a valid name. -/
theorem isValidName_digit_head : isValidName "1abc" = false := rfl

/-- A name with a space is not valid. -/
theorem isValidName_space : isValidName "foo bar" = false := rfl

/-- A subscripted reference fails closed. -/
theorem resolveIndirect_subscript {env : Env} (n : ByteArray) :
    resolveIndirect env (.variable n (some (.index [.literal "1".toUTF8]))) = none := rfl

/-- A positional parameter fails closed as an indirect reference. -/
theorem resolveIndirect_positional (env : Env) (i : Nat) :
    resolveIndirect env (.positional i) = none := rfl

/-- `${!REF}` expands to the value of the variable `REF` names. -/
theorem expandIndirectBraced_value {env : Env} {ref target value : String}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true)
    (ht : Env.lookup env target = some value) :
    expandIndirectBraced env (.variable ref.toUTF8 none) .value =
      some value.toUTF8.toList := by
  rw [expandIndirectBraced, resolveIndirect_of_valid h hv]
  simp [ht, fromUTF8?_toByteArray]

/-- `${!REF}` expands to empty when the resolved variable is unset. -/
theorem expandIndirectBraced_value_unset_target {env : Env} {ref target : String}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true)
    (ht : Env.lookup env target = none) :
    expandIndirectBraced env (.variable ref.toUTF8 none) .value = some [] := by
  rw [expandIndirectBraced, resolveIndirect_of_valid h hv]
  simp [ht, fromUTF8?_toByteArray]

/-- `${!REF}` fails closed when the reference is unset. -/
theorem expandIndirectBraced_value_unset_ref {env : Env} {ref : String}
    (h : Env.lookup env ref = none) :
    expandIndirectBraced env (.variable ref.toUTF8 none) .value = none := by
  rw [expandIndirectBraced, resolveIndirect_unset h]

/-- `${!REF}` fails closed when the reference value is not a name. -/
theorem expandIndirectBraced_value_invalid {env : Env} {ref target : String}
    (h : Env.lookup env ref = some target) (hv : isValidName target = false) :
    expandIndirectBraced env (.variable ref.toUTF8 none) .value = none := by
  rw [expandIndirectBraced, resolveIndirect_invalid h hv]

/-- `${!REF}` fails closed for a positional reference parameter. -/
theorem expandIndirectBraced_positional_none (env : Env) (i : Nat) :
    expandIndirectBraced env (.positional i) .value = none := by
  simp [expandIndirectBraced, resolveIndirect_positional]

/-- The length form counts the characters of the resolved value. -/
theorem expandIndirectBraced_length {env : Env} {ref target value : String}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true)
    (ht : Env.lookup env target = some value) :
    expandIndirectBraced env (.variable ref.toUTF8 none) .length =
      some ((toString value.length).toUTF8.toList) := by
  rw [expandIndirectBraced, resolveIndirect_of_valid h hv]
  simp [ht, fromUTF8?_toByteArray]

/-- The length form is `0` when the resolved variable is unset. -/
theorem expandIndirectBraced_length_unset_target {env : Env} {ref target : String}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true)
    (ht : Env.lookup env target = none) :
    expandIndirectBraced env (.variable ref.toUTF8 none) .length =
      some "0".toUTF8.toList := by
  rw [expandIndirectBraced, resolveIndirect_of_valid h hv]
  simp only [ht, Option.map_none, Option.getD_none]
  rfl

/-- Defaulting operators apply to the resolved variable, not to the
reference. -/
theorem expandIndirectBraced_defaulting {env : Env} {ref target : String}
    {op : DefaultOp} {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true) :
    expandIndirectBraced env (.variable ref.toUTF8 none)
        (.defaulting op testNull operand) =
      expandDefaulting env (.variable target.toUTF8 none) op testNull operand := by
  rw [expandIndirectBraced, resolveIndirect_of_valid h hv]

/-- An unset resolved variable takes the default operand under a colon. -/
theorem expandIndirectBraced_default_unset_target {env : Env} {ref target : String}
    {operand : List WordPart}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true)
    (ht : Env.lookup env target = none) :
    expandIndirectBraced env (.variable ref.toUTF8 none)
        (.defaulting .useDefault true operand) = expandParts env operand := by
  rw [expandIndirectBraced_defaulting h hv]
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, ht]

/-- Pattern removal applies to the resolved variable. -/
theorem expandIndirectBraced_remove {env : Env} {ref target : String}
    {side : Side} {longest : Bool} {pattern : List WordPart}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true) :
    expandIndirectBraced env (.variable ref.toUTF8 none)
        (.remove side longest pattern) =
      expandRemove env (.variable target.toUTF8 none) side longest pattern := by
  rw [expandIndirectBraced, resolveIndirect_of_valid h hv]

/-- Replacement applies to the resolved variable. -/
theorem expandIndirectBraced_replace {env : Env} {ref target : String}
    {mode : ReplaceMode} {pattern : List WordPart}
    {replacement : Option (List WordPart)}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true) :
    expandIndirectBraced env (.variable ref.toUTF8 none)
        (.replace mode pattern replacement) =
      expandReplace env (.variable target.toUTF8 none) mode pattern replacement := by
  rw [expandIndirectBraced, resolveIndirect_of_valid h hv]

/-- Assigning and error defaulting operators on the resolved variable
still have no pure expansion. -/
theorem expandIndirectBraced_assign_none {env : Env} {ref target : String}
    {op : DefaultOp} {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true)
    (hop : op = .assignDefault ∨ op = .errorIfUnset) :
    expandIndirectBraced env (.variable ref.toUTF8 none)
        (.defaulting op testNull operand) = none := by
  rw [expandIndirectBraced_defaulting h hv]
  rcases hop with rfl | rfl
  · exact expandDefaulting_assign_none _ _ _ _
  · exact expandDefaulting_error_none _ _ _ _

/-- Substring operators on the resolved variable are not in the scalar
indirect fragment. -/
theorem expandIndirectBraced_substring_none {env : Env} {ref target : String}
    {offset : List WordPart} {length : Option (List WordPart)}
    (h : Env.lookup env ref = some target) (hv : isValidName target = true) :
    expandIndirectBraced env (.variable ref.toUTF8 none)
        (.substring offset length) = none := by
  rw [expandIndirectBraced, resolveIndirect_of_valid h hv]

end BashLean.Semantics
