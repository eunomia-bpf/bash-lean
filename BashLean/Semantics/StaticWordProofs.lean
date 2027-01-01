import BashLean.Semantics.StaticWord
import BashLean.OS.Env

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Static word expansion theorems

The `expandDefaulting`, `expandRemove` and `expandReplace` lemmas over
the environment lookup in `BashLean.Semantics.StaticWord`, kept here so
that module stays under the line cap.
-/

namespace BashLean.Semantics

/-- An unset variable takes the default operand, colon or not. -/
theorem expandDefaulting_useDefault_unset {env : Env} {n : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = none) :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault testNull operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- With a colon, an empty value takes the default operand. -/
theorem expandDefaulting_useDefault_null_colon {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault true operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- Without a colon, an empty value is kept. -/
theorem expandDefaulting_useDefault_null_plain {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault false operand =
      some [] := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set, nonempty value is kept, colon or not. -/
theorem expandDefaulting_useDefault_set {env : Env} {n : String} {v : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = some v) (hv : v ≠ "") :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault testNull operand =
      some v.toUTF8.toList := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h, hv]

/-- An unset variable suppresses the alternate, colon or not. -/
theorem expandDefaulting_useAlternate_unset {env : Env} {n : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = none) :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate testNull operand =
      some [] := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- With a colon, an empty value suppresses the alternate. -/
theorem expandDefaulting_useAlternate_null_colon {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate true operand =
      some [] := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- Without a colon, an empty value still selects the alternate. -/
theorem expandDefaulting_useAlternate_null_plain {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate false operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set, nonempty value selects the alternate operand, colon or not. -/
theorem expandDefaulting_useAlternate_set {env : Env} {n : String} {v : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = some v) (hv : v ≠ "") :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate testNull operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h, hv]

/-- The assigning defaults mutate the environment, so they have no pure
expansion. -/
theorem expandDefaulting_assign_none (env : Env) (p : Parameter (List WordPart))
    (testNull : Bool) (operand : List WordPart) :
    expandDefaulting env p .assignDefault testNull operand = none := by
  cases h : lookupVar p env <;> simp [expandDefaulting, h]

/-- The error operators abort the shell, so they have no pure expansion. -/
theorem expandDefaulting_error_none (env : Env) (p : Parameter (List WordPart))
    (testNull : Bool) (operand : List WordPart) :
    expandDefaulting env p .errorIfUnset testNull operand = none := by
  cases h : lookupVar p env <;> simp [expandDefaulting, h]

/-- Top level: an unset variable takes the `${V:-word}` default. -/
theorem staticWord?_useDefault_unset (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = none) :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useDefault true operand))]⟩ =
      expandParts env operand := by
  simp only [staticWord?, expandParts, expandPart, expandBraced, expandBracedDirect,
    expandDefaulting_useDefault_unset h]
  cases expandParts env operand <;> simp

/-- Top level: a set, nonempty variable selects the `${V:+word}` alternate. -/
theorem staticWord?_useAlternate_set (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = some "x") :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useAlternate true operand))]⟩ =
      expandParts env operand := by
  simp only [staticWord?, expandParts, expandPart, expandBraced, expandBracedDirect,
    expandDefaulting_useAlternate_set h (by decide)]
  cases expandParts env operand <;> simp

/-- A matching literal prefix is removed by `${NAME#pat}`. -/
theorem removePrefix_of_hasPrefix {pat value : List UInt8}
    (h : hasPrefix pat value = true) :
    removePrefix pat value = value.drop pat.length := by
  simp [removePrefix, h]

/-- A non-matching literal prefix leaves the value unchanged. -/
theorem removePrefix_of_not_hasPrefix {pat value : List UInt8}
    (h : hasPrefix pat value = false) :
    removePrefix pat value = value := by
  simp [removePrefix, h]

/-- An empty pattern removes nothing. -/
theorem removePrefix_empty (value : List UInt8) :
    removePrefix [] value = value := by
  simp [removePrefix, hasPrefix]

/-- A matching literal suffix is removed by `${NAME%pat}`. -/
theorem removeSuffix_of_hasPrefix {pat value : List UInt8}
    (h : hasPrefix pat.reverse value.reverse = true) :
    removeSuffix pat value = value.take (value.length - pat.length) := by
  simp [removeSuffix, h]

/-- A non-matching literal suffix leaves the value unchanged. -/
theorem removeSuffix_of_not_hasPrefix {pat value : List UInt8}
    (h : hasPrefix pat.reverse value.reverse = false) :
    removeSuffix pat value = value := by
  simp [removeSuffix, h]

/-- An empty pattern removes nothing. -/
theorem removeSuffix_empty (value : List UInt8) :
    removeSuffix [] value = value := by
  simp [removeSuffix, hasPrefix]

/-- A match at the head replaces the head with the replacement. -/
theorem replaceFirst_of_hasPrefix {pat repl value : List UInt8} (hne : pat ≠ [])
    (h : hasPrefix pat value = true) :
    replaceFirst pat repl value = repl ++ value.drop pat.length := by
  cases value with
  | nil =>
    have hpat : pat = [] := by
      cases pat with
      | nil => rfl
      | cons _ _ => simp [hasPrefix] at h
    exact absurd hpat hne
  | cons b bs =>
    simp only [replaceFirst, h]
    congr 1
    cases pat with
    | nil => simp at hne
    | cons _ _ => simp [List.drop_cons]

/-- An empty pattern is the identity for `replaceAll`. -/
theorem replaceAll_empty (repl value : List UInt8) :
    replaceAll [] repl value = value := by
  simp [replaceAll]

/-- A match at the head consumes the pattern and recurses. -/
theorem replaceAll_of_hasPrefix {pat repl : List UInt8} {b : UInt8} {bs : List UInt8}
    (hne : pat ≠ []) (h : hasPrefix pat (b :: bs) = true) :
    replaceAll pat repl (b :: bs) =
      repl ++ replaceAll pat repl (bs.drop (pat.length - 1)) := by
  cases pat with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [replaceAll, h]

/-- A non-match at the head recurses on the tail. -/
theorem replaceAll_of_not_hasPrefix {pat repl : List UInt8} {b : UInt8} {bs : List UInt8}
    (hne : pat ≠ []) (h : hasPrefix pat (b :: bs) = false) :
    replaceAll pat repl (b :: bs) = b :: replaceAll pat repl bs := by
  cases pat with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [replaceAll, h]

/-- An unset variable expands to empty under pattern removal. -/
theorem expandRemove_unset {env : Env} {n : String} {side : Side}
    {longest : Bool} {pattern : List WordPart} (h : Env.lookup env n = none) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern = some [] := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- An unset variable expands to empty under replacement. -/
theorem expandReplace_unset {env : Env} {n : String} {mode : ReplaceMode}
    {pattern : List WordPart} {replacement : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandReplace env (.variable n.toUTF8 none) mode pattern replacement = some [] := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set variable with a statically literal pattern expands under removal. -/
theorem expandRemove_of_literal {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart} {pat : List UInt8}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some pat)
    (hl : pat ≠ [] ∧ literalBytesOk pat = true)
    (hparts : literalPartsOk pattern = true) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern =
      some (match side with
        | .start => removePrefix pat v.toUTF8.toList
        | .finish => removeSuffix pat v.toUTF8.toList) := by
  have hempty : pat.isEmpty = false := by
    cases he : pat.isEmpty with
    | false => rfl
    | true => rw [List.isEmpty_iff] at he; exact absurd he hl.1
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hempty, hl.2, hparts]
  rfl

/-- A set variable with a statically literal pattern and replacement expands
under replacement. -/
theorem expandReplace_of_literal {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart} {replacement : Option (List WordPart)}
    {pat : List UInt8} (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some pat)
    (hl : pat ≠ [] ∧ literalBytesOk pat = true)
    (hparts : literalPartsOk pattern = true)
    (hr : ∀ replParts, replacement = some replParts →
      ∃ repl, expandParts env replParts = some repl ∧ replacementBytesOk repl = true ∧
        literalPartsOk replParts = true) :
    (∃ repl, expandReplace env (.variable n.toUTF8 none) mode pattern replacement =
      some (replaceMode mode pat repl v.toUTF8.toList)) ∨
      (replacement = none ∧ expandReplace env (.variable n.toUTF8 none) mode pattern replacement =
        some (replaceMode mode pat [] v.toUTF8.toList)) := by
  have hempty : pat.isEmpty = false := by
    cases he : pat.isEmpty with
    | false => rfl
    | true => rw [List.isEmpty_iff] at he; exact absurd he hl.1
  cases replacement with
  | none => exact Or.inr ⟨rfl, by simp [expandReplace, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hp, hempty, hl.2, hparts]⟩
  | some replParts =>
    obtain ⟨repl, hre, hok, hparts'⟩ := hr replParts rfl
    exact Or.inl ⟨repl, by simp [expandReplace, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hp, hempty, hl.2, hparts, hre, hok, hparts']⟩

/-- A glob metacharacter in the pattern rejects removal. -/
theorem expandRemove_glob_none {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart} {pat : List UInt8}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some pat)
    (hbad : literalBytesOk pat = false) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern = none := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hbad]

/-- A glob metacharacter in the pattern rejects replacement. -/
theorem expandReplace_glob_none {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart} {replacement : Option (List WordPart)}
    {pat : List UInt8} (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some pat)
    (hbad : literalBytesOk pat = false) :
    expandReplace env (.variable n.toUTF8 none) mode pattern replacement = none := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hbad]

/-- An empty pattern rejects removal. -/
theorem expandRemove_empty_none {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some []) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern = none := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp]

/-- An empty pattern rejects replacement. -/
theorem expandReplace_empty_none {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart} {replacement : Option (List WordPart)}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some []) :
    expandReplace env (.variable n.toUTF8 none) mode pattern replacement = none := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp]

/-- An indirect reference resolves to the plain variable its value
names. -/
theorem resolveIndirect_of_lookup {env : Env} {n v : String} (hv : isVarName v = true)
    (h : Env.lookup env n = some v) :
    resolveIndirect env (.variable n.toUTF8 none) = some (.variable v.toUTF8 none) := by
  simp [resolveIndirect, fromUTF8?_toByteArray, h, hv]

/-- An unset reference variable fails closed: Bash reports an invalid
indirect expansion. -/
theorem resolveIndirect_unset_none {env : Env} {n : String} (h : Env.lookup env n = none) :
    resolveIndirect env (.variable n.toUTF8 none) = none := by
  simp [resolveIndirect, fromUTF8?_toByteArray, h]

/-- A reference whose value is not a plain variable name fails closed. -/
theorem resolveIndirect_bad_name_none {env : Env} {n v : String}
    (hv : isVarName v = false) (h : Env.lookup env n = some v) :
    resolveIndirect env (.variable n.toUTF8 none) = none := by
  simp [resolveIndirect, fromUTF8?_toByteArray, h, hv]

/-- A subscripted reference names an array element, which `Env` does not
model; it fails closed. -/
theorem resolveIndirect_subscript_none {env : Env} {name : ByteArray}
    {sub : Subscript (List WordPart)} :
    resolveIndirect env (.variable name (some sub)) = none := by
  simp [resolveIndirect]

/-- A positional reference has no indirect form. -/
theorem resolveIndirect_positional_none {env : Env} (i : Nat) :
    resolveIndirect env (.positional i) = none := by
  simp [resolveIndirect]

/-- Indirect expansion of a set reference yields the named variable's
value. -/
theorem expandIndirect_value {env : Env} {n v t : String}
    (hv : isVarName v = true) (h : Env.lookup env n = some v)
    (ht : Env.lookup env v = some t) :
    expandIndirect env (.variable n.toUTF8 none) .value = some t.toUTF8.toList := by
  rw [expandIndirect, resolveIndirect_of_lookup hv h]
  simp [expandBracedDirect, expandParam, varName?, fromUTF8?_toByteArray, ht]

/-- An unset target expands to empty, exactly as for a plain variable. -/
theorem expandIndirect_value_unset_target {env : Env} {n v : String}
    (hv : isVarName v = true) (h : Env.lookup env n = some v)
    (ht : Env.lookup env v = none) :
    expandIndirect env (.variable n.toUTF8 none) .value = some [] := by
  rw [expandIndirect, resolveIndirect_of_lookup hv h]
  simp [expandBracedDirect, expandParam, varName?, fromUTF8?_toByteArray, ht]

/-- An unset reference fails closed under every operator. -/
theorem expandIndirect_unset_none {env : Env} {n : String}
    {op : ParamOp (List WordPart)} (h : Env.lookup env n = none) :
    expandIndirect env (.variable n.toUTF8 none) op = none := by
  simp only [expandIndirect, resolveIndirect_unset_none h]

/-- Indirect length is the length of the resolved variable's value,
not of the reference. -/
theorem expandIndirect_length {env : Env} {n v t : String}
    (hv : isVarName v = true) (h : Env.lookup env n = some v)
    (ht : Env.lookup env v = some t) :
    expandIndirect env (.variable n.toUTF8 none) .length =
      some ((toString t.length).toUTF8.toList) := by
  rw [expandIndirect, resolveIndirect_of_lookup hv h]
  simp [expandBracedDirect, varName?, fromUTF8?_toByteArray, ht]

/-- Indirect defaulting applies the operator to the resolved variable. -/
theorem expandIndirect_defaulting {env : Env} {n v : String}
    {op : DefaultOp} {testNull : Bool} {operand : List WordPart}
    (hv : isVarName v = true) (h : Env.lookup env n = some v) :
    expandIndirect env (.variable n.toUTF8 none) (.defaulting op testNull operand) =
      expandDefaulting env (.variable v.toUTF8 none) op testNull operand := by
  simp only [expandIndirect, resolveIndirect_of_lookup hv h, expandBracedDirect]

/-- Indirect removal applies the operator to the resolved variable. -/
theorem expandIndirect_remove {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart}
    (hv : isVarName v = true) (h : Env.lookup env n = some v) :
    expandIndirect env (.variable n.toUTF8 none) (.remove side longest pattern) =
      expandRemove env (.variable v.toUTF8 none) side longest pattern := by
  simp only [expandIndirect, resolveIndirect_of_lookup hv h, expandBracedDirect]

/-- Indirect replacement applies the operator to the resolved variable. -/
theorem expandIndirect_replace {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart}
    {replacement : Option (List WordPart)}
    (hv : isVarName v = true) (h : Env.lookup env n = some v) :
    expandIndirect env (.variable n.toUTF8 none) (.replace mode pattern replacement) =
      expandReplace env (.variable v.toUTF8 none) mode pattern replacement := by
  simp only [expandIndirect, resolveIndirect_of_lookup hv h, expandBracedDirect]

/-- Indirect substring applies the operator to the resolved variable. -/
theorem expandIndirect_substring {env : Env} {n v : String}
    {offset : List WordPart} {length : Option (List WordPart)}
    (hv : isVarName v = true) (h : Env.lookup env n = some v) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset length) =
      expandSubstring env (.variable v.toUTF8 none) offset length := by
  simp only [expandIndirect, resolveIndirect_of_lookup hv h, expandBracedDirect]

end BashLean.Semantics
