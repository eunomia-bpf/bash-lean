import BashLean.Semantics.StaticWord

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Static word expansion proofs

Proofs for the statically determined word-expansion fragment in
`BashLean.Semantics.StaticWord`: defaulting, literal pattern removal
and replacement, and indirect expansions.
-/

namespace BashLean.Semantics

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toUTF8 (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

theorem fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n :=
  fromUTF8?_toUTF8 n

theorem expandParts_nil (env : Env) : expandParts env [] = some [] := by
  simp only [expandParts]

theorem expandParts_cons {env : Env} {p : WordPart} {rest : List WordPart}
    {v : List UInt8} {r : List UInt8}
    (hp : expandPart env p = some v) (hr : expandParts env rest = some r) :
    expandParts env (p :: rest) = some (v ++ r) := by
  simp only [expandParts, hp, hr]

theorem staticWord?_cons {env : Env} {p : WordPart} {rest : List WordPart}
    {v : List UInt8} {r : List UInt8}
    (hp : expandPart env p = some v) (hr : expandParts env rest = some r) :
    staticWord? env ⟨⟨0, 0⟩, p :: rest⟩ = some (v ++ r) := by
  simp only [staticWord?, expandParts_cons hp hr]

theorem staticWord?_nil (env : Env) :
    staticWord? env ⟨⟨0, 0⟩, []⟩ = some [] := by
  simp only [staticWord?, expandParts_nil]

/-- An unquoted literal expands to its own bytes, including when the
literal is the only part of the word. -/
theorem staticWord?_literal (env : Env) (b : ByteArray) :
    staticWord? env ⟨⟨0, 0⟩, [.literal b]⟩ = some b.toList := by
  simp [staticWord?, expandParts, expandPart]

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
  simp only [staticWord?, expandParts, expandPart, expandBraced,
    expandDefaulting_useDefault_unset h]
  cases expandParts env operand <;> simp

/-- Top level: a set, nonempty variable selects the `${V:+word}` alternate. -/
theorem staticWord?_useAlternate_set (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = some "x") :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useAlternate true operand))]⟩ =
      expandParts env operand := by
  simp only [staticWord?, expandParts, expandPart, expandBraced,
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
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hempty, hl.2, hparts] <;> rfl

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


/-- The resolved lookup: an indirect `${!REF}` reads the variable
named by `REF`'s value. -/
theorem expandIndirect_value {env : Env} {n target v : String}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v) :
    expandIndirect env (.variable n.toUTF8 none) .value = some v.toUTF8.toList := by
  simp [expandIndirect, resolveIndirect, expandParam, varName?, h, hname,
    fromUTF8?_toByteArray, hv]

/-- An unset target expands to empty, not to `none`: the resolved
variable is looked up like any other variable. -/
theorem expandIndirect_value_unset_target {env : Env} {n target : String}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = none) :
    expandIndirect env (.variable n.toUTF8 none) .value = some [] := by
  simp [expandIndirect, resolveIndirect, expandParam, varName?, h, hname,
    fromUTF8?_toByteArray, hv]

/-- An unset referrer rejects the word. -/
theorem expandIndirect_value_unset_referrer {env : Env} {n : String}
    (h : Env.lookup env n = none) :
    expandIndirect env (.variable n.toUTF8 none) .value = none := by
  simp [expandIndirect, resolveIndirect, fromUTF8?_toByteArray, h]

/-- A referrer value that is not a plain name rejects the word. -/
theorem expandIndirect_value_invalid_name {env : Env} {n target : String}
    (h : Env.lookup env n = some target) (hname : isVarName target = false) :
    expandIndirect env (.variable n.toUTF8 none) .value = none := by
  simp [expandIndirect, resolveIndirect, fromUTF8?_toByteArray, h, hname]

/-- `${# !REF}` counts the characters of the resolved value. -/
theorem expandIndirect_length {env : Env} {n target v : String}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v) :
    expandIndirect env (.variable n.toUTF8 none) .length =
      some ((toString v.length).toUTF8.toList) := by
  simp [expandIndirect, resolveIndirect, varName?, h, hname, fromUTF8?_toByteArray, hv]

/-- The defaulting operators apply to the resolved variable, so an
unset target takes the default operand. -/
theorem expandIndirect_defaulting_unset_target {env : Env} {n target : String}
    {operand : List WordPart} (h : Env.lookup env n = some target)
    (hname : isVarName target = true) (hv : Env.lookup env target = none) :
    expandIndirect env (.variable n.toUTF8 none)
        (.defaulting .useDefault true operand) = expandParts env operand := by
  simp [expandIndirect, resolveIndirect, expandDefaulting, lookupVar, varName?, h, hname,
    fromUTF8?_toByteArray, hv]

/-- Removal applies to the resolved value. -/
theorem expandIndirect_remove {env : Env} {n target v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart} {pat : List UInt8}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hp : expandParts env pattern = some pat) (hne : pat ≠ [])
    (hlit : literalBytesOk pat = true) (hparts : literalPartsOk pattern = true) :
    expandIndirect env (.variable n.toUTF8 none) (.remove side longest pattern) =
      some (match side with
        | .start => removePrefix pat v.toUTF8.toList
        | .finish => removeSuffix pat v.toUTF8.toList) := by
  simp [expandIndirect, resolveIndirect, expandRemove, lookupVar, varName?, h, hname,
    fromUTF8?_toByteArray, hv, hp, hne, hlit, hparts] <;> rfl

/-- Replacement applies to the resolved value. -/
theorem expandIndirect_replace {env : Env} {n target v : String}
    {mode : ReplaceMode} {pattern replParts : List WordPart} {pat repl : List UInt8}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hp : expandParts env pattern = some pat) (hne : pat ≠ [])
    (hlit : literalBytesOk pat = true) (hparts : literalPartsOk pattern = true)
    (hrp : expandParts env replParts = some repl)
    (hrlit : replacementBytesOk repl = true) (hrparts : literalPartsOk replParts = true) :
    expandIndirect env (.variable n.toUTF8 none)
        (.replace mode pattern (some replParts)) =
      some (replaceMode mode pat repl v.toUTF8.toList) := by
  simp [expandIndirect, resolveIndirect, expandReplace, lookupVar, varName?, h, hname,
    fromUTF8?_toByteArray, hv, hp, hne, hlit, hparts, hrp, hrlit, hrparts]

/-- The substring operator applies to the resolved variable through
the direct expander, with no second copy of the bound logic. -/
theorem expandIndirect_substring_delegates {env : Env} {n target : String}
    {offset : List WordPart} {length : Option (List WordPart)}
    (h : Env.lookup env n = some target) (hname : isVarName target = true) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset length) =
      expandSubstring env (.variable target.toUTF8 none) offset length := by
  simp [expandIndirect, resolveIndirect, h, hname, fromUTF8?_toByteArray]

/-- With no length, an indirect substring cuts the resolved value
from the parsed offset. -/
theorem expandIndirect_substring_none {env : Env} {n target v : String}
    {offset : List WordPart} {obs : List UInt8} {off : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (ho : expandParts env offset = some obs) (hb : intBound? obs = some off) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset none) =
      substringOf off none v := by
  rw [expandIndirect_substring_delegates h hname]
  simp [expandSubstring, lookupVar, varName?, fromUTF8?_toByteArray, hv, ho, hb]

/-- With a length, an indirect substring cuts the resolved value
from the parsed offset for the parsed length. -/
theorem expandIndirect_substring_some {env : Env} {n target v : String}
    {offset lenParts : List WordPart} {obs lbs : List UInt8} {off len : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (ho : expandParts env offset = some obs) (hb : intBound? obs = some off)
    (hl : expandParts env lenParts = some lbs) (hbl : intBound? lbs = some len) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset (some lenParts)) =
      substringOf off (some len) v := by
  rw [expandIndirect_substring_delegates h hname]
  simp [expandSubstring, lookupVar, varName?, fromUTF8?_toByteArray, hv, ho, hb, hl, hbl]

/-- An unset target expands to empty under an indirect substring,
whatever the bounds would parse to. -/
theorem expandIndirect_substring_unset_target {env : Env} {n target : String}
    {offset : List WordPart} {length : Option (List WordPart)}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = none) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset length) = some [] := by
  rw [expandIndirect_substring_delegates h hname]
  simp [expandSubstring, lookupVar, varName?, fromUTF8?_toByteArray, hv]

/-- An unset referrer rejects an indirect substring. -/
theorem expandIndirect_substring_unset_referrer {env : Env} {n : String}
    {offset : List WordPart} {length : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset length) = none := by
  simp [expandIndirect, resolveIndirect, fromUTF8?_toByteArray, h]

/-- The case-conversion operator applies to the resolved variable
through the direct expander. -/
theorem expandIndirect_changeCase_delegates {env : Env} {n target : String}
    {upper all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = some target) (hname : isVarName target = true) :
    expandIndirect env (.variable n.toUTF8 none) (.changeCase upper all pattern) =
      expandChangeCase env (.variable target.toUTF8 none) upper all pattern := by
  simp [expandIndirect, resolveIndirect, h, hname, fromUTF8?_toByteArray]

/-- With no pattern, an indirect case conversion converts the
resolved value as the direct form does. -/
theorem expandIndirect_changeCase_none {env : Env} {n target v : String}
    {upper all : Bool}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v) :
    expandIndirect env (.variable n.toUTF8 none) (.changeCase upper all none) =
      if caseSupported none v.toUTF8.toList
      then some (applyCase upper all none v.toUTF8.toList) else none := by
  rw [expandIndirect_changeCase_delegates h hname]
  simp [expandChangeCase, lookupVar, varName?, fromUTF8?_toByteArray, hv]

/-- With a pattern, an indirect case conversion converts only the
characters the compiled pattern matches, as the direct form does. -/
theorem expandIndirect_changeCase_some {env : Env} {n target v : String}
    {upper all : Bool} {patParts : List WordPart} {toks : List GlobTok}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hp : compilePattern env patParts = some toks) :
    expandIndirect env (.variable n.toUTF8 none) (.changeCase upper all (some patParts)) =
      if caseSupported (some toks) v.toUTF8.toList
      then some (applyCase upper all (some toks) v.toUTF8.toList) else none := by
  rw [expandIndirect_changeCase_delegates h hname]
  simp [expandChangeCase, lookupVar, varName?, fromUTF8?_toByteArray, hv, hp]

/-- An unset target expands to empty under an indirect case conversion. -/
theorem expandIndirect_changeCase_unset_target {env : Env} {n target : String}
    {upper all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = none) :
    expandIndirect env (.variable n.toUTF8 none) (.changeCase upper all pattern) = some [] := by
  rw [expandIndirect_changeCase_delegates h hname]
  simp [expandChangeCase, lookupVar, varName?, fromUTF8?_toByteArray, hv]

/-- The toggle operator applies to the resolved variable through
the direct expander. -/
theorem expandIndirect_toggleCase_delegates {env : Env} {n target : String}
    {all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = some target) (hname : isVarName target = true) :
    expandIndirect env (.variable n.toUTF8 none) (.toggleCase all pattern) =
      expandToggleCase env (.variable target.toUTF8 none) all pattern := by
  simp [expandIndirect, resolveIndirect, h, hname, fromUTF8?_toByteArray]

/-- With no pattern, an indirect toggle converts the resolved value
as the direct form does. -/
theorem expandIndirect_toggleCase_none {env : Env} {n target v : String} {all : Bool}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v) :
    expandIndirect env (.variable n.toUTF8 none) (.toggleCase all none) =
      if caseSupported none v.toUTF8.toList
      then some (toggleApply all none v.toUTF8.toList) else none := by
  rw [expandIndirect_toggleCase_delegates h hname]
  simp [expandToggleCase, lookupVar, varName?, fromUTF8?_toByteArray, hv]

/-- With a pattern, an indirect toggle converts only the characters
the compiled pattern matches, as the direct form does. -/
theorem expandIndirect_toggleCase_some {env : Env} {n target v : String}
    {all : Bool} {patParts : List WordPart} {toks : List GlobTok}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hp : compilePattern env patParts = some toks) :
    expandIndirect env (.variable n.toUTF8 none) (.toggleCase all (some patParts)) =
      if caseSupported (some toks) v.toUTF8.toList
      then some (toggleApply all (some toks) v.toUTF8.toList) else none := by
  rw [expandIndirect_toggleCase_delegates h hname]
  simp [expandToggleCase, lookupVar, varName?, fromUTF8?_toByteArray, hv, hp]

/-- An unset target expands to empty under an indirect toggle. -/
theorem expandIndirect_toggleCase_unset_target {env : Env} {n target : String}
    {all : Bool} {pattern : Option (List WordPart)}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = none) :
    expandIndirect env (.variable n.toUTF8 none) (.toggleCase all pattern) = some [] := by
  rw [expandIndirect_toggleCase_delegates h hname]
  simp [expandToggleCase, lookupVar, varName?, fromUTF8?_toByteArray, hv]

end BashLean.Semantics
