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
  have hpat : pat ≠ [] := by intro hp0; subst hp0; exact Bool.noConfusion hbad
  have hne : pat.isEmpty = false := by
    cases h : pat.isEmpty with
    | true => rw [List.isEmpty_iff] at h; exact absurd h hpat
    | false => rfl
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hne, hbad]

/-- A glob metacharacter in the pattern rejects replacement. -/
theorem expandReplace_glob_none {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart} {replacement : Option (List WordPart)}
    {pat : List UInt8}     (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some pat)
    (hbad : literalBytesOk pat = false) :
    expandReplace env (.variable n.toUTF8 none) mode pattern replacement = none := by
  have hpat : pat ≠ [] := by intro hp0; subst hp0; exact Bool.noConfusion hbad
  have hne : pat.isEmpty = false := by
    cases h : pat.isEmpty with
    | true => rw [List.isEmpty_iff] at h; exact absurd h hpat
    | false => rfl
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hne, hbad]

/-- An empty pattern from unquoted literals, continuations or expansions
removes nothing: it matches the empty string. -/
theorem expandRemove_empty {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternPartsOk pattern = true) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern =
      some v.toUTF8.toList := by
  cases side
  · simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok, removePrefix_empty]
  · simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok, removeSuffix_empty]

/-- A quoted empty pattern still rejects removal: the quote bytes are part
of the pattern, not an empty match. -/
theorem expandRemove_empty_quoted_none {env : Env} {n v : String}
    {side : Side} {longest : Bool}
    (h : Env.lookup env n = some v) :
    expandRemove env (.variable n.toUTF8 none) side longest [.doubleQuoted []] = none := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h,
    expandParts, expandPart, whenQuotedOk, quotedPartsOk, emptyPatternPartsOk]

/-- An empty pattern from unquoted literals, continuations or expansions
is the identity for unanchored replacement and inserts the replacement at
the start or end for anchored replacement. -/
theorem expandReplace_empty {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart} {replacement : Option (List WordPart)}
    {repl : List UInt8}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternPartsOk pattern = true)
    (hr : ∀ replParts, replacement = some replParts →
      ∃ repl, expandParts env replParts = some repl ∧ replacementBytesOk repl = true ∧
        literalPartsOk replParts = true) :
    (∃ repl, expandReplace env (.variable n.toUTF8 none) mode pattern replacement =
      some (replaceMode mode [] repl v.toUTF8.toList)) ∨
      (replacement = none ∧ expandReplace env (.variable n.toUTF8 none) mode pattern replacement =
        some (replaceMode mode [] [] v.toUTF8.toList)) := by
  cases replacement with
  | none => exact Or.inr ⟨rfl, by simp [expandReplace, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hp, hok]⟩
  | some replParts =>
    obtain ⟨repl, hre, hok', hparts'⟩ := hr replParts rfl
    exact Or.inl ⟨repl, by simp [expandReplace, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hp, hok, hre, hok', hparts']⟩

/-- An empty pattern is the identity for unanchored replacement. -/
theorem replaceMode_empty_first (repl value : List UInt8) :
    replaceMode .first [] repl value = value := rfl

theorem replaceMode_empty_all (repl value : List UInt8) :
    replaceMode .all [] repl value = value := rfl

/-- An empty anchored pattern inserts the replacement at the start. -/
theorem replaceMode_empty_start (repl value : List UInt8) :
    replaceMode (.anchored .start) [] repl value = repl ++ value := by
  simp [replaceMode, hasPrefix]

/-- An empty anchored pattern inserts the replacement at the end. -/
theorem replaceMode_empty_finish (repl value : List UInt8) :
    replaceMode (.anchored .finish) [] repl value = value ++ repl := by
  simp [replaceMode, hasPrefix, List.take_of_length_le (Nat.le_refl _)]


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

/-- Deduplication keeps exactly the members of the input list. -/
theorem dedupNamesAux_mem {l seen : List String} {n : String} :
    n ∈ dedupNamesAux l seen ↔ n ∈ l ∨ n ∈ seen := by
  induction l generalizing seen with
  | nil => simp [dedupNamesAux]
  | cons a as ih =>
    by_cases h : a ∈ seen
    · have e : dedupNamesAux (a :: as) seen = dedupNamesAux as seen := by
        simp [dedupNamesAux, h]
      rw [e, ih]
      constructor
      · intro hmem; cases hmem with
        | inl hh => exact Or.inl (List.mem_cons_of_mem a hh)
        | inr hh => exact Or.inr hh
      · intro hmem; cases hmem with
        | inl hh => cases List.mem_cons.mp hh with
          | inl heq => subst heq; exact Or.inr h
          | inr hh2 => exact Or.inl hh2
        | inr hh => exact Or.inr hh
    · have e : dedupNamesAux (a :: as) seen = dedupNamesAux as (a :: seen) := by
        simp [dedupNamesAux, h]
      rw [e, ih]
      constructor
      · intro hmem; cases hmem with
        | inl hh => exact Or.inl (List.mem_cons_of_mem a hh)
        | inr hh => cases List.mem_cons.mp hh with
          | inl heq => subst heq; exact Or.inl (List.mem_cons_self)
          | inr hh2 => exact Or.inr hh2
      · intro hmem; cases hmem with
        | inl hh => cases List.mem_cons.mp hh with
          | inl heq => subst heq; exact Or.inr (List.mem_cons_self)
          | inr hh2 => exact Or.inl hh2
        | inr hh => exact Or.inr (List.mem_cons_of_mem a hh)

theorem dedupNames_mem {l : List String} {n : String} :
    n ∈ dedupNames l ↔ n ∈ l := by
  simp only [dedupNames, List.mem_reverse]
  constructor
  · intro h
    exact (dedupNamesAux_mem.mp h).resolve_right (by simp)
  · intro h
    exact dedupNamesAux_mem.mpr (Or.inl h)

/-- Deduplication emits each name at most once, and every emitted name was
in the input or in the already-seen accumulator. -/
theorem dedupNamesAux_nodup {l seen : List String} (hseen : seen.Nodup) :
    (dedupNamesAux l seen).Nodup ∧ ∀ {x}, x ∈ dedupNamesAux l seen → x ∈ seen ∨ x ∈ l := by
  induction l generalizing seen with
  | nil => simp [dedupNamesAux, hseen]
  | cons a as ih =>
    by_cases h : a ∈ seen
    · have e : dedupNamesAux (a :: as) seen = dedupNamesAux as seen := by
        simp [dedupNamesAux, h]
      rw [e]
      obtain ⟨hnod, hmem⟩ := ih hseen
      refine ⟨hnod, ?_⟩
      intro x hx
      cases hmem hx with
      | inl hh => exact Or.inl hh
      | inr hh => exact Or.inr (List.mem_cons_of_mem a hh)
    · have e : dedupNamesAux (a :: as) seen = dedupNamesAux as (a :: seen) := by
        simp [dedupNamesAux, h]
      rw [e]
      obtain ⟨hnod, hmem⟩ := ih (List.nodup_cons.mpr ⟨h, hseen⟩)
      refine ⟨hnod, ?_⟩
      intro x hx
      cases hmem hx with
      | inl hh => cases List.mem_cons.mp hh with
        | inl heq => subst heq; exact Or.inr (List.mem_cons_self)
        | inr hh2 => exact Or.inl hh2
      | inr hh => exact Or.inr (List.mem_cons_of_mem a hh)

theorem nodup_reverse {α : Type} (l : List α) : l.reverse.Nodup ↔ l.Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.reverse_cons]
    have hsing : List.Nodup [a] := List.nodup_cons.mpr ⟨by simp, by simp⟩
    constructor
    · intro h
      rw [List.nodup_append] at h
      obtain ⟨hrev, _, hne⟩ := h
      apply List.nodup_cons.mpr
      refine ⟨?_, ih.mp hrev⟩
      intro hmem
      have hrev' : a ∈ as.reverse := List.mem_reverse.mpr hmem
      exact (hne a hrev' a (List.mem_singleton_self a)) rfl
    · intro h
      obtain ⟨ha, has⟩ := List.nodup_cons.mp h
      rw [List.nodup_append]
      refine ⟨ih.mpr has, hsing, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxy
      subst hxy
      exact ha (List.mem_reverse.mp hx)

theorem dedupNames_nodup (l : List String) : (dedupNames l).Nodup := by
  simp only [dedupNames]
  rw [nodup_reverse]
  exact (dedupNamesAux_nodup (by simp)).1

/-- A returned prefix-list name is an environment name carrying the
prefix, and every such name is returned. -/
theorem matchingNames_mem {env : Env} {stem n : String} :
    n ∈ matchingNames env stem ↔ n ∈ env.map Prod.fst ∧ hasNamePrefix stem n = true := by
  simp only [matchingNames, dedupNames_mem, List.mem_filter]

theorem matchingNames_nodup (env : Env) (stem : String) :
    (matchingNames env stem).Nodup :=
  dedupNames_nodup _

/-- An unset `IFS` joins `${!prefix*}` with a space. -/
theorem starSeparator_unset (env : Env) (h : Env.lookup env "IFS" = none) :
    starSeparator env = [32] := by
  simp [starSeparator, h]

/-- An empty `IFS` joins `${!prefix*}` with no separator. -/
theorem starSeparator_empty (env : Env) (h : Env.lookup env "IFS" = some "") :
    starSeparator env = [] := by
  simp [starSeparator, h]

/-- A nonempty `IFS` joins `${!prefix*}` with its first character. -/
theorem starSeparator_first (env : Env) (v : String) (c : Char) (cs : List Char)
    (h : Env.lookup env "IFS" = some v) (hv : v.toList = c :: cs) (hne : v ≠ "") :
    starSeparator env = [c.toNat.toUInt8] := by
  simp [starSeparator, h, hv, hne]

/-- A valid nonempty stem expands `@` as the space-joined prefix list. -/
theorem expandNames_at_of (env : Env) (stem : String) (hne : stem ≠ "")
    (hname : isVarName stem = true) :
    expandNames env stem.toUTF8 .at =
      some (List.intercalate [32] ((matchingNames env stem).map (fun n => n.toUTF8.toList))) := by
  have hdec : String.fromUTF8? stem.toUTF8 = some stem := fromUTF8?_toByteArray stem
  unfold expandNames
  rw [hdec]
  have hempty : stem.isEmpty = false := by
    cases he : stem.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp he) hne
  simp [hempty, hname]

/-- The empty stem matches nothing and rejects, as in Bash. -/
theorem expandNames_empty_stem (env : Env) :
    expandNames env "".toUTF8 .at = none := by
  show (match String.fromUTF8? ("".toUTF8) with
    | some stemStr => if stemStr.isEmpty || !isVarName stemStr then none
      else some (List.intercalate [32] ((matchingNames env stemStr).map (fun n => n.toUTF8.toList)))
    | none => none) = none
  rw [show ("".toUTF8 : ByteArray) = ("".toByteArray) from rfl, fromUTF8?_toByteArray ""]
  simp

/-- A stem not starting with a letter or `_` is a bad substitution. -/
theorem expandNames_digit_stem (env : Env) :
    expandNames env "1F".toUTF8 .at = none := by
  show (match String.fromUTF8? ("1F".toUTF8) with
    | some stemStr => if stemStr.isEmpty || !isVarName stemStr then none
      else some (List.intercalate [32] ((matchingNames env stemStr).map (fun n => n.toUTF8.toList)))
    | none => none) = none
  rw [show ("1F".toUTF8 : ByteArray) = ("1F".toByteArray) from rfl, fromUTF8?_toByteArray "1F"]
  simp [isVarName]

/-- A stem that is not valid UTF-8 rejects. -/
theorem expandNames_invalid_utf8 (env : Env) :
    expandNames env (ByteArray.mk #[255]) .at = none := by
  unfold expandNames
  have hbad : (ByteArray.mk #[255]).IsValidUTF8 = false := by decide
  simp [String.fromUTF8?, hbad]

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

/-- Substring with no length applies to the resolved value. -/
theorem expandIndirect_substring_none {env : Env} {n target v : String}
    {offset : List WordPart} {obs : List UInt8} {off : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hbo : boundsOk offset none = true) (ho : expandParts env offset = some obs)
    (hio : intBound? obs = some off) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset none) =
      substringOf off none v := by
  simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
    fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio]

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
  simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
    fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hlb, hilb]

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
    (hs : caseSupported (some toks) v.toByteArray.toList = true) :
    expandIndirect env (.variable n.toUTF8 none) (.changeCase upper all (some pattern)) =
      some (applyCase upper all (some toks) v.toUTF8.toList) := by
  simp [expandIndirect, resolveIndirect, expandChangeCase, lookupVar, varName?,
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
    (hs : caseSupported (some toks) v.toByteArray.toList = true) :
    expandIndirect env (.variable n.toUTF8 none) (.toggleCase all (some pattern)) =
      some (toggleApply all (some toks) v.toUTF8.toList) := by
  simp [expandIndirect, resolveIndirect, expandToggleCase, lookupVar, varName?,
    fromUTF8?_toByteArray, h, hname, hv, hp, hs]

/-- An unset referrer rejects every indirect operator. -/
theorem expandIndirect_unset_referrer {env : Env} {n : String}
    {op : ParamOp (List WordPart)} (h : Env.lookup env n = none) :
    expandIndirect env (.variable n.toUTF8 none) op = none := by
  cases op <;> simp [expandIndirect, resolveIndirect, fromUTF8?_toByteArray, h]
/-- The transform operator applies to the resolved variable through the
direct expander, with no second copy of the transform logic. -/
theorem expandIndirect_transform_delegates {env : Env} {n target : String}
    {t : Transform} (h : Env.lookup env n = some target)
    (hname : isVarName target = true) :
    expandIndirect env (.variable n.toUTF8 none) (.transform t) =
      expandTransform env (.variable target.toUTF8 none) t := by
  simp [expandIndirect, resolveIndirect, h, hname, fromUTF8?_toByteArray]

/-- An unset referrer rejects an indirect transform. -/
theorem expandIndirect_transform_unset_referrer {env : Env} {n : String}
    {t : Transform} (h : Env.lookup env n = none) :
    expandIndirect env (.variable n.toUTF8 none) (.transform t) = none := by
  simp [expandIndirect, resolveIndirect, fromUTF8?_toByteArray, h]

/-- An unset variable expands to empty under `@E` and `@A`, as under
every other transform. -/
theorem expandTransform_unset {env : Env} {n : String} {t : Transform}
    (h : Env.lookup env n = none) :
    expandTransform env (.variable n.toUTF8 none) t = some [] := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, h]

/-- `@A` is the variable name, an equals sign, and the `@Q` quoting of
the value's bytes. -/
theorem expandTransform_assignment {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .assignment =
      some (n.toUTF8.toList ++ [61] ++ quoteBytes v.toUTF8.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

/-- `@E` decodes ANSI-C escapes in the value's bytes. -/
theorem expandTransform_escaped {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (hascii : asciiBytes v.toByteArray.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .escaped =
      some (decodeEscapes v.toUTF8.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv, hascii]

/-- Named escapes decode byte-wise, including the control escapes. -/
theorem decodeEscapes_named :
    decodeEscapes [97, 92, 116, 98, 92, 110, 99, 92, 101, 92, 118, 92, 102,
      92, 114, 92, 97, 92, 98, 92, 92] =
      [97, 9, 98, 10, 99, 27, 11, 12, 13, 7, 8, 92] := by
  simp [decodeEscapes, escapeByteE]

/-- Hexadecimal and octal escapes decode to their bytes, most
significant digit first, capped at two and three digits. -/
theorem decodeEscapes_numeric :
    decodeEscapes [92, 120, 52, 49, 92, 120, 52, 92, 49, 48, 49, 92, 49, 48, 49, 49] =
      [65, 4, 65, 65, 49] := by
  have h1 : digitValueOf.go 16 2 [52, 49, 92, 120, 52, 92, 49, 48, 49, 92, 49, 48, 49, 49] 0 = 65 := by decide
  have h2 : digitValueOf.go 16 2 [52, 92, 49, 48, 49, 92, 49, 48, 49, 49] 0 = 4 := by decide
  have h3 : digitValueOf.go 8 3 [49, 48, 49, 92, 49, 48, 49, 49] 0 = 65 := by decide
  have h4 : digitValueOf.go 8 3 [49, 48, 49, 49] 0 = 65 := by decide
  simp [decodeEscapes, escapeByteE, digitCount, digitValueOf, hexValue, h1, h2, h3, h4]

/-- Unicode escapes encode as UTF-8; surrogates take the three-byte
form. -/
theorem decodeEscapes_unicode :
    decodeEscapes [92, 117, 48, 48, 52, 49, 92, 117, 48, 48, 101, 57,
      92, 85, 48, 48, 48, 49, 70, 54, 48, 48, 92, 117, 68, 56, 48, 48] =
      [65, 195, 169, 240, 159, 152, 128, 237, 160, 128] := by
  have h1 : digitValueOf.go 16 4 [48, 48, 52, 49, 92, 117, 48, 48, 101, 57, 92, 85, 48, 48, 48, 49, 70, 54, 48, 48, 92, 117, 68, 56, 48, 48] 0 = 65 := by decide
  have h2 : digitValueOf.go 16 4 [48, 48, 101, 57, 92, 85, 48, 48, 48, 49, 70, 54, 48, 48, 92, 117, 68, 56, 48, 48] 0 = 233 := by decide
  have h3 : digitValueOf.go 16 8 [48, 48, 48, 49, 70, 54, 48, 48, 92, 117, 68, 56, 48, 48] 0 = 128512 := by decide
  have h4 : digitValueOf.go 16 4 [68, 56, 48, 48] 0 = 55296 := by decide
  simp [decodeEscapes, escapeByteE, digitCount, digitValueOf, hexValue, utf8OfCode, h1, h2, h3, h4]

/-- Unknown escapes and digit-less numeric escapes stay literal, and a
NUL byte truncates the value. -/
theorem decodeEscapes_literal_and_nul :
    decodeEscapes [92, 113, 92, 120, 90, 90, 92, 117, 92, 120, 52, 49] =
      [92, 113, 92, 120, 90, 90, 92, 117, 65] ∧
    decodeEscapes [97, 92, 48, 98] = [97] := by
  constructor
  · have h1 : digitValueOf.go 16 2 [52, 49] 0 = 65 := by decide
    simp [decodeEscapes, escapeByteE, digitCount, digitValueOf, hexValue, h1]
  · have h1 : digitValueOf.go 8 3 [48, 98] 0 = 0 := by decide
    simp [decodeEscapes, escapeByteE, digitCount, digitValueOf, hexValue, h1]


/-- A variable whose text parses as a literal evaluates to that
literal, wrapped to 64 bits, without changing the environment. -/
theorem evalArith_var_lit {fuel : Nat} {env : Env} {name text : String} {k : Int}
    (h : Env.lookup env name = some text) (hp : parseArith text = some (.lit k)) :
    evalArith (fuel + 2) env (.var name) = some (wrap64 k, env) := by
  simp [evalArith, lookupArith, evalVarText, h, hp, evalArith_lit]

/-- A literal body delegates to `parseArith` and `evalArithDefault`,
returning the wrapped value in decimal text. -/
theorem expandArithWord_lit {env : Env} {src : String} {n : Int}
    (hp : parseArith src = some (.lit n)) :
    expandArithWord env src = some (toString (wrap64 n), env) := by
  simp [expandArithWord, hp, evalArithDefault, evalArith_lit, isPureArith_lit]

/-- A bare variable whose text is a literal delegates the same way. -/
theorem expandArithWord_var_lit {env : Env} {src name text : String} {k : Int}
    (hp : parseArith src = some (.var name))
    (h : Env.lookup env name = some text)
    (hp2 : parseArith text = some (.lit k)) :
    expandArithWord env src = some (toString (wrap64 k), env) := by
  have hv : evalArith defaultFuel env (.var name) = some (wrap64 k, env) := by
    unfold defaultFuel
    exact evalArith_var_lit h hp2
  simp [expandArithWord, hp, evalArithDefault, hv, isPureArith_var]

/-- A pure expression whose evaluation leaves `Env` unchanged
expands to its decimal value. -/
theorem expandArithWord_pure {env : Env} {src : String} {e : Arith} {v : Int}
    (hp : parseArith src = some e) (h : isPureArith e = true)
    (hv : evalArithDefault env e = some (v, env)) :
    expandArithWord env src = some (toString v, env) := by
  simp [expandArithWord, hp, h, hv]

/-- A dynamic body rejects before any arithmetic is attempted. -/
theorem expandArith_none_of_expandParts_none {env : Env} {parts : List WordPart}
    (h : expandParts env parts = none) : expandArith env parts = none := by
  simp [expandArith, h]

/-- A body whose expansion is not valid UTF-8 rejects. -/
theorem expandArith_none_of_not_utf8 {env : Env} {parts : List WordPart}
    {bs : List UInt8} (h : expandParts env parts = some bs)
    (hdec : String.fromUTF8? bs.toByteArray = none) :
    expandArith env parts = none := by
  simp [expandArith, h, hdec]

/-- A mutating body rejects, even when its value would be determined. -/
theorem expandArith_none_of_impure {env : Env} {parts : List WordPart}
    {bs : List UInt8} {src : String} {e : Arith}
    (h : expandParts env parts = some bs)
    (hdec : String.fromUTF8? bs.toByteArray = some src)
    (hp : parseArith src = some e) (himp : isPureArith e = false) :
    expandArith env parts = none := by
  simp [expandArith, h, hdec, expandArithWord_impure_none hp himp]

end BashLean.Semantics
