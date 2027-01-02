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

/-- `List.eraseDups` keeps each element at most once. -/
theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  have hloop : ∀ (as bs : List α), bs.Nodup →
      (List.eraseDupsBy.loop (· == ·) as bs).Nodup := by
    intro as
    induction as with
    | nil =>
      intro bs hbs
      show bs.reverse.Nodup
      unfold List.Nodup at *
      rw [List.pairwise_reverse]
      apply List.Pairwise.imp _ hbs
      intro a b hab; exact Ne.symm hab
    | cons a as ih =>
      intro bs hbs
      unfold List.eraseDupsBy.loop
      split
      · next h =>
        exact ih bs hbs
      · next h =>
        apply ih
        rw [List.nodup_cons]
        refine ⟨?_, hbs⟩
        intro ha
        have hany : bs.any (fun x => a == x) = true :=
          List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩
        rw [hany] at h
        exact absurd h (by simp)
  have hdef : l.eraseDups = List.eraseDupsBy.loop (· == ·) l [] := by rfl
  rw [hdef]
  exact hloop l [] List.nodup_nil

theorem string_le_trans (a b c : String) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  List.le_trans hab hbc

theorem string_le_total (a b : String) : a ≤ b ∨ b ≤ a := by
  by_cases h : b < a
  · exact Or.inr (List.lt_asymm h)
  · exact Or.inl h

/-- Every name `prefixNames` returns carries the prefix. -/
theorem mem_prefixNames_prefix {env : Env} {pre : String} {name : String}
    (h : name ∈ prefixNames env pre) : pre.isPrefixOf name = true := by
  unfold prefixNames at h
  split at h
  · simp at h
  · rw [List.mem_mergeSort, List.mem_eraseDups] at h
    rw [List.mem_filterMap] at h
    obtain ⟨kv, hmem, hif⟩ := h
    have h' : (if pre.isPrefixOf kv.1 then some kv.1 else none) = some name := hif
    split at h'
    · injection h' with hname_eq
      rw [← hname_eq]
      exact by assumption
    · simp at h'

/-- Every name `prefixNames` returns is a name in the environment. -/
theorem mem_prefixNames_env {env : Env} {pre : String} {name : String}
    (h : name ∈ prefixNames env pre) : ∃ v, (name, v) ∈ env := by
  unfold prefixNames at h
  split at h
  · simp at h
  · rw [List.mem_mergeSort, List.mem_eraseDups] at h
    rw [List.mem_filterMap] at h
    obtain ⟨kv, hmem, hif⟩ := h
    have h' : (if pre.isPrefixOf kv.1 then some kv.1 else none) = some name := hif
    split at h'
    · injection h' with hname_eq
      exact ⟨kv.2, hname_eq ▸ hmem⟩
    · simp at h'

/-- `prefixNames` returns each name at most once. -/
theorem prefixNames_nodup (env : Env) (pre : String) : (prefixNames env pre).Nodup := by
  unfold prefixNames
  split
  · exact List.nodup_nil
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (eraseDups_nodup _)

/-- `prefixNames` returns the names in bytewise sorted order. -/
theorem prefixNames_sorted (env : Env) (pre : String) :
    (prefixNames env pre).Pairwise (· ≤ ·) := by
  unfold prefixNames
  split
  · exact List.Pairwise.nil
  · have h := List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (l := (env.filterMap fun kv => if pre.isPrefixOf kv.1 then some kv.1 else none).eraseDups)
      (by intro a b c hab hbc
          simp only [decide_eq_true_eq] at hab hbc ⊢
          exact string_le_trans a b c hab hbc)
      (by intro a b; simp only [decide_eq_true_eq, Bool.or_eq_true]
          exact string_le_total a b)
    simpa using h

/-- An empty prefix matches nothing. -/
theorem prefixNames_empty (env : Env) : prefixNames env "" = [] := by
  simp [prefixNames]

/-- No name in the environment carries the prefix, so the list is empty. -/
theorem prefixNames_none {env : Env} {pre : String}
    (h : ∀ kv ∈ env, pre.isPrefixOf kv.1 = false) : prefixNames env pre = [] := by
  unfold prefixNames
  split
  · rfl
  · have hfm : List.filterMap
        (fun kv => if pre.isPrefixOf kv.1 then some kv.1 else none) env = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro kv hkv
      rw [h kv hkv]
      rfl
    rw [hfm]
    simp

/-- A digit-led stem is a bad substitution and rejects the word. -/
theorem expandNames_digit_none (env : Env) (quoted : Bool) :
    expandNames env "1".toUTF8 .star quoted = none := by
  show (match String.fromUTF8? "1".toByteArray with
    | none => none
    | some pre => if prefixStemOk "1".toByteArray = true then
        (match AllElements.star with
        | .at => if quoted then
            some (String.intercalate (namesSeparator env AllElements.at)
              (prefixNames env pre)).toUTF8.toList
          else none
        | .star =>
            some (String.intercalate (namesSeparator env AllElements.star)
              (prefixNames env pre)).toUTF8.toList)
      else none) = none
  rw [fromUTF8?_toByteArray]
  have hok : prefixStemOk "1".toByteArray = false := by
    have hlist : ("1".toByteArray).toList = [49] := by
      have h1 : "1" = String.ofList ['1'] := rfl
      rw [h1, String.toByteArray_ofList, List.utf8Encode_singleton,
        String.utf8EncodeChar_eq_singleton (by decide)]
      have hval : ('1'.val.toUInt8 : UInt8) = 49 := by decide
      rw [hval]
      show (List.toByteArray [49]).toList = [49]
      unfold ByteArray.toList
      show ByteArray.toList.loop (List.toByteArray [49]) 0 [] = [49]
      rw [show List.toByteArray [49] = ⟨#[49]⟩ from rfl]
      show ByteArray.toList.loop (⟨#[49]⟩ : ByteArray) 0 [] = [49]
      unfold ByteArray.toList.loop
      show (if 0 < (⟨#[49]⟩ : ByteArray).size then
          ByteArray.toList.loop (⟨#[49]⟩ : ByteArray) (0 + 1)
            ((⟨#[49]⟩ : ByteArray).get! 0 :: []) else [].reverse) = [49]
      rw [ite_eq_left (by decide)]
      show ByteArray.toList.loop (⟨#[49]⟩ : ByteArray) 1 [49] = [49]
      unfold ByteArray.toList.loop
      show (if 1 < (⟨#[49]⟩ : ByteArray).size then
          ByteArray.toList.loop (⟨#[49]⟩ : ByteArray) (1 + 1)
            ((⟨#[49]⟩ : ByteArray).get! 1 :: [49]) else [49].reverse) = [49]
      rw [ite_eq_right (by decide)]
      rfl
    unfold prefixStemOk
    rw [hlist]
    rfl
  rw [hok]
  rfl

/-- With `IFS` unset, the `@` form joins with a space. -/
theorem namesSeparator_at_unset {env : Env} (h : Env.lookup env "IFS" = none) :
    namesSeparator env .at = " " := by
  simp [namesSeparator, h]

/-- With `IFS` set and empty, the quoted `@` form still joins with
a space, unlike the `*` form. -/
theorem namesSeparator_at_empty {env : Env} (h : Env.lookup env "IFS" = some "") :
    namesSeparator env .at = " " := by
  simp [namesSeparator, h]

/-- An unquoted `@` form expands to one word per name, so it rejects
the word. -/
theorem expandNames_at_unquoted_none (env : Env) (stem : ByteArray) :
    expandNames env stem .at false = none := by
  unfold expandNames
  split
  · rfl
  · split
    · rfl
    · rfl

/-- With `IFS` unset, the `*` form joins with a space. -/
theorem namesSeparator_star_unset {env : Env} (h : Env.lookup env "IFS" = none) :
    namesSeparator env .star = " " := by
  simp [namesSeparator, h]

/-- With `IFS` set and empty, the `*` form joins with no separator. -/
theorem namesSeparator_star_empty {env : Env} (h : Env.lookup env "IFS" = some "") :
    namesSeparator env .star = "" := by
  simp [namesSeparator, h]

/-- With `IFS` set and nonempty, the `@` form joins with its first
character. -/
theorem namesSeparator_at_first {env : Env} {w : String} {c : Char} {rest : List Char}
    (h : Env.lookup env "IFS" = some w) (hv : w.toList = c :: rest) :
    namesSeparator env .at = String.ofList [c] := by
  have hvne : w ≠ "" := by
    intro hw0
    rw [hw0] at hv
    simp at hv
  rw [namesSeparator, h]
  split
  · rename_i heq
    injection heq
  · rename_i heq
    injection heq with hww
    · exact absurd hww hvne
  · rename_i heq
    injection heq with hww
    subst hww
    rw [hv]

/-- With `IFS` set and nonempty, the `*` form joins with its first character. -/
theorem namesSeparator_star_first {env : Env} {w : String} {c : Char} {rest : List Char}
    (h : Env.lookup env "IFS" = some w) (hv : w.toList = c :: rest) :
    namesSeparator env .star = String.ofList [c] := by
  have hvne : w ≠ "" := by
    intro hw0
    rw [hw0] at hv
    simp at hv
  rw [namesSeparator, h]
  split
  · rename_i heq
    injection heq
  · rename_i heq
    injection heq with hww
    · exact absurd hww hvne
  · rename_i heq
    injection heq with hww
    subst hww
    rw [hv]

end BashLean.Semantics
