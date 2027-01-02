import BashLean.Semantics.FieldGuard
import BashLean.Semantics.StaticWordLength

/-!
# Field-guard proofs

Proofs for `fieldGuard` in `BashLean.Semantics.FieldGuard`: a word
with an unquoted expansion containing an `IFS` character or a glob
metacharacter is rejected, while the same characters in a quoted
part, or in an expansion with an empty `IFS`, are accepted.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- An unset `IFS` defaults to space, tab and newline. -/
theorem ifsChars_unset (env : Env) (h : Env.lookup env "IFS" = none) :
    ifsChars env = [' ', '\t', '\n'] := by
  simp [ifsChars, h]

/-- The `IFS` characters are exactly the characters of its value. -/
theorem ifsChars_of_lookup (env : Env) {v : String}
    (h : Env.lookup env "IFS" = some v) :
    ifsChars env = v.toList := by
  simp [ifsChars, h]

/-- A space is an `IFS` character when `IFS` is unset. -/
theorem hasIfsChar_unset_space (env : Env) (h : Env.lookup env "IFS" = none) :
    hasIfsChar env "true false" = true := by
  simp [hasIfsChar, ifsChars, h]

/-- A space is not an `IFS` character when `IFS` is empty. -/
theorem hasIfsChar_empty_ifs (env : Env) (h : Env.lookup env "IFS" = some "") :
    hasIfsChar env "true false" = false := by
  simp [hasIfsChar, ifsChars, h]

/-- `*` is a glob metacharacter. -/
theorem hasGlobChar_star : hasGlobChar "a*b" = true := by
  simp [hasGlobChar]

/-- A string without glob metacharacters is not globbed. -/
theorem hasGlobChar_none : hasGlobChar "true" = false := by
  simp [hasGlobChar]

/-- A set bare variable expands to its value through the guard's
substitution check. -/
theorem unquotedSubstString?_bare_set {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    unquotedSubstString? env (.parameter (.bare (.variable n.toUTF8 none)) : WordPart) =
      some v := by
  have e : expandPart env (.parameter (.bare (.variable n.toUTF8 none)) : WordPart) =
      some v.toUTF8.toList := by
    simp only [expandPart]
    exact expandParam_set h
  unfold unquotedSubstString?
  show ((expandPart env (.parameter (.bare (.variable n.toUTF8 none)) : WordPart)).bind
      fun bytes => String.fromUTF8? (List.toByteArray bytes)) = some v
  rw [e]
  simp only [Option.bind_some]
  exact fromUTF8?_toList_toByteArray v

/-- A set bare variable whose value contains a space needs splitting
when `IFS` is unset. -/
theorem substNeedsSplitOrGlob_bare_space {env : Env} {n : String}
    (h : Env.lookup env "IFS" = none) (hv : Env.lookup env n = some "true false") :
    substNeedsSplitOrGlob env (.parameter (.bare (.variable n.toUTF8 none)) : WordPart) = true := by
  unfold substNeedsSplitOrGlob
  rw [unquotedSubstString?_bare_set hv]
  simp [hasIfsChar, hasGlobChar, ifsChars, h]

/-- A set bare variable whose value contains a glob metacharacter
needs pathname expansion. -/
theorem substNeedsSplitOrGlob_bare_glob {env : Env} {n : String}
    (hv : Env.lookup env n = some "a*b") :
    substNeedsSplitOrGlob env (.parameter (.bare (.variable n.toUTF8 none)) : WordPart) = true := by
  unfold substNeedsSplitOrGlob
  rw [unquotedSubstString?_bare_set hv]
  simp [hasIfsChar, hasGlobChar]

/-- A set bare variable with a clean value needs neither. -/
theorem substNeedsSplitOrGlob_bare_clean {env : Env} {n : String}
    (h : Env.lookup env "IFS" = none) (hv : Env.lookup env n = some "true") :
    substNeedsSplitOrGlob env (.parameter (.bare (.variable n.toUTF8 none)) : WordPart) = false := by
  unfold substNeedsSplitOrGlob
  rw [unquotedSubstString?_bare_set hv]
  simp [hasIfsChar, hasGlobChar, ifsChars, h]

/-- A quoted expansion is exempt from the guard, however its value
reads. -/
theorem fieldGuard_quoted_exempt {env : Env} {n : String}
    (hv : Env.lookup env n = some "true false") :
    fieldGuard env ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.bare (.variable n.toUTF8 none))]]⟩ =
      true := by
  simp [fieldGuard]

/-- A bare variable whose value contains a space is rejected by the
guard when `IFS` is unset. -/
theorem fieldGuard_unquoted_space {env : Env} {n : String}
    (h : Env.lookup env "IFS" = none) (hv : Env.lookup env n = some "true false") :
    fieldGuard env ⟨⟨0, 0⟩, [.parameter (.bare (.variable n.toUTF8 none))]⟩ = false := by
  unfold fieldGuard
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [substNeedsSplitOrGlob_bare_space h hv]
  decide

/-- A bare variable whose value contains a glob metacharacter is
rejected by the guard. -/
theorem fieldGuard_unquoted_glob {env : Env} {n : String}
    (hv : Env.lookup env n = some "a*b") :
    fieldGuard env ⟨⟨0, 0⟩, [.parameter (.bare (.variable n.toUTF8 none))]⟩ = false := by
  unfold fieldGuard
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [substNeedsSplitOrGlob_bare_glob hv]
  decide

/-- A bare variable with a clean value passes the guard. -/
theorem fieldGuard_unquoted_clean {env : Env} {n : String}
    (h : Env.lookup env "IFS" = none) (hv : Env.lookup env n = some "true") :
    fieldGuard env ⟨⟨0, 0⟩, [.parameter (.bare (.variable n.toUTF8 none))]⟩ = true := by
  unfold fieldGuard
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [substNeedsSplitOrGlob_bare_clean h hv]
  decide

/-- A literal word passes the guard: literals contribute their
characters literally and cannot split. -/
theorem fieldGuard_literal (env : Env) (b : ByteArray) :
    fieldGuard env ⟨⟨0, 0⟩, [.literal b]⟩ = true := by
  simp [fieldGuard]

/-- An empty `IFS` disables splitting: a space in an unquoted
expansion is then a single field. -/
theorem fieldGuard_empty_ifs_space {env : Env} {n : String}
    (h : Env.lookup env "IFS" = some "") (hv : Env.lookup env n = some "true false") :
    fieldGuard env ⟨⟨0, 0⟩, [.parameter (.bare (.variable n.toUTF8 none))]⟩ = true := by
  unfold fieldGuard
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  unfold substNeedsSplitOrGlob
  rw [unquotedSubstString?_bare_set hv]
  simp [hasIfsChar, hasGlobChar, ifsChars, h]

end BashLean.Semantics
