import BashLean.Semantics.Fields
import BashLean.Semantics.ByteList
import BashLean.Semantics.SimpleCommand

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Field-expansion proofs

Proofs for the field-producing word expansion in
`BashLean/Semantics/Fields`: a quoted `${!prefix@}` yields one
field per matching name, or no field when nothing matches, and a
quoted `${!prefix*}` always yields one field. The same field
boundaries feed `expandArgs`, so command arguments and `for`
lists agree.
-/

namespace BashLean.Semantics

/-- Decoding the byte array rebuilt from two concatenated string
byte lists returns the concatenated string. -/
theorem fromUTF8?_append_toByteArray (a b : String) :
    String.fromUTF8? ((a.toByteArray.toList ++ b.toByteArray.toList).toByteArray) =
      some (a ++ b) := by
  have h : (a.toByteArray.toList ++ b.toByteArray.toList).toByteArray =
      (a ++ b).toByteArray := by
    apply ByteArray.ext
    rw [List.data_toByteArray, byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList]
    simp
  rw [h]; exact fromUTF8?_toByteArray _

/-- Decoding the byte array rebuilt from two concatenated string
UTF-8 byte lists returns the concatenated string. -/
theorem fromUTF8?_append_toUTF8 (a b : String) :
    String.fromUTF8? ((a.toUTF8.toList ++ b.toUTF8.toList).toByteArray) =
      some (a ++ b) := by
  have h : (a.toUTF8.toList ++ b.toUTF8.toList).toByteArray = (a ++ b).toUTF8 := by
    apply ByteArray.ext
    rw [List.data_toByteArray, byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList]
    simp
  rw [h]; exact fromUTF8?_toUTF8 _

/-- Decoding the concatenation of two rebuilt string byte arrays
returns the concatenated string. -/
theorem fromUTF8?_append_rebuilt (a b : String) :
    String.fromUTF8? (a.toByteArray.toList.toByteArray ++ b.toByteArray.toList.toByteArray) =
      some (a ++ b) := by
  have h1 : a.toByteArray.toList.toByteArray = a.toByteArray := by
    apply ByteArray.ext; rw [List.data_toByteArray, byteArray_toList_eq_data_toList]
  have h2 : b.toByteArray.toList.toByteArray = b.toByteArray := by
    apply ByteArray.ext; rw [List.data_toByteArray, byteArray_toList_eq_data_toList]
  rw [h1, h2]
  show String.fromUTF8? (a.toByteArray ++ b.toByteArray) = some (a ++ b)
  rw [← String.toByteArray_append]
  exact fromUTF8?_toByteArray _

/-- Decoding the concatenation of two rebuilt UTF-8 byte arrays
returns the concatenated string. -/
theorem fromUTF8?_append_rebuilt_utf8 (a b : String) :
    String.fromUTF8? (a.toUTF8.toList.toByteArray ++ b.toUTF8.toList.toByteArray) =
      some (a ++ b) := by
  have h1 : a.toUTF8.toList.toByteArray = a.toUTF8 := by
    apply ByteArray.ext; rw [List.data_toByteArray, byteArray_toList_eq_data_toList]
  have h2 : b.toUTF8.toList.toByteArray = b.toUTF8 := by
    apply ByteArray.ext; rw [List.data_toByteArray, byteArray_toList_eq_data_toList]
  rw [h1, h2]
  have h3 : a.toUTF8 ++ b.toUTF8 = (a ++ b).toUTF8 := by
    unfold String.toUTF8; simp
  rw [h3]; exact fromUTF8?_toUTF8 _

/-- No names match an empty environment. -/
theorem atMatches_empty (stem : String) (hne : stem ≠ "") (hname : isVarName stem = true) :
    atMatches [] stem.toUTF8 = some [] := by
  unfold atMatches
  rw [fromUTF8?_toUTF8]
  simp [matchingNames, dedupNames, dedupNamesAux, hne, hname]

/-- The two `ZZ_` names, in environment order. -/
theorem atMatches_two :
    atMatches [("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ".toUTF8 =
      some ["ZZ_A".toUTF8.toList, "ZZ_B".toUTF8.toList] := by
  unfold atMatches
  rw [fromUTF8?_toUTF8]
  have hmn : matchingNames [("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ" = ["ZZ_A", "ZZ_B"] := rfl
  simp [hmn, isVarName]

/-- A single matching name. -/
theorem atMatches_one :
    atMatches [("ZZ_A", "1"), ("OTHER", "2")] "ZZ".toUTF8 =
      some ["ZZ_A".toUTF8.toList] := by
  unfold atMatches
  rw [fromUTF8?_toUTF8]
  have hmn : matchingNames [("ZZ_A", "1"), ("OTHER", "2")] "ZZ" = ["ZZ_A"] := rfl
  simp [hmn, isVarName]

/-- A quoted `${!prefix@}` with no matches yields no field. -/
theorem staticFields_quoted_at_zero :
    staticFields? [] ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ =
      some [] := by
  unfold staticFields?
  simp only [expandFieldParts]
  rw [atMatches_empty "ZZ" (by decide) (by decide)]
  simp only [continueAtMatches, applyMatches, expandFieldParts]
  unfold continueAfterGroup
  simp only [expandFieldParts]
  simp

/-- A quoted `${!prefix@}` with one match yields that one field. -/
theorem staticFields_quoted_at_one :
    staticFields? [("ZZ_A", "1"), ("OTHER", "2")]
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ =
      some ["ZZ_A"] := by
  unfold staticFields?
  simp only [expandFieldParts]
  rw [atMatches_one]
  simp only [continueAfterGroup, continueAtMatches, applyMatches, expandFieldParts]
  unfold continueAfterGroup
  simp only [expandFieldParts]
  simp [fromUTF8?_toByteArray_toList]

/-- A quoted `${!prefix@}` with two matches yields two fields,
in environment order, not one space-joined field. -/
theorem staticFields_quoted_at_two :
    staticFields? [("ZZ_A", "1"), ("ZZ_B", "2")]
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ =
      some ["ZZ_A", "ZZ_B"] := by
  unfold staticFields?
  simp only [expandFieldParts]
  rw [atMatches_two]
  simp only [continueAfterGroup, continueAtMatches, applyMatches, expandFieldParts]
  unfold continueAfterGroup
  simp only [expandFieldParts]
  simp [initMatches, lastMatch, fromUTF8?_toByteArray_toList]

/-- Affixes distribute over a quoted `${!prefix@}`: the prefix
attaches to the first match and the suffix to the last. -/
theorem staticFields_quoted_at_affix :
    staticFields? [("ZZ_A", "1"), ("ZZ_B", "2")]
      ⟨⟨0, 0⟩, [.doubleQuoted
        [.literal "x".toUTF8, .parameter (.names "ZZ".toUTF8 .at), .literal "y".toUTF8]]⟩ =
      some ["xZZ_A", "ZZ_By"] := by
  unfold staticFields?
  simp only [expandFieldParts]
  rw [atMatches_two]
  simp only [continueAfterGroup, continueAtMatches, applyMatches, expandFieldParts]
  unfold continueAfterGroup
  simp only [expandFieldParts]
  simp [initMatches, lastMatch, expandPart, fromUTF8?_toByteArray_toList,
    fromUTF8?_append_toByteArray, fromUTF8?_append_toUTF8, fromUTF8?_append_rebuilt,
    fromUTF8?_append_rebuilt_utf8]

/-- With no matches, affixes join across the expansion into one
field. -/
theorem staticFields_quoted_at_zero_affix :
    staticFields? []
      ⟨⟨0, 0⟩, [.doubleQuoted
        [.literal "x".toUTF8, .parameter (.names "ZZ".toUTF8 .at), .literal "y".toUTF8]]⟩ =
      some ["xy"] := by
  unfold staticFields?
  simp only [expandFieldParts]
  rw [atMatches_empty "ZZ" (by decide) (by decide)]
  simp only [continueAfterGroup, continueAtMatches, applyMatches, expandFieldParts]
  unfold continueAfterGroup
  simp only [expandFieldParts]
  simp [expandPart, isQuotedPart]
  have hx : "x".toByteArray.toList = [120] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  have hy : "y".toByteArray.toList = [121] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  simp only [hx, hy]
  have h : ([120, 121] : List UInt8).toByteArray = "xy".toByteArray := by decide
  simp [h, fromUTF8?_toByteArray]

/-- An empty quoted prefix opens a field, so `""${!prefix@}`
yields one empty field even with no matches. -/
theorem staticFields_quoted_at_zero_empty_prefix :
    staticFields? []
      ⟨⟨0, 0⟩, [.doubleQuoted [], .doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ =
      some [""] := by
  unfold staticFields?
  simp only [expandFieldParts]
  unfold continueAfterGroup
  simp only [expandFieldParts]
  rw [atMatches_empty "ZZ" (by decide) (by decide)]
  simp only [continueAtMatches, applyMatches, expandFieldParts]
  unfold continueAfterGroup
  simp only [expandFieldParts]
  simp [show String.fromUTF8? ByteArray.empty = some "" from by decide]

/-- `expandNames` joins two `ZZ_` names with the `@` space. -/
theorem expandNames_at_two :
    expandNames [("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ".toUTF8 .at =
      some ("ZZ_A".toUTF8.toList ++ [32] ++ "ZZ_B".toUTF8.toList) := by
  unfold expandNames
  rw [fromUTF8?_toUTF8]
  simp [matchingNames, dedupNames, dedupNamesAux, hasNamePrefix, hasNamePrefixList, isVarName]

/-- `expandNames` joins two `ZZ_` names with the first `IFS`
character for `*`. -/
theorem expandNames_star_ifs :
    expandNames [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ".toUTF8 .star =
      some ("ZZ_A".toUTF8.toList ++ ":".toUTF8.toList ++ "ZZ_B".toUTF8.toList) := by
  unfold expandNames
  rw [fromUTF8?_toUTF8]
  simp [matchingNames, dedupNames, dedupNamesAux, hasNamePrefix, hasNamePrefixList, isVarName,
    starSeparator, Env.lookup]

/-- A quoted `${!prefix*}` always yields exactly one field, joined
with the first character of `IFS`. -/
theorem staticFields_quoted_star_ifs :
    staticFields? [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")]
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .star)]]⟩ =
      some ["ZZ_A:ZZ_B"] := by
  unfold staticFields?
  simp only [expandFieldParts]
  unfold continueAfterGroup
  simp only [expandFieldParts]
  simp only [expandPart]
  rw [expandNames_star_ifs]
  have hne : ([] ++ ("ZZ_A".toUTF8.toList ++ ":".toUTF8.toList ++ "ZZ_B".toUTF8.toList)).isEmpty = false := by
    rw [List.nil_append]
    have h1 : "ZZ_A".toUTF8.toList ≠ [] := by
      rw [byteArray_toList_eq_data_toList]; decide
    have hne' : ("ZZ_A".toUTF8.toList ++ ":".toUTF8.toList ++ "ZZ_B".toUTF8.toList) ≠ [] := by
      intro h
      rw [List.append_eq_nil_iff, List.append_eq_nil_iff] at h
      exact h1 h.1.1
    rw [← Bool.not_eq_true, List.isEmpty_iff]
    exact hne'
  have h : ("ZZ_A".toUTF8.toList ++ ":".toUTF8.toList ++ "ZZ_B".toUTF8.toList).toByteArray =
      "ZZ_A:ZZ_B".toUTF8 := by
    have e1 : ("ZZ_A".toUTF8.toList).toByteArray = "ZZ_A".toUTF8 := by
      apply ByteArray.ext; rw [List.data_toByteArray, byteArray_toList_eq_data_toList]
    have e2 : (":".toUTF8.toList).toByteArray = ":".toUTF8 := by
      apply ByteArray.ext; rw [List.data_toByteArray, byteArray_toList_eq_data_toList]
    have e3 : ("ZZ_B".toUTF8.toList).toByteArray = "ZZ_B".toUTF8 := by
      apply ByteArray.ext; rw [List.data_toByteArray, byteArray_toList_eq_data_toList]
    rw [List.toByteArray_append, List.toByteArray_append, e1, e2, e3]
    unfold String.toUTF8; rfl
  simp only [hne, isQuotedPart]
  rw [if_pos (by simp)]
  show (String.fromUTF8? ("ZZ_A".toUTF8.toList ++ ":".toUTF8.toList ++ "ZZ_B".toUTF8.toList).toByteArray).bind
      (fun s => some [s]) = some ["ZZ_A:ZZ_B"]
  rw [h, fromUTF8?_toUTF8]
  rfl

/-- An unquoted `${!prefix@}` keeps the single space-joined
rendering of `expandNames`. -/
theorem staticFields_unquoted_at_joined :
    staticFields? [("ZZ_A", "1"), ("ZZ_B", "2")]
      ⟨⟨0, 0⟩, [.parameter (.names "ZZ".toUTF8 .at)]⟩ =
      some ["ZZ_A ZZ_B"] := by
  unfold staticFields?
  simp only [expandFieldParts]
  simp only [expandPart]
  rw [expandNames_at_two]
  have h1 : ("ZZ_A".toByteArray.toList).toByteArray = "ZZ_A".toByteArray := by
    apply ByteArray.ext; rw [List.data_toByteArray, byteArray_toList_eq_data_toList]
  have h2 : (32 :: "ZZ_B".toByteArray.toList).toByteArray = " ZZ_B".toByteArray := by
    apply ByteArray.ext; rw [List.data_toByteArray, byteArray_toList_eq_data_toList]
    rfl
  have h : "ZZ_A".toByteArray ++ " ZZ_B".toByteArray = "ZZ_A ZZ_B".toByteArray := by
    rw [← String.toByteArray_append]; rfl
  simp [h1, h2, h, fromUTF8?_toByteArray]

/-- A word with a quoted `${!prefix@}` is detected by
`wordHasQuotedAt`. -/
theorem wordHasQuotedAt_quoted_at :
    wordHasQuotedAt ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ = true :=
  rfl

/-- A word with a quoted `${!prefix@}` and no matches contributes
no field to `expandArgs`, so a command made only of it runs no
command word. -/
theorem expandArgs_quoted_at_zero (ws : List Word) (hrest : expandArgs [] ws = some []) :
    expandArgs [] (⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ :: ws) =
      some [] := by
  unfold expandArgs
  rw [wordHasQuotedAt_quoted_at, staticFields_quoted_at_zero, hrest]
  simp

/-- A word with a quoted `${!prefix@}` and two matches contributes
two fields to `expandArgs`, in order. -/
theorem expandArgs_quoted_at_two (ws : List Word)
    (hrest : expandArgs [("ZZ_A", "1"), ("ZZ_B", "2")] ws = some []) :
    expandArgs [("ZZ_A", "1"), ("ZZ_B", "2")]
      (⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ :: ws) =
      some ["ZZ_A", "ZZ_B"] := by
  unfold expandArgs
  rw [wordHasQuotedAt_quoted_at, staticFields_quoted_at_two, hrest]
  simp

end BashLean.Semantics
