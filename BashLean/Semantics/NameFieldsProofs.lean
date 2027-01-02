import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.NameFields
import BashLean.Semantics.ByteList

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Quoted `${!prefix@}` field proofs

Proofs for `expandNamesFields` in `BashLean.Semantics.StaticWord`:
a quoted `${!prefix@}` gives one field per matching name, and a
quoted `${!prefix*}` gives one joined field.
-/

namespace BashLean.Semantics

/-- A valid nonempty stem expands a quoted `${!prefix@}` to one
field per matching name, in `matchingNames` order. -/
theorem expandNamesFields_at_of (env : Env) (stem : String) (hne : stem ≠ "")
    (hname : isVarName stem = true) :
    expandNamesFields env stem.toUTF8 .at =
      some ((matchingNames env stem).map (fun n => n.toUTF8.toList)) := by
  have hdec : String.fromUTF8? stem.toUTF8 = some stem := fromUTF8?_toByteArray stem
  unfold expandNamesFields
  rw [hdec]
  have hempty : stem.isEmpty = false := by
    cases he : stem.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp he) hne
  simp [hempty, hname]

/-- A valid nonempty stem expands a quoted `${!prefix*}` to a
single field joined by the `IFS` separator. -/
theorem expandNamesFields_star_of (env : Env) (stem : String) (hne : stem ≠ "")
    (hname : isVarName stem = true) :
    expandNamesFields env stem.toUTF8 .star =
      some [List.intercalate (starSeparator env)
        ((matchingNames env stem).map (fun n => n.toUTF8.toList))] := by
  have hdec : String.fromUTF8? stem.toUTF8 = some stem := fromUTF8?_toByteArray stem
  unfold expandNamesFields
  rw [hdec]
  have hempty : stem.isEmpty = false := by
    cases he : stem.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp he) hne
  simp [hempty, hname]

/-- The empty stem rejects for the field form too. -/
theorem expandNamesFields_empty_stem (env : Env) :
    expandNamesFields env "".toUTF8 .at = none := by
  unfold expandNamesFields
  rw [show ("".toUTF8 : ByteArray) = ("".toByteArray) from rfl, fromUTF8?_toByteArray ""]
  simp

/-- Two matching names give two `@` fields. -/
theorem expandNamesFields_at_two :
    expandNamesFields [("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ".toUTF8 .at =
      some ["ZZ_A".toUTF8.toList, "ZZ_B".toUTF8.toList] := by
  rw [expandNamesFields_at_of _ _ (by decide) (by decide)]
  rfl

/-- No matching names give no `@` fields. -/
theorem expandNamesFields_at_none :
    expandNamesFields ([] : Env) "ZZ".toUTF8 .at = some [] := by
  rw [expandNamesFields_at_of _ _ (by decide) (by decide)]
  rfl

/-- One matching name gives one `@` field. -/
theorem expandNamesFields_at_one :
    expandNamesFields [("ZZ_A", "1")] "ZZ".toUTF8 .at =
      some ["ZZ_A".toUTF8.toList] := by
  rw [expandNamesFields_at_of _ _ (by decide) (by decide)]
  rfl

/-- Two matching names give one `*` field, joined by a space
when `IFS` is unset. -/
theorem expandNamesFields_star_two_unset :
    expandNamesFields [("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ".toUTF8 .star =
      some ["ZZ_A".toUTF8.toList ++ [32] ++ "ZZ_B".toUTF8.toList] := by
  rw [expandNamesFields_star_of _ _ (by decide) (by decide)]
  have hmn : matchingNames [("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ" = ["ZZ_A", "ZZ_B"] := rfl
  have hsep : starSeparator [("ZZ_A", "1"), ("ZZ_B", "2")] = [32] := by
    simp [starSeparator, Env.lookup]
  rw [hmn, hsep]
  simp [List.intercalate]

/-- Two matching names give one `*` field, joined by the first
character of a non-space `IFS`. -/
theorem expandNamesFields_star_two_ifs_colon :
    expandNamesFields [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ".toUTF8 .star =
      some ["ZZ_A".toUTF8.toList ++ ":".toUTF8.toList ++ "ZZ_B".toUTF8.toList] := by
  rw [expandNamesFields_star_of _ _ (by decide) (by decide)]
  have hmn : matchingNames [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ" =
      ["ZZ_A", "ZZ_B"] := rfl
  have hsep : starSeparator [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")] =
      ":".toUTF8.toList := by simp [starSeparator, Env.lookup]
  rw [hmn, hsep]
  simp [List.intercalate]

end BashLean.Semantics
