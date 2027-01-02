import BashLean.Semantics.StaticWord
import BashLean.Semantics.NameListProofs

/-!
# Byte-array contents as lists

`ByteArray.toList` is the array's contents, and decoding a string's
UTF-8 bytes returns the string.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toUTF8 (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

theorem fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n :=
  fromUTF8?_toUTF8 n

/-- `ByteArray.toList` is the list of the array's contents, proved by
induction on the well-founded loop with the invariant that the loop
returns the accumulated list reversed followed by the remaining
contents. -/
theorem byteArray_toList_eq_data_toList (b : ByteArray) :
    b.toList = b.data.toList := by
  have hget : ∀ (i : Nat) (h : i < b.size), b.get! i = b.data.toList[i] := by
    intro i h
    cases b with
    | mk data =>
      have hs : i < data.size := h
      simp [ByteArray.get!, Array.getElem_toList, hs]
  have hdrop : ∀ (i : Nat) (l : List UInt8) (h : i < l.length),
      l.drop i = l[i]'h :: l.drop (i + 1) := by
    intro i
    induction i with
    | zero => intro l h; cases l with | nil => simp at h | cons x xs => rfl
    | succ k ih =>
      intro l h
      cases l with
      | nil => simp at h
      | cons x xs =>
        have this : k < xs.length := by simpa using h
        simp only [List.drop]
        rw [ih xs this]
        rfl
  have hloop : ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop b i r with
    | case1 =>
      rename_i i' r' hlt ih
      have hsize : b.size = b.data.toList.length := by
        cases b with
        | mk data => simp [ByteArray.size, Array.length_toList]
      have hlen : i' < b.data.toList.length := by rw [← hsize]; exact hlt
      rw [ih, hdrop _ _ hlen, hget _ hlt]
      simp [List.reverse_cons]
    | case2 => simp_all
  have h := hloop 0 []
  simpa [ByteArray.toList] using h

/-- Decoding the UTF-8 bytes of a string's own byte list returns it.
The byte-list round trip is the identity on the string's byte array:
`ByteArray.toList` is the array's contents and `List.toByteArray`
reassembles them. -/
theorem fromUTF8?_toByteArray_toList (n : String) :
    String.fromUTF8? n.toByteArray.toList.toByteArray = some n := by
  have h : n.toByteArray.toList.toByteArray = n.toByteArray := by
    apply ByteArray.ext
    rw [byteArray_toList_eq_data_toList]
    -- Now the goal is about `(n.toByteArray.data.toList).toByteArray.data`;
    -- `List.toList_data_toByteArray` says its `toList` is the contents,
    -- and arrays are determined by their contents.
    have hdata : ∀ (l : List UInt8), l.toByteArray.data = { toList := l } := by
      intro l
      fun_induction List.toByteArray.loop l ByteArray.empty with
      | case1 => simp [List.toByteArray.loop]
      | case2 => simp_all [List.toByteArray.loop]
    have := hdata (n.toByteArray.toList)
    rw [byteArray_toList_eq_data_toList] at this
    exact this
  rw [h]
  exact fromUTF8?_toByteArray n
/-- A multibyte first character of `IFS` contributes its full UTF-8
encoding: `Ā` (U+0100) joins with bytes `196, 128`, not its low byte `0`. -/
theorem starSeparator_multibyte (env : Env) (h : Env.lookup env "IFS" = some "Ā") :
    starSeparator env = [196, 128] := by
  simp [starSeparator, h]; rw [byteArray_toList_eq_data_toList]; rfl

/-- A three-byte first character of `IFS` contributes all three UTF-8
bytes: `€` (U+20AC) joins with bytes `226, 130, 172`. -/
theorem starSeparator_three_byte (env : Env) (h : Env.lookup env "IFS" = some "€") :
    starSeparator env = [226, 130, 172] := by
  simp [starSeparator, h]; rw [byteArray_toList_eq_data_toList]; rfl

/-- A `*` expansion keeps a multibyte `IFS` separator whole between the matching names. -/
theorem expandNames_star_multibyte_sep :
    expandNames [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ".toUTF8 .star =
      some ("ZZ_A".toUTF8.toList ++ [196, 128] ++ "ZZ_B".toUTF8.toList) := by
  have hmn : matchingNames [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ" =
      ["ZZ_A", "ZZ_B"] := by
    have hdedup : dedupNames (([("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] : Env).map Prod.fst
        |>.filter (hasNamePrefix "ZZ")) = ["ZZ_A", "ZZ_B"] := by decide
    rw [matchingNames, hdedup, List.mergeSort_pair]
    rw [if_pos (show nameLe "ZZ_A" "ZZ_B" = true by
      have hZ : "ZZ_A".toUTF8.toList = [90, 90, 95, 65] := by
        rw [byteArray_toList_eq_data_toList]; decide
      have hB : "ZZ_B".toUTF8.toList = [90, 90, 95, 66] := by
        rw [byteArray_toList_eq_data_toList]; decide
      rw [nameLe, hZ, hB]
      rw [byteLe_of_head_eq rfl, byteLe_of_head_eq rfl, byteLe_of_head_eq rfl]
      exact byteLe_of_head_lt (by decide : (65 : Nat) < 66))]
  rw [expandNames, fromUTF8?_toUTF8]; simp [isVarName, hmn]
  rw [show starSeparator [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] = [196, 128] from
    starSeparator_multibyte _ rfl]; rfl

/-- A `${!ZZ*}` word joins the matching names with the UTF-8 bytes of the
first character of `IFS`. -/
theorem staticWord?_names_multibyte_sep :
    staticWord? [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")]
        ⟨⟨0, 0⟩, [.parameter (.names "ZZ".toUTF8 .star)]⟩ =
      some ("ZZ_A".toUTF8.toList ++ [196, 128] ++ "ZZ_B".toUTF8.toList) := by
  have hsingle : expandPart [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")]
      (.parameter (.names "ZZ".toUTF8 .star)) =
      some ("ZZ_A".toUTF8.toList ++ [196, 128] ++ "ZZ_B".toUTF8.toList) := by
    simp only [expandPart, expandNames_star_multibyte_sep]
  rw [staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux]
  rw [show expandPartWords (fun p => expandPart [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] p)
      (fun ps => expandPartsWordsAux (fun p => expandPart [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] p)
        (fun ps => expandParts [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] ps)
        (listMeasure [.parameter (.names "ZZ".toUTF8 .star)]) ps)
      (.parameter (.names "ZZ".toUTF8 .star)) =
      some ["ZZ_A".toUTF8.toList ++ [196, 128] ++ "ZZ_B".toUTF8.toList] from by
    show expandPartWords _ _ _ = _
    unfold expandPartWords
    simp only [hsingle]]
  have hnil : expandPartsWordsAux (fun p => expandPart [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] p)
      (fun ps => expandParts [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] ps)
      (listMeasure [WordPartF.parameter (Expansion.names "ZZ".toUTF8 AllElements.star)]) [] =
      some [[]] := by cases listMeasure [WordPartF.parameter (Expansion.names "ZZ".toUTF8 AllElements.star)] <;> rfl
  rw [hnil]
  simp only [List.isEmpty_cons, Bool.false_or, List.flatMap_singleton, List.map_singleton,
    List.append_nil]
  rfl

