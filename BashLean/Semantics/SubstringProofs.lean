import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Substring length gating

Proofs that `expandSubstring` reads the length only when the start
is inside the value, matching Bash's short-circuit for a start
before the value or strictly past its end.
-/

namespace BashLean.Semantics

/-- Substring with an out-of-range start expands to empty without
reading the length: its parts may be dynamic or invalid. -/
theorem expandIndirect_substring_some_out_of_range {env : Env} {n target v : String}
    {offset lenParts : List WordPart} {obs : List UInt8} {off : Int}
    (h : Env.lookup env n = some target) (hname : isVarName target = true)
    (hv : Env.lookup env target = some v)
    (hbo : boundsOk offset (some lenParts) = true)
    (ho : expandParts env offset = some obs) (hio : intBound? obs = some off)
    (hrange : substringStartInRange off v = false) :
    expandIndirect env (.variable n.toUTF8 none) (.substring offset (some lenParts)) =
      some [] := by
  simp [expandIndirect, resolveIndirect, expandSubstring, lookupVar, varName?,
    fromUTF8?_toByteArray, h, hname, hv, hbo, ho, hio, hrange]

/-- A plain named scalar length `${#NAME}` expands to the decimal
character count of the named value. -/
theorem expandParts_length {env : Env} {name : ByteArray} {n m : String}
    (hn : String.fromUTF8? name = some n) (hm : Env.lookup env n = some m) :
    expandParts env [.parameter (.braced false (.variable name none) .length)] =
      some ((toString m.length).toUTF8.toList) := by
  simp [expandParts, expandPart, expandBraced, varName?, hn, hm]

/-- The decimal rendering of a length is a statically determined
bound reading as that length. -/
theorem intBound?_of_length_two : intBound? ((toString 2).toUTF8.toList) = some 2 := by
  have hdec : String.fromUTF8? ((toString 2).toUTF8.toList.toByteArray) = some "2" := by
    rw [show (toString 2) = "2" from rfl, String.toUTF8_eq_toByteArray,
      fromUTF8?_toByteArray_toList]
  have ht : trimBoundWs (String.ofList "2".toList) = "2" := rfl
  have := intBound?_of_head (bs := (toString 2).toUTF8.toList) (src := "2") (digits := "2")
    (c := '2') (rest := []) hdec (by rfl) (by decide) (by decide) (by decide) ht (by rfl)
    (by decide)
  rw [parseNumber_two_bound] at this
  exact this

/-- A length bound whose expansion is `2` reads as the offset `2`. -/
theorem expandSubstring_length_offset_two {env : Env} {v m : String}
    (hv : Env.lookup env "X" = some v) (hm : Env.lookup env "N" = some m)
    (hm2 : m.length = 2) :
    expandSubstring env (.variable "X".toByteArray none)
        [.parameter (.braced false (.variable "N".toByteArray none) .length)] none =
      substringOf 2 none v := by
  have hp : expandParts env
        [.parameter (.braced false (.variable "N".toByteArray none) .length)] =
      some ((toString 2).toUTF8.toList) := by
    rw [expandParts_length (by decide) hm, hm2]
  have hlk : lookupVar (.variable "X".toByteArray none) env = some (some v) := by
    simp only [lookupVar, varName?, fromUTF8?_toByteArray]
    rw [hv]
  have hbo : boundsOk
      [.parameter (.braced false (.variable "N".toByteArray none) .length)] none = true :=
    boundsOk_length_offset _
  simp only [expandSubstring, hbo, ite_true, hlk, hp, intBound?_of_length_two]

/-- A plain named scalar length in both bounds cuts the value by
the two character counts, when the start is inside the value. -/
theorem expandSubstring_length_both {env : Env} {v m : String}
    (hv : Env.lookup env "X" = some v) (hm : Env.lookup env "N" = some m)
    (hm2 : m.length = 2) (hvlen : 2 ≤ v.length) :
    expandSubstring env (.variable "X".toByteArray none)
        [.parameter (.braced false (.variable "N".toByteArray none) .length)]
        (some [.parameter (.braced false (.variable "N".toByteArray none) .length)]) =
      substringOf 2 (some 2) v := by
  have hp : expandParts env
        [.parameter (.braced false (.variable "N".toByteArray none) .length)] =
      some ((toString 2).toUTF8.toList) := by
    rw [expandParts_length (by decide) hm, hm2]
  have hlk : lookupVar (.variable "X".toByteArray none) env = some (some v) := by
    simp only [lookupVar, varName?, fromUTF8?_toByteArray]
    rw [hv]
  have hbo : boundsOk
      [.parameter (.braced false (.variable "N".toByteArray none) .length)]
      (some [.parameter (.braced false (.variable "N".toByteArray none) .length)]) = true := by
    simp [boundsOk, lengthBoundOk, isLengthPart]
  have hlo : lengthOk
      [.parameter (.braced false (.variable "N".toByteArray none) .length)] = true :=
    lengthOk_length _
  have hrange : substringStartInRange (2 : Int) v = true := by
    unfold substringStartInRange
    rw [decide_eq_true_eq, ite_eq_right (by omega : ¬ ((2 : Int) < 0))]
    omega
  have h2 : intBound? (Nat.repr 2).toByteArray.toList = some 2 := by
    have := intBound?_of_head (bs := (Nat.repr 2 : String).toByteArray.toList) (src := "2")
      (digits := "2") (c := '2') (rest := [])
      (by rw [show (Nat.repr 2 : String) = "2" from rfl]; exact fromUTF8?_toByteArray_toList "2")
      (by rfl)
      (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    rw [parseNumber_two_bound] at this
    exact this
  simp [expandSubstring, hbo, hlk, hp, h2, hrange, hlo]

/-- A subscripted length bound fails closed: no array elements are
modelled, so the offset is rejected before the value is read. -/
theorem expandSubstring_length_subscript_none {env : Env} {i : List WordPart} :
    expandSubstring env (.variable "X".toUTF8 none)
        [.parameter (.braced false (.variable "N".toUTF8 (some (.index i))) .length)] none =
      none := by
  simp [expandSubstring, boundsOk, lengthBoundOk, isLengthPart, boundPartsOk]

/-- A command substitution bound fails closed. -/
theorem expandSubstring_length_command_none {env : Env} :
    expandSubstring env (.variable "X".toUTF8 none)
        [.command .backquote ⟨[], none⟩] none = none := by
  simp [expandSubstring, boundsOk, lengthBoundOk, isLengthPart, boundPartsOk]

end BashLean.Semantics
