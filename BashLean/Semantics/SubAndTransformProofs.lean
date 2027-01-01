import BashLean.Semantics.StaticWord
import BashLean.OS.Env

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Substring and `@`-transform expansion theorems

The `expandSubstring` / `expandTransform` lemmas over the
environment lookup in `BashLean.Semantics.StaticWord`, kept here
so that module stays under the line cap.
-/

namespace BashLean.Semantics

/-- An unset variable expands to empty under a substring with a
nonempty offset. -/
theorem expandSubstring_unset {env : Env} {n : String}
    {offset : List WordPart} {length : Option (List WordPart)}
    (h : Env.lookup env n = none) (ho : offset.isEmpty = false) :
    expandSubstring env (.variable n.toUTF8 none) offset length = some [] := by
  simp [expandSubstring, lookupVar, varName?, fromUTF8?_toByteArray, h, ho]

/-- An unset variable expands to empty under each supported
transform. -/
theorem expandTransform_unset {env : Env} {n : String} {op : Transform}
    (h : Env.lookup env n = none)
    (hop : op = .upper ∨ op = .lower ∨ op = .upperFirst ∨ op = .quoted) :
    expandTransform env (.variable n.toUTF8 none) op = some [] := by
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp [expandTransform, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set variable with an empty part list offset rejects the
substring, as Bash reports a bad substitution there. -/
theorem expandSubstring_emptyOffset_none {env : Env} {p : Parameter (List WordPart)}
    {length : Option (List WordPart)} :
    expandSubstring env p [] length = none := by
  simp [expandSubstring]

/-- The literal `0` parses as zero at any saturation cap. -/
theorem parseBound_zero (cap : Nat) : parseBound cap "0".toUTF8.toList = some 0 := by
  have h1 : "0".toUTF8.toList = [48] := by decide +kernel
  rw [h1]
  have h2 : trimBlanks [48] = [48] := by
    unfold trimBlanks dropBlanks dropTrailingBlanks
    rfl
  rw [parseBound, h2]
  simp [digitVal?, allDigits, digitsToNatSat]

/-- A set variable expands to its whole value under `${NAME:0}`. -/
theorem expandSubstring_zero {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandSubstring env (.variable n.toUTF8 none) [.literal "0".toUTF8] none =
      some v.toUTF8.toList := by
  have hpb : parseBound (charLen v.toUTF8.toList + 1) "0".toUTF8.toList = some 0 :=
    parseBound_zero _
  have hparts : expandParts env [.literal "0".toUTF8] = some "0".toUTF8.toList := by
    simp [expandParts, expandPart]
  have h1 : expandSubstring env (.variable n.toUTF8 none) [.literal "0".toUTF8] none =
      substringBytes v.toUTF8.toList (some 0) none := by
    simp only [expandSubstring, lookupVar, varName?, fromUTF8?_toUTF8, h, hparts, hpb,
      List.isEmpty_cons, Bool.false_eq_true, reduceIte]
  rw [h1]
  show substringBytes _ (some 0) none = some _
  unfold substringBytes
  show (if (0 : Int) < 0 ∨ ↑(charLen v.toUTF8.toList) < (0 : Int) then some []
    else some (dropChars (0 : Int).toNat v.toUTF8.toList)) = some v.toUTF8.toList
  have : ¬ ((0 : Int) < 0 ∨ ↑(charLen v.toUTF8.toList) < (0 : Int)) := by simp
  rw [ite_eq_right this]
  simp [dropChars]

/-- A set variable expands to its whole value under `${NAME@U}`. -/
theorem expandTransform_upper {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .upper =
      some (upperChar v.toUTF8.toList) := by
  simp [expandTransform, lookupVar, varName?, fromUTF8?_toByteArray, h, applyUpperAll]

/-- A set variable expands to its whole value under `${NAME@L}`. -/
theorem expandTransform_lower {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .lower =
      some (lowerChar v.toUTF8.toList) := by
  simp [expandTransform, lookupVar, varName?, fromUTF8?_toByteArray, h, applyLowerAll]

/-- A set variable expands to its whole value under `${NAME@Q}`. -/
theorem expandTransform_quoted {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .quoted =
      some (quoteValue v.toUTF8.toList) := by
  simp [expandTransform, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- The other transforms have no pure form in this fragment. -/
theorem expandTransform_other_none {env : Env} {p : Parameter (List WordPart)}
    {op : Transform} (h : op ≠ .upper ∧ op ≠ .lower ∧ op ≠ .upperFirst ∧ op ≠ .quoted) :
    expandTransform env p op = none := by
  cases op <;> simp_all [expandTransform]

/-- `dropChars` of zero is the identity. -/
theorem dropChars_zero (bs : List UInt8) : dropChars 0 bs = bs := rfl

/-- `takeChars` of zero is empty. -/
theorem takeChars_zero (bs : List UInt8) : takeChars 0 bs = [] := rfl

end BashLean.Semantics
