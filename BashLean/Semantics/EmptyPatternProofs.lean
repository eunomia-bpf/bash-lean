import BashLean.Semantics.StaticWord
import BashLean.Semantics.EmptyPattern
import BashLean.Semantics.ByteList

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Empty pattern proofs

Kernel proofs that an empty pattern is the identity for removal and
for unanchored replacement, and that the anchored replacement modes
insert the replacement at the start or the end of the value, while
an empty case-conversion pattern is the same as no pattern, unless
it can have quotes.
-/

namespace BashLean.Semantics

/-- `emptyReplaceMode` with `.first` leaves the value unchanged. -/
theorem emptyReplaceMode_first (repl value : List UInt8) :
    emptyReplaceMode .first repl value = value := rfl

/-- `emptyReplaceMode` with `.all` leaves the value unchanged. -/
theorem emptyReplaceMode_all (repl value : List UInt8) :
    emptyReplaceMode .all repl value = value := rfl

/-- `emptyReplaceMode` with `.anchored .start` prepends the
replacement. -/
theorem emptyReplaceMode_anchored_start (repl value : List UInt8) :
    emptyReplaceMode (.anchored .start) repl value = repl ++ value := rfl

/-- `emptyReplaceMode` with `.anchored .finish` appends the
replacement. -/
theorem emptyReplaceMode_anchored_finish (repl value : List UInt8) :
    emptyReplaceMode (.anchored .finish) repl value = value ++ repl := rfl

/-- An empty literal pattern removes nothing: the value is returned
unchanged. -/
theorem expandRemove_empty {env : Env} {n v : String} (side : Side)
    (longest : Bool) (hv : Env.lookup env n = some v) :
    expandRemove env (.variable n.toUTF8 none) side longest [] =
      some v.toByteArray.toList := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, hv, expandParts, emptyPatternPartsOk]

/-- An unanchored replacement with an empty literal pattern leaves
the value unchanged, with or without a replacement. -/
theorem expandReplace_empty_first {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) (repl : Option (List WordPart))
    (h : repl = some [] ∨ repl = none) :
    expandReplace env (.variable n.toUTF8 none) .first [] repl =
      some v.toByteArray.toList := by
  rcases h with rfl | rfl <;>
    simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, hv, expandParts, emptyPatternPartsOk,
      emptyReplaceMode, expandPart, replacementBytesOk, literalBytesOk, literalPartsOk]

/-- An anchored-start replacement with an empty literal pattern
inserts the replacement at the start of the value. -/
theorem expandReplace_empty_anchored_start {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandReplace env (.variable n.toUTF8 none) (.anchored .start) []
      (some [.literal "X".toUTF8]) =
      some ("X" ++ v).toByteArray.toList := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, hv, expandParts, emptyPatternPartsOk,
    emptyReplaceMode, String.toByteArray_append, expandPart, replacementBytesOk, literalBytesOk,
    literalPartsOk]
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList,
    ByteArray.toList_data_append]
  constructor
  · refine ⟨rfl, by decide⟩
  · rfl

/-- An anchored-finish replacement with an empty literal pattern
inserts the replacement at the end of the value. -/
theorem expandReplace_empty_anchored_finish {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandReplace env (.variable n.toUTF8 none) (.anchored .finish) []
      (some [.literal "X".toUTF8]) =
      some (v ++ "X").toByteArray.toList := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, hv, expandParts, emptyPatternPartsOk,
    emptyReplaceMode, String.toByteArray_append, expandPart, replacementBytesOk, literalBytesOk,
    literalPartsOk]
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList,
    ByteArray.toList_data_append]
  constructor
  · refine ⟨rfl, by decide⟩
  · rfl

/-- A quoted empty pattern piece still rejects: `""` keeps its
quote bytes in the pattern in Bash. -/
theorem expandRemove_empty_quoted_none {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandRemove env (.variable n.toUTF8 none) .start false
      [.doubleQuoted []] = none := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, hv, expandParts, expandPart,
    emptyPatternPartsOk, literalBytesOk, literalPartsOk, quotedPartsOk, whenQuotedOk]

/-- A case conversion with an empty pattern is the conversion without a pattern. -/
theorem expandChangeCase_empty (env : Env) (p : Parameter (List WordPart)) (upper all : Bool) :
    expandChangeCase env p upper all (some []) = expandChangeCase env p upper all none := by
  simp [expandChangeCase, compilePattern, emptyCasePartsOk]

/-- A toggle with an empty pattern is the toggle without a pattern. -/
theorem expandToggleCase_empty (env : Env) (p : Parameter (List WordPart)) (all : Bool) :
    expandToggleCase env p all (some []) = expandToggleCase env p all none := by
  simp [expandToggleCase, compilePattern, emptyCasePartsOk]

/-- The same for a pattern `$E`, as the parser gives it, if `E` is empty. -/
theorem expandChangeCase_empty_variable {env : Env} {n : String} (hn : Env.lookup env n = some "")
    (p : Parameter (List WordPart)) (upper all : Bool) :
    expandChangeCase env p upper all (some [.parameter (.bare (.variable n.toUTF8 none))]) =
      expandChangeCase env p upper all none := by
  have h : compilePattern env [.parameter (.bare (.variable n.toUTF8 none))] = some [] := by
    simp [compilePattern, expandParam, fromUTF8?_toByteArray, hn, compileBytes,
      compileBytesFuel]
  simp only [expandChangeCase, h]
  simp [emptyCasePartsOk]

/-- An empty pattern that can have quotes, such as `${E:-""}`, rejects. -/
theorem expandChangeCase_empty_maybe_quoted {env : Env} {n v : String} {parts : List WordPart}
    (hv : Env.lookup env n = some v) (upper all : Bool)
    (h : compilePattern env parts = some []) (hq : emptyCasePartsOk parts = false) :
    expandChangeCase env (.variable n.toUTF8 none) upper all (some parts) = none := by
  simp [expandChangeCase, lookupVar, varName?, fromUTF8?_toByteArray, hv, h, hq]

/-- A quoted empty case pattern piece still rejects. -/
theorem expandChangeCase_empty_quoted_none {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandChangeCase env (.variable n.toUTF8 none) true true
      (some [.doubleQuoted []]) = none := by
  simp [expandChangeCase, lookupVar, varName?, fromUTF8?_toByteArray, hv,
    compilePattern, emptyCasePartsOk, expandParts, expandPart, caseSupported]

end BashLean.Semantics
