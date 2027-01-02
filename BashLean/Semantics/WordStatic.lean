import BashLean.Semantics.StaticWord

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Static word assembly

The word-level assembly over `expandParts`: `staticWords?`,
`staticWord?`, `staticString?` and `wordHasQuotedPart`, split
from `BashLean.Semantics.StaticWord` at the line cap.
-/

namespace BashLean.Semantics


/-- Expand a word to the list of byte strings it expands to through
the word-list layer, or `none` when any part is dynamic. -/
def staticWords? (env : Env) (w : Word) : Option (List (List UInt8)) :=
  expandPartsWords (fun p => expandPart env p) (fun ps => expandParts env ps) w.parts

/-- Expand a statically determined word to bytes, or `none` when any part
is dynamic or the word expands to zero or several words. Quote removal
is exact: quotes are consumed by the case analysis, backslash escapes
keep the escaped byte, and `literal` payloads are already post-parse.
Brace parts expand through the word-list layer (`expandPartsWords`),
which combines parts by cartesian product; only a single resulting
word is a static word. -/
def staticWord? (env : Env) (w : Word) : Option (List UInt8) :=
  match staticWords? env w with
  | some [bs] => some bs
  | _ => none

/-- The same expansion decoded as a UTF-8 string, or `none` when the word
is dynamic or its expansion is not valid UTF-8. -/
def staticString? (env : Env) (w : Word) : Option String :=
  (staticWord? env w).bind fun bytes => String.fromUTF8? (List.toByteArray bytes)

/-- Whether any part of the word is quoted. An unquoted word whose
expansion is empty yields no field; a quoted word always yields
exactly one field, possibly empty, as in Bash. -/
def wordHasQuotedPart : Word → Bool
  | ⟨_, parts⟩ => parts.any fun p =>
      match p with
      | .doubleQuoted _ | .singleQuoted _ | .ansiCQuoted _ | .localized _ => true
      | _ => false


end BashLean.Semantics
