import BashLean.Semantics.StaticWord

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The character count of a statically determined word, or `none` when the
word is dynamic or its expansion is not valid UTF-8. Characters, not
bytes: the count is `String.length` of the decoded expansion, so
`staticLength?` is the word-level form of the `${#NAME}` length, which
is defined only on a named variable. -/
def staticLength? (env : Env) (w : Word) : Option Nat :=
  (staticString? env w).map String.length

/-- Whether any part of the word is quoted. An unquoted word whose
expansion is empty yields no field; a quoted word always yields
exactly one field, possibly empty, as in Bash. -/
def wordHasQuotedPart : Word → Bool
  | ⟨_, parts⟩ => parts.any fun p =>
      match p with
      | .doubleQuoted _ | .singleQuoted _ | .ansiCQuoted _ | .localized _ => true
      | _ => false

end BashLean.Semantics
