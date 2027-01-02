import BashLean.Semantics.StaticWord
import BashLean.Semantics.NameLists
import BashLean.Semantics.StaticWordQuery
import BashLean.Semantics.StaticWordProofs
import BashLean.OS.Env

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Empty-pattern expansion proofs

Proofs for the empty-pattern branches of `expandRemove` and
`expandReplace` in `BashLean.Semantics.StaticWord`: an empty pattern
built only from unquoted parts is the identity for removal and
unanchored replacement, inserts a literal replacement at the start
or end for anchored replacement, and a quoted or escaped piece keeps
rejecting. Kept in their own module so `StaticWordProofs` stays
under the 800-line cap.
-/

namespace BashLean.Semantics

/-- An empty pattern built only from unquoted parts is the identity
for removal: the empty string matches at the start of the value and
removing it changes nothing. -/
theorem expandRemove_empty_identity {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternOk pattern = true) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern =
      some v.toUTF8.toList := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok]

/-- An empty pattern built only from unquoted parts is the identity
for unanchored replacement, with or without a replacement. -/
theorem expandReplace_empty_unanchored_identity {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart}
    {replacement : Option (List WordPart)}
    (hmode : mode = .first ∨ mode = .all)
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternOk pattern = true) :
    expandReplace env (.variable n.toUTF8 none) mode pattern replacement =
      some v.toUTF8.toList := by
  have hempty : ([] : List UInt8).isEmpty = true := rfl
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok, hempty]
  cases hmode with
  | inl h => subst h; rfl
  | inr h => subst h; rfl

/-- An anchored empty pattern with no replacement is the identity. -/
theorem expandReplace_empty_anchored_no_repl {env : Env} {n v : String}
    {side : Side} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternOk pattern = true) :
    expandReplace env (.variable n.toUTF8 none) (.anchored side) pattern none =
      some v.toUTF8.toList := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok]
  cases side <;> rfl

/-- An anchored empty pattern inserts a literal replacement at the
start or end of the value. -/
theorem expandReplace_empty_anchored_insert {env : Env} {n v : String}
    {side : Side} {pattern : List WordPart} {replParts : List WordPart} {repl : List UInt8}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternOk pattern = true)
    (hre : expandParts env replParts = some repl)
    (hok2 : replacementBytesOk repl = true)
    (hparts : literalPartsOk replParts = true) :
    expandReplace env (.variable n.toUTF8 none) (.anchored side) pattern
        (some replParts) =
      some (match side with
        | .start => repl ++ v.toUTF8.toList
        | .finish => v.toUTF8.toList ++ repl) := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok,
    hre, hok2, hparts]
  cases side <;> rfl

/-- An empty pattern with a quoted or escaped piece rejects removal:
the piece keeps its quote or backslash byte in Bash, so the pattern
is not empty there. -/
theorem expandRemove_empty_quoted_none {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hbad : emptyPatternOk pattern = false) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern = none := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hbad]
end BashLean.Semantics
