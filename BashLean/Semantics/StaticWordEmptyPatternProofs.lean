import BashLean.Semantics.StaticWord
import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Empty-pattern expansion proofs

Proofs for the empty-pattern fragment of `BashLean.Semantics.StaticWord`:
an empty pattern is the identity for removal, unanchored replacement and
case conversion, and inserts the replacement at the start or end for
the anchored replacement modes, matching GNU Bash 5.2. Quoted empty
pieces keep their quote bytes in the pattern and stay rejected.
-/

namespace BashLean.Semantics

/-- An empty pattern is the identity for removal: a plain literal or
continuation operand that expands to empty leaves the value
unchanged, since `removePrefix` / `removeSuffix` of `[]` do. -/
theorem expandRemove_empty_literal {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternOk env pattern = true) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern =
      some v.toUTF8.toList := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok]

/-- An empty pattern is the identity for unanchored replacement: the
replacement is never used, for `${NAME/pat/repl}` and
`${NAME//pat/repl}`. -/
theorem expandReplace_empty_unanchored {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart} {replacement : Option (List WordPart)}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternOk env pattern = true)
    (hmode : mode = .first ∨ mode = .all) :
    expandReplace env (.variable n.toUTF8 none) mode pattern replacement =
      some v.toUTF8.toList := by
  rcases hmode with rfl | rfl <;>
    simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok]

/-- An empty anchored pattern with no replacement is the identity
for `${NAME/#pat}` and `${NAME/%pat}`. -/
theorem expandReplace_empty_anchored_none {env : Env} {n v : String}
    {side : Side} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternOk env pattern = true) :
    expandReplace env (.variable n.toUTF8 none) (.anchored side) pattern none =
      some v.toUTF8.toList := by
  cases side <;> simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok]

/-- An empty anchored replacement inserts the replacement at the
start for `${NAME/#pat/repl}`. -/
theorem expandReplace_empty_anchored_start {env : Env} {n v : String}
    {pattern replParts : List WordPart} {repl : List UInt8}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternOk env pattern = true)
    (hr : expandParts env replParts = some repl)
    (hok2 : replacementBytesOk repl = true ∧ literalPartsOk replParts = true) :
    expandReplace env (.variable n.toUTF8 none) (.anchored .start) pattern
        (some replParts) = some (repl ++ v.toUTF8.toList) := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok,
    hr, hok2.1, hok2.2]

/-- An empty anchored replacement inserts the replacement at the
end for `${NAME/%pat/repl}`. -/
theorem expandReplace_empty_anchored_finish {env : Env} {n v : String}
    {pattern replParts : List WordPart} {repl : List UInt8}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some [])
    (hok : emptyPatternOk env pattern = true)
    (hr : expandParts env replParts = some repl)
    (hok2 : replacementBytesOk repl = true ∧ literalPartsOk replParts = true) :
    expandReplace env (.variable n.toUTF8 none) (.anchored .finish) pattern
        (some replParts) = some (v.toUTF8.toList ++ repl) := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hok,
    hr, hok2.1, hok2.2]

/-- A quoted empty piece is rejected as an empty removal pattern:
the quote bytes stay in the pattern in Bash. -/
theorem expandRemove_empty_quoted_none {env : Env} {n v : String}
    {side : Side} {longest : Bool}
    (h : Env.lookup env n = some v) :
    expandRemove env (.variable n.toUTF8 none) side longest [.singleQuoted ByteArray.empty] = none := by
  have hok : emptyPatternOk env [.singleQuoted ByteArray.empty] = false := by
    simp [emptyPatternOk, emptyPatternPartsOk]
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h,
    expandParts, expandPart, hok]

/-- A quoted empty piece is rejected as an empty replacement pattern. -/
theorem expandReplace_empty_quoted_none {env : Env} {n v : String}
    {mode : ReplaceMode} {replacement : Option (List WordPart)}
    (h : Env.lookup env n = some v) :
    expandReplace env (.variable n.toUTF8 none) mode [.singleQuoted ByteArray.empty] replacement = none := by
  have hbs : expandParts env [.singleQuoted ByteArray.empty] = some [] := by
    simp [expandParts, expandPart]
  have hok : emptyPatternOk env [.singleQuoted ByteArray.empty] = false := by
    simp [emptyPatternOk, emptyPatternPartsOk]
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hbs, hok]

/-- An empty pattern from an empty variable is the identity for
removal. -/
theorem expandRemove_empty_var {env : Env} {n v : String}
    {side : Side} {longest : Bool}
    (h : Env.lookup env n = some v)
    (he : Env.lookup env "E" = some "") :
    expandRemove env (.variable n.toUTF8 none) side longest
        [.parameter (.bare (.variable "E".toUTF8 none))] =
      some v.toUTF8.toList := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h,
    expandParts, expandPart, expandParam, he, emptyPatternOk,
    emptyPatternPartsOk, emptyPatternBytesOk, literalBytesOk]

end BashLean.Semantics
