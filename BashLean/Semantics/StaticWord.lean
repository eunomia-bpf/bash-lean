import BashLean.Parser.Parser
import BashLean.OS.Env
import BashLean.Semantics.CaseConversion
import BashLean.Semantics.Substring

/-!
# Static word expansion

The statically determined fragment of word expansion: literals, backslash
escapes, single quotes, ANSI-C quoting, continuations, bare `$NAME` /
`${NAME}` / `${#NAME}` lookups, the non-assigning, non-aborting default
operators `${NAME-word}`, `${NAME:-word}`, `${NAME+word}` and
`${NAME:+word}` with recursively expanded operands, and the literal
pattern removal and replacement operators `${NAME#pat}`, `${NAME##pat}`,
`${NAME%pat}`, `${NAME%%pat}`, `${NAME/pat/repl}`, `${NAME//pat/repl}`,
`${NAME/#pat/repl}` and `${NAME/%pat/repl}` whose pattern and replacement
expand statically to byte strings without glob metacharacters, quoting
characters, backslashes or substitution syntax, and the case-conversion
operators `${NAME^pat}`, `${NAME^^pat}`, `${NAME,pat}`, `${NAME,,pat}`,
`${NAME~pat}` and `${NAME~~pat}` (see `BashLean.Semantics.CaseConversion`
for the bytewise maps and single-character glob matcher), and the substring operators `${NAME:offset[:length]}` (see
`BashLean.Semantics.Substring` for the bound parsing and character
slicing), and the indirect operators `${!NAME…}` whose reference
variable's value names the variable the operator applies to (see
`expandIndirect` below), evaluated
against an `Env` (the ordered `environ` list). Every other construct —
command or process substitution, arithmetic, globs, tilde, brace
expansion, the assigning defaults `${NAME=word}` / `${NAME:=word}` and
the aborting `${NAME?word}` / `${NAME:?word}` (both change state or
exit, so no pure expansion exists), positional and special parameters,
subscripts — is rejected with `none` rather than approximated. This is the
boundary at which the redirection and pipeline layer below takes over: a
redirect operand is only acted on when its expansion is statically
determined.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The name of a bare variable parameter, if it is a plain name. -/
def varName? : Parameter (List WordPart) → Option String
  | .variable name none => String.fromUTF8? name
  | _ => none

/-- Expand a statically determined parameter. Only plain named variables
occur; anything else is not statically determined. -/
def expandParam (env : Env) : Parameter (List WordPart) → Option (List UInt8)
  | .variable name none =>
    match String.fromUTF8? name with
    | some n => some (Option.getD ((Env.lookup env n).map (fun s => s.toUTF8.toList)) [])
    | none => none
  | _ => none

/-- Look up a plain named variable: `some (Env.lookup env n)` when the
parameter is a named variable with a decodable name, `none` for every
other parameter shape. -/
def lookupVar (p : Parameter (List WordPart)) (env : Env) : Option (Option String) :=
  match varName? p with
  | some n => some (Env.lookup env n)
  | none => none

mutual
/-- The nonempty pieces of an operand after Bash removes its double quotes. -/
def unquotedPieces : WordPart → List WordPart
  | .doubleQuoted parts => unquotedPiecesList parts
  | .continuation => []
  | .literal b => if b.isEmpty then [] else [.literal b]
  | p => [p]

def unquotedPiecesList : List WordPart → List WordPart
  | [] => []
  | p :: ps => unquotedPieces p ++ unquotedPiecesList ps
end

/-- Does removing double quotes join a `$` or a variable name with the text
after it? In `"${NAME-"$X"b}"`, Bash expands `$Xb`. -/
def joinsExpansion : List WordPart → Bool
  | .parameter (.bare (.variable name index)) :: .literal b :: ps =>
    b.toList.head?.any (fun c => c == 95 || (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) ||
      (97 ≤ c && c ≤ 122)) || joinsExpansion (.literal b :: ps)
  | .literal b :: p :: ps => b.toList.getLast? == some 36 || joinsExpansion (p :: ps)
  | _ :: ps => joinsExpansion ps
  | [] => false

mutual
/-- Is a part inside double quotes or a heredoc body expanded by the same rules
as outside? In `"${NAME-word}"`, Bash keeps single quotes in the operand, and
keeps a backslash unless it precedes `$`, `` ` ``, `"`, `\\` or `}`. The parts
do not record which quotes to keep, so such operands are rejected, even when the
operand is not selected. Tildes are not expanded there. -/
def quotedPartOk : WordPart → Bool
  | .escaped b => "$`\"\\}".toUTF8.toList.contains b
  | .singleQuoted _ | .ansiCQuoted _ | .localized _ | .tilde _ => false
  | .doubleQuoted parts => quotedPartsOk parts
  | .parameter (.braced _ _ (.defaulting _ _ operand)) =>
    quotedPartsOk operand && !joinsExpansion (unquotedPiecesList operand)
  | _ => true

def quotedPartsOk : List WordPart → Bool
  | [] => true
  | p :: ps => quotedPartOk p && quotedPartsOk ps
end

/-- Expand parts inside double quotes or a heredoc body. -/
def whenQuotedOk (parts : List WordPart) (bytes : Option (List UInt8)) :
    Option (List UInt8) :=
  if quotedPartsOk parts then bytes else none

/-- A literal pattern's match at the head of the value. -/
def hasPrefix (pat value : List UInt8) : Bool :=
  match pat, value with
  | [], _ => true
  | _ :: _, [] => false
  | b :: ps, c :: cs => b == c && hasPrefix ps cs

/-- Remove a literal pattern as a prefix of `value`. A literal pattern matches
only itself, so `${NAME#pat}` and `${NAME##pat}` both remove it once. -/
def removePrefix (pat value : List UInt8) : List UInt8 :=
  if hasPrefix pat value then value.drop pat.length else value

/-- Remove a literal pattern as a suffix of `value`, once, for both
`${NAME%pat}` and `${NAME%%pat}`. -/
def removeSuffix (pat value : List UInt8) : List UInt8 :=
  if hasPrefix pat.reverse value.reverse then value.take (value.length - pat.length) else value

/-- Replace the first occurrence of a literal pattern in `value` with
`repl`; the value is unchanged when the pattern does not occur. -/
def replaceFirst (pat repl : List UInt8) : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if hasPrefix pat (b :: bs) then repl ++ bs.drop (pat.length - 1)
               else b :: replaceFirst pat repl bs

/-- Replace every non-overlapping occurrence of a literal pattern in
`value` with `repl`, scanning left to right. An empty pattern leaves the
value unchanged. -/
def replaceAll : List UInt8 → List UInt8 → List UInt8 → List UInt8
  | [], _, value => value
  | _ :: _, _, [] => []
  | pat@(_ :: _), repl, b :: bs =>
    if hasPrefix pat (b :: bs) then repl ++ replaceAll pat repl (bs.drop (pat.length - 1))
    else b :: replaceAll pat repl bs
termination_by _ _ value => value.length
decreasing_by
  · rw [List.length_drop]
    simp only [List.length_cons]
    omega
  · simp only [List.length_cons]
    omega

/-- Replace a literal pattern according to the mode: the first occurrence,
every occurrence, or the occurrence anchored at the start or end. -/
def replaceMode : ReplaceMode → List UInt8 → List UInt8 → List UInt8 → List UInt8
  | .first, pat, repl, value => replaceFirst pat repl value
  | .all, pat, repl, value => replaceAll pat repl value
  | .anchored .start, pat, repl, value =>
    if hasPrefix pat value then repl ++ value.drop pat.length else value
  | .anchored .finish, pat, repl, value =>
    if pat.length ≤ value.length && hasPrefix pat (value.drop (value.length - pat.length))
    then value.take (value.length - pat.length) ++ repl else value

mutual
/-- Expand one statically determined word part. Dynamic parts return
`none`. -/
def expandPart (env : Env) : WordPart → Option (List UInt8)
  | .literal b => some b.toList
  | .escaped b => some [b]
  | .continuation => some []
  | .singleQuoted b => some b.toList
  | .ansiCQuoted spelling =>
    match decodeAnsiC spelling with
    | .ok b => some b.toList
    | .error _ => none
  | .doubleQuoted parts => whenQuotedOk parts (expandParts env parts)
  | .localized parts => whenQuotedOk parts (expandParts env parts)
  | .parameter (.bare p) => expandParam env p
  | .parameter (.braced indirect p op) => expandBraced env indirect p op
  | _ => none
termination_by p => sizeOf p

/-- Expand a sequence of statically determined word parts, in order. -/
def expandParts (env : Env) : List WordPart → Option (List UInt8)
  | [] => some []
  | p :: ps =>
    match expandPart env p with
    | none => none
    | some v =>
      match expandParts env ps with
      | none => none
      | some rest => some (v ++ rest)
termination_by ps => sizeOf ps

/-- Expand a defaulting parameter `${NAME…word}`. Without a colon, only an
unset variable triggers the default or suppresses the alternate; with a
colon, an empty value triggers or suppresses as well. The operand is
expanded recursively and only when it is selected, so an unselected
operand containing dynamic parts does not reject the word. The assigning
operators `=` / `:=` mutate the environment and the error operators `?` /
`:?` abort the shell, so neither has a pure expansion and both return
`none`. -/
def expandDefaulting : Env → Parameter (List WordPart) → DefaultOp → Bool →
    List WordPart → Option (List UInt8)
  | env, p, op, testNull, operand =>
    match lookupVar p env with
    | none => none
    | some val =>
      match op with
      | .useDefault =>
        match val with
        | some v => if testNull && v.isEmpty then expandParts env operand
                    else some v.toUTF8.toList
        | none => expandParts env operand
      | .useAlternate =>
        match val with
        | some v => if testNull && v.isEmpty then some []
                    else expandParts env operand
        | none => some []
      | .assignDefault | .errorIfUnset => none
termination_by _ _ _ _ operand => sizeOf operand + 1

/-- Whether a pattern or replacement byte string is a plain literal: no
glob metacharacters, quoting characters, backslashes or substitution
syntax. Any other byte stays legal in the pattern language but would need
matching against a glob or against quoting rules this fragment does not
model, so it is rejected. -/
def literalBytesOk : List UInt8 → Bool
  | [] => true
  | b :: bs => !([42, 63, 91, 93, 92, 39, 34, 36, 96].contains b) && literalBytesOk bs

/-- Whether a replacement is a plain literal. Bash 5.2 replaces an unquoted `&`
with the matched text, so `&` is rejected too. -/
def replacementBytesOk (bs : List UInt8) : Bool :=
  literalBytesOk bs && !bs.contains 38

/-- Whether a pattern or replacement operand is built only from unquoted
literals and continuations: a quoted or escaped piece expands to the same
bytes as the plain literal, but Bash keeps the quote or backslash in the
pattern and matches that byte, so such operands are rejected rather than
matched literally. -/
def literalPartsOk : List WordPart → Bool
  | [] => true
  | .literal _ :: ps => literalPartsOk ps
  | .continuation :: ps => literalPartsOk ps
  | _ :: _ => false

/-- Expand pattern removal `${NAME#pat}` / `${NAME##pat}` / `${NAME%pat}` /
`${NAME%%pat}` for a named variable. -/
def expandRemove : Env → Parameter (List WordPart) → Side → Bool → List WordPart →
    Option (List UInt8)
  | env, p, side, _, pattern =>
    match lookupVar p env with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match expandParts env pattern with
        | some bs => if !bs.isEmpty && literalBytesOk bs && literalPartsOk pattern
                     then some (match side with
                      | .start => removePrefix bs v.toUTF8.toList
                      | .finish => removeSuffix bs v.toUTF8.toList)
                     else none
        | none => none
termination_by _ _ _ _ pattern => sizeOf pattern + 1

/-- Expand replacement `${NAME/pat/repl}`, `${NAME//pat/repl}`,
`${NAME/#pat/repl}` and `${NAME/%pat/repl}` for a named variable. An
absent replacement deletes the matched bytes. -/
def expandReplace : Env → Parameter (List WordPart) → ReplaceMode → List WordPart →
    Option (List WordPart) → Option (List UInt8)
  | env, p, mode, pattern, replacement =>
    match lookupVar p env with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match expandParts env pattern with
        | some pat => if !pat.isEmpty && literalBytesOk pat && literalPartsOk pattern
                      then match replacement with
                      | none => some (replaceMode mode pat [] v.toUTF8.toList)
                      | some replParts =>
                        match expandParts env replParts with
                        | some repl => if replacementBytesOk repl && literalPartsOk replParts
                                       then some (replaceMode mode pat repl v.toUTF8.toList)
                                       else none
                        | none => none
                      else none
        | none => none
termination_by _ _ _ pattern replacement => sizeOf pattern + sizeOf replacement + 1

/-- Compile a case-conversion pattern operand into glob tokens.
Literals, continuations, escapes and quoted pieces are literal bytes;
`star`, `question` and `bracket` parts are glob operators. An
unquoted expansion expands first and its bytes are then read as glob
syntax again, as Bash re-parses the expanded pattern; a quoted
expansion expands first and is literal bytes. Any other part — a
command substitution, arithmetic, tilde, brace or extglob — is
dynamic and rejects the pattern. -/
def compilePattern (env : Env) : List WordPart → Option (List GlobTok)
  | [] => some []
  | .literal b :: ps =>
    match compilePattern env ps with
    | none => none
    | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .escaped b :: ps =>
    match compilePattern env ps with
    | none => none
    | some rest => some (.lit b :: rest)
  | .continuation :: ps => compilePattern env ps
  | .singleQuoted b :: ps =>
    match compilePattern env ps with
    | none => none
    | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .ansiCQuoted spelling :: ps =>
    match decodeAnsiC spelling with
    | .error _ => none
    | .ok b =>
      match compilePattern env ps with
      | none => none
      | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .doubleQuoted parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compilePattern env ps with
      | none => none
      | some rest => some (bs.map GlobTok.lit ++ rest)
  | .localized parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compilePattern env ps with
      | none => none
      | some rest => some (bs.map GlobTok.lit ++ rest)
  | .parameter (.bare p) :: ps =>
    match expandParam env p with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks =>
        match compilePattern env ps with
        | none => none
        | some rest => some (toks ++ rest)
  | .parameter (.braced false p op) :: ps =>
    match expandBraced env false p op with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks =>
        match compilePattern env ps with
        | none => none
        | some rest => some (toks ++ rest)
  | .star :: ps =>
    match compilePattern env ps with
    | none => none
    | some rest => some (.all :: rest)
  | .question :: ps =>
    match compilePattern env ps with
    | none => none
    | some rest => some (.any :: rest)
  | .bracket parts :: ps =>
    match compilePattern env ps with
    | none => none
    | some rest => (bracketTok parts).map (· :: rest)
  | _ :: _ => none
termination_by ps => sizeOf ps

/-- Expand `${NAME^pat}` / `${NAME^^pat}` / `${NAME,pat}` /
`${NAME,,pat}` for a named variable. Values and patterns outside
`caseSupported`, including an empty pattern, reject the word. -/
def expandChangeCase : Env → Parameter (List WordPart) → Bool → Bool →
    Option (List WordPart) → Option (List UInt8)
  | env, p, upper, all, pattern =>
    match lookupVar p env with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match pattern with
        | none => if caseSupported none v.toUTF8.toList
                  then some (applyCase upper all none v.toUTF8.toList) else none
        | some patParts =>
          match compilePattern env patParts with
          | some toks => if caseSupported (some toks) v.toUTF8.toList
                         then some (applyCase upper all (some toks) v.toUTF8.toList) else none
          | none => none
termination_by _ _ _ _ pattern => sizeOf pattern + 1

/-- Expand `${NAME~pat}` / `${NAME~~pat}` for a named variable,
toggling the case of matching characters. -/
def expandToggleCase : Env → Parameter (List WordPart) → Bool →
    Option (List WordPart) → Option (List UInt8)
  | env, p, all, pattern =>
    match lookupVar p env with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match pattern with
        | none => if caseSupported none v.toUTF8.toList
                  then some (toggleApply all none v.toUTF8.toList) else none
        | some patParts =>
          match compilePattern env patParts with
          | some toks => if caseSupported (some toks) v.toUTF8.toList
                         then some (toggleApply all (some toks) v.toUTF8.toList) else none
          | none => none
termination_by _ _ _ pattern => sizeOf pattern + 1

/-- Expand a statically determined braced parameter without indirection:
the plain value form `${NAME}`, the length form `${#NAME}`, the
non-assigning, non-aborting default forms handled by `expandDefaulting`,
the literal pattern removal and replacement forms handled by
`expandRemove` and `expandReplace`, the case-conversion forms handled by
`expandChangeCase` and `expandToggleCase`, and the substring forms
handled by `expandSubstring`. The `.transform` form stays rejected: no
transform has landed for plain variables yet. -/
def expandBracedDirect : Env → Parameter (List WordPart) → ParamOp (List WordPart) →
    Option (List UInt8)
  | env, p, .value => expandParam env p
  | env, p, .length =>
    match varName? p with
    | some n => some ((toString (Option.getD ((Env.lookup env n).map String.length) 0)).toUTF8.toList)
    | none => none
  | env, p, .defaulting op testNull operand => expandDefaulting env p op testNull operand
  | env, p, .remove side longest pattern => expandRemove env p side longest pattern
  | env, p, .replace mode pattern replacement =>
    expandReplace env p mode pattern replacement
  | env, p, .changeCase upper all pattern => expandChangeCase env p upper all pattern
  | env, p, .toggleCase all pattern => expandToggleCase env p all pattern
  | env, p, .substring offset length => expandSubstring env p offset length
  | _, _, _ => none
termination_by _ _ op => sizeOf op + 1

/-- Expand a statically determined braced parameter. The indirect form
`${!NAME…}` resolves through `expandIndirect`. -/
def expandBraced : Env → Bool → Parameter (List WordPart) → ParamOp (List WordPart) →
    Option (List UInt8)
  | env, true, p, op => expandIndirect env p op
  | env, false, p, op => expandBracedDirect env p op
termination_by _ _ p op => sizeOf op + sizeOf p + 2
decreasing_by
  · have hpos : 0 < sizeOf p := by cases p <;> simp <;> omega
    omega
  · have hpos : 0 < sizeOf p := by cases p <;> simp <;> omega
    omega

/-- Expand `${NAME:offset[:length]}` for a named variable. The bounds
expand recursively and must read as statically determined integers
(`intBound?`); the value is then taken character-wise, a negative offset
counts from the end, and a negative length drops that many characters
from the end of the value. A start before the value, or an end before
the start, rejects the word, matching Bash's error; an absent length
runs to the end. An unset variable expands to empty. -/
def expandSubstring : Env → Parameter (List WordPart) → List WordPart →
    Option (List WordPart) → Option (List UInt8)
  | env, p, offset, length =>
    match lookupVar p env with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match expandParts env offset with
        | none => none
        | some obs =>
          match intBound? obs with
          | none => none
          | some off =>
            match length with
            | none => substringOf off none v
            | some lenParts =>
              match expandParts env lenParts with
              | none => none
              | some lbs =>
                match intBound? lbs with
                | none => none
                | some len => substringOf off (some len) v
termination_by _ _ offset length => sizeOf offset + sizeOf length + 1

/-- Is `s` a name Bash accepts as a plain variable name: nonempty, a
letter or underscore first, then letters, digits or underscores? -/
def isVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || c == '_') && cs.all (fun c =>
      c.isAlpha || c.isDigit || c == '_')

/-- The parameter `${!NAME}` resolves to when `NAME` is set: the plain
variable named by its value. Any other shape — a positional or special
reference, a subscripted reference, an unset reference, or a value that
is not a plain variable name — fails closed with `none`, matching
Bash's invalid-indirect-expansion error. -/
def resolveIndirect : Env → Parameter (List WordPart) → Option (Parameter (List WordPart))
  | env, .variable name none =>
    match String.fromUTF8? name with
    | some n =>
      match Env.lookup env n with
      | some v => if isVarName v then some (.variable v.toUTF8 none) else none
      | none => none
    | none => none
  | _, _ => none

/-- Expand an indirect braced parameter `${!NAME…}`. The reference
variable's value names the variable the operator applies to, one level
only; the operator is then expanded exactly as for that variable, so
`${!REF#pat}`, `${!REF:-word}`, `${!REF:off:len}` and friends reuse the
plain-variable expanders. Subscripted references name array elements,
which `Env` does not model, and fail closed. -/
def expandIndirect : Env → Parameter (List WordPart) → ParamOp (List WordPart) →
    Option (List UInt8)
  | env, p, op =>
    match resolveIndirect env p with
    | some target => expandBracedDirect env target op
    | none => none
termination_by _ _ op => sizeOf op + 2
end

/-- Expand a statically determined word to bytes, or `none` when any part
is dynamic. Quote removal is exact: quotes are consumed by the case
analysis, backslash escapes keep the escaped byte, and `literal` payloads
are already post-parse. -/
def staticWord? (env : Env) (w : Word) : Option (List UInt8) :=
  expandParts env w.parts

/-- The same expansion decoded as a UTF-8 string, or `none` when the word
is dynamic or its expansion is not valid UTF-8. -/
def staticString? (env : Env) (w : Word) : Option String :=
  (staticWord? env w).bind fun bytes => String.fromUTF8? (List.toByteArray bytes)

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toUTF8 (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

theorem fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n :=
  fromUTF8?_toUTF8 n

theorem expandParts_nil (env : Env) : expandParts env [] = some [] := by
  simp only [expandParts]

theorem expandParts_cons {env : Env} {p : WordPart} {rest : List WordPart}
    {v : List UInt8} {r : List UInt8}
    (hp : expandPart env p = some v) (hr : expandParts env rest = some r) :
    expandParts env (p :: rest) = some (v ++ r) := by
  simp only [expandParts, hp, hr]

theorem staticWord?_cons {env : Env} {p : WordPart} {rest : List WordPart}
    {v : List UInt8} {r : List UInt8}
    (hp : expandPart env p = some v) (hr : expandParts env rest = some r) :
    staticWord? env ⟨⟨0, 0⟩, p :: rest⟩ = some (v ++ r) := by
  simp only [staticWord?, expandParts_cons hp hr]

theorem staticWord?_nil (env : Env) :
    staticWord? env ⟨⟨0, 0⟩, []⟩ = some [] := by
  simp only [staticWord?, expandParts_nil]

/-- An unquoted literal expands to its own bytes, including when the
literal is the only part of the word. -/
theorem staticWord?_literal (env : Env) (b : ByteArray) :
    staticWord? env ⟨⟨0, 0⟩, [.literal b]⟩ = some b.toList := by
  simp [staticWord?, expandParts, expandPart]

