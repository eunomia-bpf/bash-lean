import BashLean.Parser.Parser
import BashLean.OS.Env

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
characters, backslashes or substitution syntax, evaluated against an `Env`
(the ordered `environ` list). Every other construct — command or process
substitution, arithmetic, globs, tilde, brace expansion, glob patterns,
case conversion, the assigning defaults `${NAME=word}` / `${NAME:=word}`
and the aborting `${NAME?word}` / `${NAME:?word}` (both change state or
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

/-- Expand a statically determined braced parameter: the plain value form
`${NAME}`, the length form `${#NAME}`, the non-assigning, non-aborting
default forms handled by `expandDefaulting`, and the literal pattern
removal and replacement forms handled by `expandRemove` and
`expandReplace`. -/
def expandBraced : Env → Bool → Parameter (List WordPart) → ParamOp (List WordPart) →
    Option (List UInt8)
  | _, true, _, _ => none
  | env, false, p, .value => expandParam env p
  | env, false, p, .length =>
    match varName? p with
    | some n => some ((toString (Option.getD ((Env.lookup env n).map String.length) 0)).toUTF8.toList)
    | none => none
  | env, false, p, .defaulting op testNull operand => expandDefaulting env p op testNull operand
  | env, false, p, .remove side longest pattern => expandRemove env p side longest pattern
  | env, false, p, .replace mode pattern replacement =>
    expandReplace env p mode pattern replacement
  | _, _, _, _ => none
termination_by _ _ _ op => sizeOf op + 1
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

/-- The character count of a statically determined word, in the sense of
`${#word}`: `some` of the number of characters of its decoded expansion
when the expansion is statically determined and valid UTF-8, and `none`
otherwise. Characters, not bytes: a multibyte expansion counts once per
character. -/
def staticLength? (env : Env) (w : Word) : Option Nat :=
  (staticString? env w).map String.length

/-- The `ByteArray.toList` loop reads the array back in order: it returns
the accumulated prefix reversed, followed by the unread suffix. -/
private theorem toList_loop_getElem (b : ByteArray) (i : Nat) (r : List UInt8)
    (hi : i ≤ b.size) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  have key : ∀ n, ∀ i r, i ≤ b.size → b.size - i = n →
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n hyp =>
      rintro i r hi hn
      have hsz : b.data.toList.length = b.size := by
        rw [← Array.size_eq_length_toList, ByteArray.size_data]
      have hszd : b.data.size = b.size := ByteArray.size_data
      by_cases hlt : i < b.size
      · unfold ByteArray.toList.loop
        simp only [hlt, ↓reduceIte]
        have h' := hyp (b.size - (i + 1)) (by omega) (i + 1) (b.get! i :: r) (by omega)
          (by omega)
        have hd : b.data.toList.drop i =
            b.data.toList[i] :: b.data.toList.drop (i + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hg : b.get! i = b.data.toList[i] := by
          have h1 : b.data.toList[i] = b.data[i] :=
            Array.getElem_toList (by omega)
          have h2 : b.data[i]! = b.data[i] := getElem!_pos b.data i (by omega)
          show b.data[i]! = b.data.toList[i]
          rw [h2, ← h1]
        rw [h', hd, hg]
        simp [List.reverse_cons]
      · unfold ByteArray.toList.loop
        simp only [Nat.not_lt.mpr (by omega : b.size ≤ i), ↓reduceIte]
        have hb : b.data.toList.drop i = [] := by
          rw [List.drop_eq_nil_iff.mpr]
          omega
        rw [hb, List.append_nil]
  exact key (b.size - i) i r hi rfl

/-- Bytes decoded from a `ByteArray` re-encode to the same `ByteArray`. -/
theorem toByteArray_toList (b : ByteArray) : List.toByteArray b.toList = b := by
  apply ByteArray.ext
  rw [List.data_toByteArray]
  have h := toList_loop_getElem b 0 [] (Nat.zero_le _)
  have hb : b.toList = ByteArray.toList.loop b 0 [] := rfl
  rw [hb, h]
  simp only [List.reverse_nil, List.nil_append, List.drop_zero]

/-- Decoding the bytes of a `ByteArray` and re-encoding them returns the
original string when the bytes decode. -/
theorem fromUTF8?_toByteArray_of (b : ByteArray) {s : String}
    (h : String.fromUTF8? b = some s) :
    String.fromUTF8? (List.toByteArray b.toList) = some s := by
  rw [toByteArray_toList]; exact h

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toUTF8 (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

theorem fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n :=
  fromUTF8?_toUTF8 n

/-- When the static string expansion is known, the length is its
character count. -/
theorem staticLength?_of_staticString? {env : Env} {w : Word} {s : String}
    (h : staticString? env w = some s) :
    staticLength? env w = some s.length := by
  simp [staticLength?, h]

/-- A dynamic word has no static length. -/
theorem staticLength?_none_of_staticWord?_none {env : Env} {w : Word}
    (h : staticWord? env w = none) :
    staticLength? env w = none := by
  simp [staticLength?, staticString?, h]

/-- The static length of a literal word is the character count of its
decoded bytes. -/
theorem staticLength?_literal {env : Env} {b : ByteArray} {s : String}
    (h : String.fromUTF8? b = some s) :
    staticLength? env ⟨⟨0, 0⟩, [.literal b]⟩ = some s.length := by
  simp [staticLength?, staticString?, staticWord?, expandParts, expandPart,
    toByteArray_toList, h]

/-- The static length of a bare variable is the character count of its
value, or `0` when it is unset. -/
theorem staticLength?_bare {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    staticLength? env ⟨⟨0, 0⟩, [.parameter (.bare (.variable n.toUTF8 none))]⟩ =
      some v.length := by
  have hdec : String.fromUTF8? n.toUTF8 = some n := fromUTF8?_toUTF8 n
  simp only [staticLength?, staticString?, staticWord?, expandParts, expandPart,
    expandParam, h, hdec, List.toByteArray]
  simp only [Option.map_some, Option.getD_some, Option.bind_some]
  have hloop : List.toByteArray.loop (v.toByteArray.toList ++ []) ByteArray.empty = v.toByteArray := by
    rw [List.append_nil]
    rw [← List.toByteArray]
    exact toByteArray_toList v.toByteArray
  have hbytes : v.toUTF8.toList = v.toByteArray.toList := by simp
  rw [hbytes, hloop, fromUTF8?_toByteArray]
  rfl

/-- An unset bare variable has static length `0`. -/
theorem staticLength?_bare_unset {env : Env} {n : String}
    (h : Env.lookup env n = none) :
    staticLength? env ⟨⟨0, 0⟩, [.parameter (.bare (.variable n.toUTF8 none))]⟩ =
      some 0 := by
  have hdec : String.fromUTF8? n.toUTF8 = some n := fromUTF8?_toUTF8 n
  simp only [staticLength?, staticString?, staticWord?, expandParts, expandPart,
    expandParam, h, hdec, List.toByteArray]
  simp only [Option.map_none, Option.getD_none, Option.bind_some]
  have hloop : List.toByteArray.loop (([] : List UInt8) ++ []) ByteArray.empty = ByteArray.empty := by
    rw [List.append_nil, ← List.toByteArray]
    rfl
  rw [hloop]
  have hdec : String.fromUTF8? ByteArray.empty = some "" := fromUTF8?_toByteArray ""
  rw [hdec]
  rfl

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

/-- An unset variable takes the default operand, colon or not. -/
theorem expandDefaulting_useDefault_unset {env : Env} {n : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = none) :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault testNull operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- With a colon, an empty value takes the default operand. -/
theorem expandDefaulting_useDefault_null_colon {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault true operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- Without a colon, an empty value is kept. -/
theorem expandDefaulting_useDefault_null_plain {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault false operand =
      some [] := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set, nonempty value is kept, colon or not. -/
theorem expandDefaulting_useDefault_set {env : Env} {n : String} {v : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = some v) (hv : v ≠ "") :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault testNull operand =
      some v.toUTF8.toList := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h, hv]

/-- An unset variable suppresses the alternate, colon or not. -/
theorem expandDefaulting_useAlternate_unset {env : Env} {n : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = none) :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate testNull operand =
      some [] := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- With a colon, an empty value suppresses the alternate. -/
theorem expandDefaulting_useAlternate_null_colon {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate true operand =
      some [] := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- Without a colon, an empty value still selects the alternate. -/
theorem expandDefaulting_useAlternate_null_plain {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate false operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set, nonempty value selects the alternate operand, colon or not. -/
theorem expandDefaulting_useAlternate_set {env : Env} {n : String} {v : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = some v) (hv : v ≠ "") :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate testNull operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h, hv]

/-- The assigning defaults mutate the environment, so they have no pure
expansion. -/
theorem expandDefaulting_assign_none (env : Env) (p : Parameter (List WordPart))
    (testNull : Bool) (operand : List WordPart) :
    expandDefaulting env p .assignDefault testNull operand = none := by
  cases h : lookupVar p env <;> simp [expandDefaulting, h]

/-- The error operators abort the shell, so they have no pure expansion. -/
theorem expandDefaulting_error_none (env : Env) (p : Parameter (List WordPart))
    (testNull : Bool) (operand : List WordPart) :
    expandDefaulting env p .errorIfUnset testNull operand = none := by
  cases h : lookupVar p env <;> simp [expandDefaulting, h]

/-- Top level: an unset variable takes the `${V:-word}` default. -/
theorem staticWord?_useDefault_unset (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = none) :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useDefault true operand))]⟩ =
      expandParts env operand := by
  simp only [staticWord?, expandParts, expandPart, expandBraced,
    expandDefaulting_useDefault_unset h]
  cases expandParts env operand <;> simp

/-- Top level: a set, nonempty variable selects the `${V:+word}` alternate. -/
theorem staticWord?_useAlternate_set (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = some "x") :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useAlternate true operand))]⟩ =
      expandParts env operand := by
  simp only [staticWord?, expandParts, expandPart, expandBraced,
    expandDefaulting_useAlternate_set h (by decide)]
  cases expandParts env operand <;> simp

/-- A matching literal prefix is removed by `${NAME#pat}`. -/
theorem removePrefix_of_hasPrefix {pat value : List UInt8}
    (h : hasPrefix pat value = true) :
    removePrefix pat value = value.drop pat.length := by
  simp [removePrefix, h]

/-- A non-matching literal prefix leaves the value unchanged. -/
theorem removePrefix_of_not_hasPrefix {pat value : List UInt8}
    (h : hasPrefix pat value = false) :
    removePrefix pat value = value := by
  simp [removePrefix, h]

/-- An empty pattern removes nothing. -/
theorem removePrefix_empty (value : List UInt8) :
    removePrefix [] value = value := by
  simp [removePrefix, hasPrefix]

/-- A matching literal suffix is removed by `${NAME%pat}`. -/
theorem removeSuffix_of_hasPrefix {pat value : List UInt8}
    (h : hasPrefix pat.reverse value.reverse = true) :
    removeSuffix pat value = value.take (value.length - pat.length) := by
  simp [removeSuffix, h]

/-- A non-matching literal suffix leaves the value unchanged. -/
theorem removeSuffix_of_not_hasPrefix {pat value : List UInt8}
    (h : hasPrefix pat.reverse value.reverse = false) :
    removeSuffix pat value = value := by
  simp [removeSuffix, h]

/-- An empty pattern removes nothing. -/
theorem removeSuffix_empty (value : List UInt8) :
    removeSuffix [] value = value := by
  simp [removeSuffix, hasPrefix]

/-- A match at the head replaces the head with the replacement. -/
theorem replaceFirst_of_hasPrefix {pat repl value : List UInt8} (hne : pat ≠ [])
    (h : hasPrefix pat value = true) :
    replaceFirst pat repl value = repl ++ value.drop pat.length := by
  cases value with
  | nil =>
    have hpat : pat = [] := by
      cases pat with
      | nil => rfl
      | cons _ _ => simp [hasPrefix] at h
    exact absurd hpat hne
  | cons b bs =>
    simp only [replaceFirst, h]
    congr 1
    cases pat with
    | nil => simp at hne
    | cons _ _ => simp [List.drop_cons]

/-- An empty pattern is the identity for `replaceAll`. -/
theorem replaceAll_empty (repl value : List UInt8) :
    replaceAll [] repl value = value := by
  simp [replaceAll]

/-- A match at the head consumes the pattern and recurses. -/
theorem replaceAll_of_hasPrefix {pat repl : List UInt8} {b : UInt8} {bs : List UInt8}
    (hne : pat ≠ []) (h : hasPrefix pat (b :: bs) = true) :
    replaceAll pat repl (b :: bs) =
      repl ++ replaceAll pat repl (bs.drop (pat.length - 1)) := by
  cases pat with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [replaceAll, h]

/-- A non-match at the head recurses on the tail. -/
theorem replaceAll_of_not_hasPrefix {pat repl : List UInt8} {b : UInt8} {bs : List UInt8}
    (hne : pat ≠ []) (h : hasPrefix pat (b :: bs) = false) :
    replaceAll pat repl (b :: bs) = b :: replaceAll pat repl bs := by
  cases pat with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [replaceAll, h]

/-- An unset variable expands to empty under pattern removal. -/
theorem expandRemove_unset {env : Env} {n : String} {side : Side}
    {longest : Bool} {pattern : List WordPart} (h : Env.lookup env n = none) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern = some [] := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- An unset variable expands to empty under replacement. -/
theorem expandReplace_unset {env : Env} {n : String} {mode : ReplaceMode}
    {pattern : List WordPart} {replacement : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandReplace env (.variable n.toUTF8 none) mode pattern replacement = some [] := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set variable with a statically literal pattern expands under removal. -/
theorem expandRemove_of_literal {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart} {pat : List UInt8}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some pat)
    (hl : pat ≠ [] ∧ literalBytesOk pat = true)
    (hparts : literalPartsOk pattern = true) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern =
      some (match side with
        | .start => removePrefix pat v.toUTF8.toList
        | .finish => removeSuffix pat v.toUTF8.toList) := by
  have hempty : pat.isEmpty = false := by
    cases he : pat.isEmpty with
    | false => rfl
    | true => rw [List.isEmpty_iff] at he; exact absurd he hl.1
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hempty, hl.2, hparts]

/-- A set variable with a statically literal pattern and replacement expands
under replacement. -/
theorem expandReplace_of_literal {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart} {replacement : Option (List WordPart)}
    {pat : List UInt8} (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some pat)
    (hl : pat ≠ [] ∧ literalBytesOk pat = true)
    (hparts : literalPartsOk pattern = true)
    (hr : ∀ replParts, replacement = some replParts →
      ∃ repl, expandParts env replParts = some repl ∧ replacementBytesOk repl = true ∧
        literalPartsOk replParts = true) :
    (∃ repl, expandReplace env (.variable n.toUTF8 none) mode pattern replacement =
      some (replaceMode mode pat repl v.toUTF8.toList)) ∨
      (replacement = none ∧ expandReplace env (.variable n.toUTF8 none) mode pattern replacement =
        some (replaceMode mode pat [] v.toUTF8.toList)) := by
  have hempty : pat.isEmpty = false := by
    cases he : pat.isEmpty with
    | false => rfl
    | true => rw [List.isEmpty_iff] at he; exact absurd he hl.1
  cases replacement with
  | none => exact Or.inr ⟨rfl, by simp [expandReplace, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hp, hempty, hl.2, hparts]⟩
  | some replParts =>
    obtain ⟨repl, hre, hok, hparts'⟩ := hr replParts rfl
    exact Or.inl ⟨repl, by simp [expandReplace, lookupVar, varName?,
      fromUTF8?_toByteArray, h, hp, hempty, hl.2, hparts, hre, hok, hparts']⟩

/-- A glob metacharacter in the pattern rejects removal. -/
theorem expandRemove_glob_none {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart} {pat : List UInt8}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some pat)
    (hbad : literalBytesOk pat = false) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern = none := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hbad]

/-- A glob metacharacter in the pattern rejects replacement. -/
theorem expandReplace_glob_none {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart} {replacement : Option (List WordPart)}
    {pat : List UInt8} (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some pat)
    (hbad : literalBytesOk pat = false) :
    expandReplace env (.variable n.toUTF8 none) mode pattern replacement = none := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp, hbad]

/-- An empty pattern rejects removal. -/
theorem expandRemove_empty_none {env : Env} {n v : String}
    {side : Side} {longest : Bool} {pattern : List WordPart}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some []) :
    expandRemove env (.variable n.toUTF8 none) side longest pattern = none := by
  simp [expandRemove, lookupVar, varName?, fromUTF8?_toByteArray, h, hp]

/-- An empty pattern rejects replacement. -/
theorem expandReplace_empty_none {env : Env} {n v : String}
    {mode : ReplaceMode} {pattern : List WordPart} {replacement : Option (List WordPart)}
    (h : Env.lookup env n = some v)
    (hp : expandParts env pattern = some []) :
    expandReplace env (.variable n.toUTF8 none) mode pattern replacement = none := by
  simp [expandReplace, lookupVar, varName?, fromUTF8?_toByteArray, h, hp]

end BashLean.Semantics
