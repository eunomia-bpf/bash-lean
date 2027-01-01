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
for the bytewise maps and single-character glob matcher), and the
substring operators `${NAME:offset[:length]}` (see
`BashLean.Semantics.Substring` for the bound parsing and character
slicing), the parameter transforms `${NAME@U}`, `${NAME@L}`,
`${NAME@u}`, `${NAME@E}`, `${NAME@Q}` and `${NAME@A}`, and indirect
expansions `${!NAME}` whose value names the
variable to expand (see `resolveIndirect`), evaluated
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

/-- The three-digit octal spelling of a byte, for `$'…'` quoting. -/
def octal3 (b : UInt8) : List UInt8 :=
  let n := b.toNat
  [(48 + n / 64 : Nat).toUInt8, (48 + (n / 8) % 8 : Nat).toUInt8,
    (48 + n % 8 : Nat).toUInt8]

/-- Whether every byte is printable ASCII (32–126), the range Bash
quotes with plain single quotes. -/
def printableAscii (bs : List UInt8) : Bool := bs.all (fun b => 32 ≤ b.toNat && b.toNat ≤ 126)

/-- Quote one byte inside `$'…'`: the named escapes Bash uses, `\'` and
`\\`, and three-digit octal for every other byte below 32 or above
126. -/
def ansiCQuoteByte : UInt8 → List UInt8
  | 7 => [92, 97] | 8 => [92, 98] | 27 => [92, 69] | 12 => [92, 102]
  | 10 => [92, 110] | 13 => [92, 114] | 9 => [92, 116] | 11 => [92, 118]
  | 39 => [92, 39] | 92 => [92, 92]
  | b => if 32 ≤ b.toNat && b.toNat ≤ 126 then [b] else 92 :: octal3 b

/-- Quote one byte inside plain single quotes: an embedded quote is
closed, escaped and reopened (`'\''`); every other printable byte is
literal. -/
def singleQuoteByte : UInt8 → List UInt8
  | 39 => [39, 92, 39, 39]
  | b => [b]

/-- Whether every byte is ASCII. `Env` does not determine the locale,
and Bash quotes non-ASCII bytes differently by locale (literal in a
UTF-8 locale, octal-escaped in the C locale), so `@Q` / `@A` accept
ASCII values only and reject the rest rather than guess. -/
def asciiBytes (bs : List UInt8) : Bool := bs.all (· < 128)

/-- `${NAME@Q}`: Bash shell quoting of an ASCII value. Printable
ASCII is single-quoted; any other byte switches the whole value to
`$'…'` ANSI-C quoting. The empty value is `''`. -/
def quoteValue (bs : List UInt8) : List UInt8 :=
  if printableAscii bs then 39 :: bs.flatMap singleQuoteByte ++ [39]
  else [36, 39] ++ bs.flatMap ansiCQuoteByte ++ [39]

/-- Digit value of an octal or hex digit byte, if it is one. -/
def digitValue (b : UInt8) : Option Nat :=
  if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b.toNat ∧ b.toNat ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b.toNat ∧ b.toNat ≤ 70 then some (b.toNat - 55)
  else none

/-- Decode the backslash escapes of an `${NAME@E}` value, as in `$'…'`:
named escapes (`\a \b \E \f \n \r \t \v`), up to three octal digits,
`\xHH` with up to two hex digits, and `\'`, `\\`, `\"` dropping the
backslash. An out-of-range value (≥ 256) is an error and rejects the
whole expansion; an escape that is none of these keeps both bytes. -/
def escapeValue : List UInt8 → Option (List UInt8)
  | [] => some []
  | [92] => some [92]
  | 92 :: 97 :: bs => (7 :: ·) <$> escapeValue bs
  | 92 :: 98 :: bs => (8 :: ·) <$> escapeValue bs
  | 92 :: 101 :: bs => (27 :: ·) <$> escapeValue bs
  | 92 :: 69 :: bs => (27 :: ·) <$> escapeValue bs
  | 92 :: 102 :: bs => (12 :: ·) <$> escapeValue bs
  | 92 :: 110 :: bs => (10 :: ·) <$> escapeValue bs
  | 92 :: 114 :: bs => (13 :: ·) <$> escapeValue bs
  | 92 :: 116 :: bs => (9 :: ·) <$> escapeValue bs
  | 92 :: 118 :: bs => (11 :: ·) <$> escapeValue bs
  | 92 :: 39 :: bs => (39 :: ·) <$> escapeValue bs
  | 92 :: 92 :: bs => (92 :: ·) <$> escapeValue bs
  | 92 :: 34 :: bs => (34 :: ·) <$> escapeValue bs
  | 92 :: 120 :: [] => some [92, 120]
  | 92 :: 120 :: c :: cs =>
    match digitValue c with
    | none => (92 :: 120 :: ·) <$> escapeValue (c :: cs)
    | some d1 =>
      match cs with
      | [] => some [d1.toUInt8]
      | e :: es =>
        match digitValue e with
        | none => (d1.toUInt8 :: ·) <$> escapeValue (e :: es)
        | some d2 =>
          if d1 * 16 + d2 < 256
            then (Nat.toUInt8 (d1 * 16 + d2) :: ·) <$> escapeValue es
            else none
  | 92 :: c :: bs =>
    if 48 ≤ c.toNat ∧ c.toNat ≤ 55 then
      match bs with
      | [] => some [(c.toNat - 48).toUInt8]
      | d :: ds =>
        if 48 ≤ d.toNat ∧ d.toNat ≤ 55 then
          let v2 := (c.toNat - 48) * 8 + (d.toNat - 48)
          match ds with
          | [] => some [v2.toUInt8]
          | e :: es =>
            if 48 ≤ e.toNat ∧ e.toNat ≤ 55 then
              let v3 := v2 * 8 + (e.toNat - 48)
              if v3 < 256 then (v3.toUInt8 :: ·) <$> escapeValue es else none
            else (v2.toUInt8 :: ·) <$> escapeValue (e :: es)
        else ((c.toNat - 48).toUInt8 :: ·) <$> escapeValue (d :: ds)
    else (92 :: c :: ·) <$> escapeValue bs
  | b :: bs => (b :: ·) <$> escapeValue bs
termination_by bs => bs.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals omega

/-- Expand a `${NAME@…}` transform. `@U` / `@L` reuse the pattern-free
case maps, gated by the same ASCII restriction as the case operators;
`@u` converts only the first character. `@E` processes backslash
escapes; `@Q` shell-quotes the value; `@A` is `name=` followed by the
`@Q` quoting. Unset variables expand to empty for every transform.
Prompt expansion, attribute flags and array/word splitting depend on
runtime state this fragment does not model, so they stay rejected. -/
def expandTransform : Env → Parameter (List WordPart) → Transform →
    Option (List UInt8)
  | env, p, .upper =>
    match lookupVar p env with
    | none => none
    | some none => some []
    | some (some v) => if caseSupported none v.toUTF8.toList
                       then some (upperChar v.toUTF8.toList) else none
  | env, p, .lower =>
    match lookupVar p env with
    | none => none
    | some none => some []
    | some (some v) => if caseSupported none v.toUTF8.toList
                       then some (lowerChar v.toUTF8.toList) else none
  | env, p, .upperFirst =>
    match lookupVar p env with
    | none => none
    | some none => some []
    | some (some v) => if caseSupported none v.toUTF8.toList
                       then some (applyCase true false none v.toUTF8.toList) else none
  | env, p, .escaped =>
    match lookupVar p env with
    | none => none
    | some none => some []
    | some (some v) => escapeValue v.toUTF8.toList
  | env, p, .quoted =>
    match lookupVar p env with
    | none => none
    | some none => some []
    | some (some v) => if asciiBytes v.toUTF8.toList
                       then some (quoteValue v.toUTF8.toList) else none
  | env, p, .assignment =>
    match varName? p with
    | none => none
    | some n =>
      match Env.lookup env n with
      | none => some []
      | some v => if asciiBytes v.toUTF8.toList
                  then some (n.toUTF8.toList ++ 61 :: quoteValue v.toUTF8.toList)
                  else none
  | _, _, _ => none

/-- Expand a statically determined braced parameter: the plain value form
`${NAME}`, the length form `${#NAME}`, the non-assigning, non-aborting
default forms handled by `expandDefaulting`, the literal pattern
removal and replacement forms handled by `expandRemove` and
`expandReplace`, and the case-conversion forms handled by
`expandChangeCase` and `expandToggleCase`. -/
def expandBraced : Env → Bool → Parameter (List WordPart) → ParamOp (List WordPart) →
    Option (List UInt8)
  | env, true, p, op => expandIndirect env p op
  | env, false, p, .value => expandParam env p
  | env, false, p, .length =>
    match varName? p with
    | some n => some ((toString (Option.getD ((Env.lookup env n).map String.length) 0)).toUTF8.toList)
    | none => none
  | env, false, p, .defaulting op testNull operand => expandDefaulting env p op testNull operand
  | env, false, p, .remove side longest pattern => expandRemove env p side longest pattern
  | env, false, p, .replace mode pattern replacement =>
    expandReplace env p mode pattern replacement
  | env, false, p, .changeCase upper all pattern => expandChangeCase env p upper all pattern
  | env, false, p, .toggleCase all pattern => expandToggleCase env p all pattern
  | env, false, p, .substring offset length => expandSubstring env p offset length
  | env, false, p, .transform op => expandTransform env p op
termination_by _ _ _ op => sizeOf op + 2

/-- Is `s` a plain variable name: a letter or `_` followed by letters,
digits or `_`? Bash rejects an indirect expansion whose referrer value
is not a valid name (`: invalid variable name`). -/
def isVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlpha || d.isDigit || d == '_')

/-- Resolve an indirect expansion `${!NAME…}` to the parameter the
operator applies to. The referrer must be a plain named variable whose
value is a plain variable name: Bash expands one level only, so a
chain resolves to the intermediate name, not the final value. An
unset referrer, a non-name value, a subscripted or positional or
special referrer, or a subscripted target (arrays are not modelled by
`Env`) all fail closed with `none`, as Bash reports an invalid
indirect expansion there. -/
def resolveIndirect : Env → Parameter (List WordPart) → Option (Parameter (List WordPart))
  | env, .variable name none =>
    match String.fromUTF8? name with
    | some n =>
      match Env.lookup env n with
      | some target => if isVarName target then some (.variable target.toUTF8 none) else none
      | none => none
    | none => none
  | _, _ => none

/-- Expand an indirect braced parameter `${!NAME…}`: resolve `NAME`
once and apply the operator to the resolved variable through the same
expanders as the direct form, so the semantics is the generic one and
not a second copy. The substring, case-conversion and transform
operators dispatch to their direct expanders; a form the direct
expander rejects stays rejected here too. -/
def expandIndirect : Env → Parameter (List WordPart) → ParamOp (List WordPart) →
    Option (List UInt8)
  | env, p, .value =>
    match resolveIndirect env p with
    | some q => expandParam env q
    | none => none
  | env, p, .length =>
    match resolveIndirect env p with
    | some q =>
      match varName? q with
      | some n => some ((toString (Option.getD ((Env.lookup env n).map String.length) 0)).toUTF8.toList)
      | none => none
    | none => none
  | env, p, .defaulting op testNull operand =>
    match resolveIndirect env p with
    | some q => expandDefaulting env q op testNull operand
    | none => none
  | env, p, .remove side longest pattern =>
    match resolveIndirect env p with
    | some q => expandRemove env q side longest pattern
    | none => none
  | env, p, .replace mode pattern replacement =>
    match resolveIndirect env p with
    | some q => expandReplace env q mode pattern replacement
    | none => none
  | env, p, .substring offset length =>
    match resolveIndirect env p with
    | some q => expandSubstring env q offset length
    | none => none
  | env, p, .changeCase upper all pattern =>
    match resolveIndirect env p with
    | some q => expandChangeCase env q upper all pattern
    | none => none
  | env, p, .toggleCase all pattern =>
    match resolveIndirect env p with
    | some q => expandToggleCase env q all pattern
    | none => none
  | env, p, .transform op =>
    match resolveIndirect env p with
    | some q => expandTransform env q op
    | none => none
termination_by _ _ op => sizeOf op + 1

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

end BashLean.Semantics
