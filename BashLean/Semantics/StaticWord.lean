import BashLean.Parser.Parser
import BashLean.OS.Env
import BashLean.Semantics.CaseConversion
import BashLean.Semantics.Substring
import BashLean.Semantics.ReplChunk

/-!
# Static word expansion

The statically determined fragment of word expansion: literals, backslash
escapes, single quotes, ANSI-C quoting, continuations, bare `$NAME` /
`${NAME}` / `${#NAME}` lookups, the non-assigning, non-aborting default
operators `${NAME-word}`, `${NAME:-word}`, `${NAME+word}` and
`${NAME:+word}` with recursively expanded operands, and the literal
pattern removal and replacement operators `${NAME#pat}`, `${NAME##pat}`,
`${NAME%pat}`, `${NAME%%pat}`, `${NAME/pat/repl}`, `${NAME//pat/repl}`,
`${NAME/#pat/repl}` and `${NAME/%pat/repl}` whose pattern compiles to
literal bytes (quoted and escaped pieces stay literal, unquoted
expansions must expand to non-glob bytes) and whose replacement expands
normally with an unquoted `&` standing for the matched text, and the
case-conversion
operators `${NAME^pat}`, `${NAME^^pat}`, `${NAME,pat}`, `${NAME,,pat}`,
`${NAME~pat}` and `${NAME~~pat}` (see `BashLean.Semantics.CaseConversion`
for the bytewise maps and single-character glob matcher), and the
substring operators `${NAME:offset[:length]}` (see
`BashLean.Semantics.Substring` for the bound parsing and character
slicing), and indirect expansions `${!NAME}` whose value names the
variable to expand (see `resolveIndirect`), the prefix name lists
`${!prefix*}` and `${!prefix@}` (see `expandNames`), and the transforms
`${NAME@U}`, `${NAME@L}`, `${NAME@u}` and `${NAME@Q}` on plain named
variables (ASCII values only; see `expandTransform`). Every other
construct — command or process substitution, arithmetic, globs, tilde,
brace expansion, the assigning defaults `${NAME=word}` / `${NAME:=word}`
and the aborting `${NAME?word}` / `${NAME:?word}` (both change state or
exit, so no pure expansion exists), the other transforms (`${NAME@E}`,
`${NAME@P}`, `${NAME@A}`, `${NAME@a}`, `${NAME@K}`, `${NAME@k}`),
positional and special parameters, subscripts — is rejected with `none`
rather than approximated. This is the boundary at which the redirection
and pipeline layer below takes over: a redirect operand is only acted on
when its expansion is statically determined.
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

/-- Is `s` a plain variable name: a letter or `_` followed by letters,
digits or `_`? Bash rejects an indirect expansion whose referrer value
is not a valid name (`: invalid variable name`). -/
def isVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlpha || d.isDigit || d == '_')

/-- Character-list form of `hasNamePrefix`, structural on the prefix. -/
def hasNamePrefixList : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: cs => (p == c) && hasNamePrefixList ps cs

/-- Does `name` begin with `prefix`? Compared on character lists, so the
empty prefix matches every name and a prefix longer than the name
matches none. -/
def hasNamePrefix (stem name : String) : Bool :=
  hasNamePrefixList stem.toList name.toList

/-- Deduplicate a name list, keeping the first occurrence of each name.
`seen` accumulates the names already emitted, in reverse order. -/
def dedupNamesAux : List String → List String → List String
  | [], seen => seen
  | n :: ns, seen =>
    if n ∈ seen then dedupNamesAux ns seen
    else dedupNamesAux ns (n :: seen)

def dedupNames (l : List String) : List String := (dedupNamesAux l []).reverse

/-- The names of the variables in `env` whose names begin with `prefix`,
in environment order, each name once. Duplicates in the ordered
`environ` list collapse to their first occurrence. -/
def matchingNames (env : Env) (stem : String) : List String :=
  dedupNames ((env.map Prod.fst).filter (hasNamePrefix stem))

/-- The separator joining a `${!prefix*}` result: the first character of
`IFS` when `IFS` is set and nonempty, a space when `IFS` is unset, and
no separator when `IFS` is empty. -/
def starSeparator (env : Env) : List UInt8 :=
  match Env.lookup env "IFS" with
  | none => [32]
  | some "" => []
  | some v => match v.toList with
    | [] => []
    | c :: _ => c.toNat.toUInt8 :: []

/-- Expand `${!prefix*}` and `${!prefix@}`: the names of the set
variables whose names begin with `prefix`. The `@` form always joins
with a space; the `*` form joins with `starSeparator`. An empty prefix
matches nothing and a prefix that does not start with a letter or `_`
is a bad substitution, so both reject with `none`, as does a prefix
that is not valid UTF-8. An empty match is empty, never `none`. -/
def expandNames (env : Env) (stem : ByteArray) (mode : AllElements) :
    Option (List UInt8) :=
  match String.fromUTF8? stem with
  | some stemStr =>
    if stemStr.isEmpty || !isVarName stemStr then none
    else some (List.intercalate
      (match mode with | .at => [32] | .star => starSeparator env)
      ((matchingNames env stemStr).map (fun n => n.toUTF8.toList)))
  | none => none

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
  | .parameter (.names stem mode) => expandNames env stem mode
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

/-- A literal pattern byte string, compiled from pattern operand parts.
Bash reads the pattern as glob syntax except where quoting or an escape
marks bytes literal: a double-quoted, single-quoted or ANSI-C-quoted
piece contributes its expanded bytes verbatim, an escaped byte is one
literal byte, and an unquoted expansion's bytes are read as glob syntax
again. The statically determined fragment keeps only literal patterns:
an unquoted literal byte or an unquoted expansion byte that is a glob
metacharacter or a quoting/backslash/substitution byte rejects, as does
any part this fragment does not expand. -/
def compilePatternBytes : Env → List WordPart → Option (List UInt8)
  | _, [] => some []
  | env, .literal b :: ps =>
    if literalBytesOk b.toList then
      match compilePatternBytes env ps with
      | some rest => some (b.toList ++ rest)
      | none => none
    else none
  | env, .escaped b :: ps =>
    match compilePatternBytes env ps with
    | some rest => some (b :: rest)
    | none => none
  | env, .continuation :: ps => compilePatternBytes env ps
  | env, .singleQuoted b :: ps =>
    match compilePatternBytes env ps with
    | some rest => some (b.toList ++ rest)
    | none => none
  | env, .ansiCQuoted spelling :: ps =>
    match decodeAnsiC spelling with
    | .error _ => none
    | .ok b =>
      match compilePatternBytes env ps with
      | some rest => some (b.toList ++ rest)
      | none => none
  | env, .doubleQuoted parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compilePatternBytes env ps with
      | some rest => some (bs ++ rest)
      | none => none
  | env, .localized parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compilePatternBytes env ps with
      | some rest => some (bs ++ rest)
      | none => none
  | env, .parameter exp :: ps =>
    match expandPart env (.parameter exp) with
    | none => none
    | some bs => if literalBytesOk bs then
        match compilePatternBytes env ps with
        | some rest => some (bs ++ rest)
        | none => none
      else none
  | _, _ :: _ => none
termination_by _ ps => sizeOf ps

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
        match compilePatternBytes env pattern with
        | some bs => if !bs.isEmpty then some (match side with
                      | .start => removePrefix bs v.toUTF8.toList
                      | .finish => removeSuffix bs v.toUTF8.toList)
                     else none
        | none => none
termination_by _ _ _ _ pattern => sizeOf pattern + 1

/-- Compile a replacement operand into chunks. Bash expands the operand
normally, so quoted and escaped pieces and expansions contribute their
bytes verbatim; an unquoted `&` in a literal piece stands for the matched
text. Any part this fragment does not expand rejects the operand. -/
def compileReplacement : Env → List WordPart → Option (List ReplChunk)
  | _, [] => some []
  | env, .literal b :: ps =>
    match compileReplacement env ps with
    | none => none
    | some rest => some ((b.toList.flatMap fun c => if c == 38 then [.matched] else [.bytes [c]]) ++ rest)
  | env, .escaped b :: ps =>
    match compileReplacement env ps with
    | some rest => some (.bytes [b] :: rest)
    | none => none
  | env, .continuation :: ps => compileReplacement env ps
  | env, .singleQuoted b :: ps =>
    match compileReplacement env ps with
    | some rest => some (.bytes b.toList :: rest)
    | none => none
  | env, .ansiCQuoted spelling :: ps =>
    match decodeAnsiC spelling with
    | .error _ => none
    | .ok b =>
      match compileReplacement env ps with
      | some rest => some (.bytes b.toList :: rest)
      | none => none
  | env, .doubleQuoted parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compileReplacement env ps with
      | some rest => some (.bytes bs :: rest)
      | none => none
  | env, .localized parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compileReplacement env ps with
      | some rest => some (.bytes bs :: rest)
      | none => none
  | env, .parameter exp :: ps =>
    match expandPart env (.parameter exp) with
    | none => none
    | some bs =>
      match compileReplacement env ps with
      | some rest => some (.bytes bs :: rest)
      | none => none
  | _, _ :: _ => none
termination_by _ ps => sizeOf ps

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
        match compilePatternBytes env pattern with
        | some pat => if !pat.isEmpty then
                      match replacement with
                      | none => some (replaceModeC mode pat [] v.toUTF8.toList)
                      | some replParts =>
                        match compileReplacement env replParts with
                        | some chunks => some (replaceModeC mode pat chunks v.toUTF8.toList)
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

/-- Whether every byte is ASCII. The `@U`/`@L`/`@u`/`@Q` transforms
depend on the locale for non-ASCII values, which `Env` does not
determine, so non-ASCII values reject with `none`, as
`caseSupported` does for case conversion. -/
def asciiBytes (bs : List UInt8) : Bool := bs.all (· < 128)

/-- The three-digit octal digits of a byte value, most significant first. -/
def octDigit (d : Nat) : UInt8 := (48 + d).toUInt8

def octal3 (n : Nat) : List UInt8 := [octDigit (n / 64), octDigit ((n / 8) % 8), octDigit (n % 8)]

/-- Escape one byte inside a `$'…'` ANSI-C string: the named escapes
Bash prints, `\'` and `\\`, and a three-digit octal escape for every
other non-printable byte. Printable bytes pass through. -/
def quoteByteAnsi (b : UInt8) : List UInt8 :=
  match b with
  | 7 => [92, 97] | 8 => [92, 98] | 9 => [92, 116] | 10 => [92, 110]
  | 11 => [92, 118] | 12 => [92, 102] | 13 => [92, 114] | 27 => [92, 69]
  | 39 => [92, 39] | 92 => [92, 92]
  | _ => if 32 ≤ b && b ≤ 126 then [b] else 92 :: octal3 b.toNat

/-- Is a byte printable ASCII? -/
def isPrintableByte (b : UInt8) : Bool := 32 ≤ b && b ≤ 126

/-- Single-quoted form: every embedded quote becomes `'\''`, other bytes
pass through unchanged. -/
def plainQuoted (bytes : List UInt8) : List UInt8 :=
  39 :: bytes.flatMap (fun b => if b = 39 then [39, 92, 39, 39] else [b]) ++ [39]

/-- `$'…'` form with each byte escaped by `quoteByteAnsi`. -/
def ansiQuoted (bytes : List UInt8) : List UInt8 :=
  [36, 39] ++ bytes.flatMap quoteByteAnsi ++ [39]

/-- Re-quote an ASCII value byte-wise as GNU Bash 5.2 does for
`${NAME@Q}`: a single-quoted string when every byte is printable
ASCII, otherwise a `$'…'` ANSI-C string. A value that is exactly one
single quote is the exception: Bash prints `\'` there, not the
close-escape-reopen form. -/
def quoteBytes (bytes : List UInt8) : List UInt8 :=
  if bytes == [39] then [92, 39]
  else if bytes.all isPrintableByte then plainQuoted bytes else ansiQuoted bytes

/-- The value of a hexadecimal digit byte, or `16` when `b` is not one. -/
def hexValue (b : UInt8) : Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else if 97 ≤ n && n ≤ 102 then n - 97 + 10
  else 16


/-- The single-byte escapes of ANSI-C quoting for `${NAME@E}`. -/
def escapeByteE : UInt8 → Option UInt8
  | 97 => some 7 | 98 => some 8 | 101 => some 27 | 69 => some 27
  | 102 => some 12 | 110 => some 10 | 114 => some 13 | 116 => some 9
  | 118 => some 11 | 92 => some 92 | 39 => some 39 | 34 => some 34
  | 63 => some 63 | _ => none

/-- Encode a Unicode code point as UTF-8 bytes, including the
surrogate range, which Bash prints as its three-byte form. -/
def utf8OfCode (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8]
  else if n < 2048 then [(192 + n / 64).toUInt8, (128 + n % 64).toUInt8]
  else if n < 65536 then
    [(224 + n / 4096).toUInt8, (128 + (n / 64) % 64).toUInt8,
     (128 + n % 64).toUInt8]
  else
    [(240 + n / 262144).toUInt8, (128 + (n / 4096) % 64).toUInt8,
     (128 + (n / 64) % 64).toUInt8, (128 + n % 64).toUInt8]

/-- How many digits of `base` (8 or 16) occur at the head of `bs`,
capped at `limit`. -/
def digitCount : Nat → Nat → List UInt8 → Nat
  | _, 0, _ => 0
  | _, _, [] => 0
  | base, limit, b :: bs =>
    let d := if base = 8 then
      if b.toNat < 48 || 56 < b.toNat then 8 else b.toNat - 48
      else hexValue b
    if d < base then digitCount base (limit - 1) bs + 1 else 0

/-- The value of up to `limit` digits of `base` at the head of `bs`,
reading most-significant first and stopping at the first non-digit. -/
def digitValueOf (base limit : Nat) (bs : List UInt8) : Nat :=
  let rec go : Nat → List UInt8 → Nat → Nat
    | 0, _, acc => acc
    | _, [], acc => acc
    | k, b :: rest, acc =>
      let d := if base = 8 then
        if b.toNat < 48 || 56 < b.toNat then 8 else b.toNat - 48
        else hexValue b
      if d < base then go (k - 1) rest (acc * base + d) else acc
  go limit bs 0

/-- Decode ANSI-C escapes in a byte string for `${NAME@E}`, following
the same rules as `decodeAnsiC` on the value's bytes: named escapes,
`\cX` control bytes, up to three octal digits, up to two hexadecimal
digits, and `\u`/`\U` code points (encoded as UTF-8, surrogates
included). An escape with no valid digit stays literal, as does a
trailing backslash or an unknown escape letter; a NUL byte ends the
value, and everything after it is dropped. -/
def decodeEscapes : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
    if b != 92 then if b == 0 then [] else b :: decodeEscapes bs
    else match bs with
      | [] => [92]
      | c :: cs =>
        match escapeByteE c with
        | some e => if e == 0 then [] else e :: decodeEscapes cs
        | none =>
          if c == 99 then
            match cs with
            | [] => [92, 99]
            | x :: xs =>
              let ctrl := if x == 63 then 127 else x &&& 31
              ctrl :: decodeEscapes
                (if x == 92 && xs.head? == some 92 then xs.tail else xs)
          else if c == 120 then
            let k := digitCount 16 2 cs
            if k == 0 then 92 :: c :: decodeEscapes cs
            else if digitValueOf 16 2 cs == 0 then []
            else (digitValueOf 16 2 cs).toUInt8 :: decodeEscapes (cs.drop k)
          else if c == 117 || c == 85 then
            let k := digitCount 16 (if c == 117 then 4 else 8) cs
            if k == 0 then 92 :: c :: decodeEscapes cs
            else utf8OfCode (digitValueOf 16 (if c == 117 then 4 else 8) cs) ++
              decodeEscapes (cs.drop k)
          else if c.toNat < 48 || 56 < c.toNat then
            92 :: c :: decodeEscapes cs
          else
            let k := digitCount 8 3 (c :: cs)
            if digitValueOf 8 3 (c :: cs) == 0 then []
            else (digitValueOf 8 3 (c :: cs)).toUInt8 :: decodeEscapes ((c :: cs).drop k)
termination_by bs => bs.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    first
      | (split <;> cases xs <;> simp_all <;> omega)
      | (split <;> omega)
      | omega

/-- Expand a transform `${NAME@…}`. Only plain named variables with an
ASCII value are statically determined, with an unset variable treated
as empty. `@U`, `@L` and `@u` reuse `applyCase` (every character, or
only the first, no pattern); `@Q` re-quotes the value's bytes; `@A`
prefixes `name=` to that quoting; `@E` decodes ANSI-C escapes in the
value (see `decodeEscapes`). The other transforms depend on the
shell's prompt, quoting and word-splitting state, so they return
`none`, as do non-ASCII values. An unset variable expands to empty
for every transform, matching Bash, where only a set-but-empty value
quotes as `''` under `@Q`. -/
def expandTransform (env : Env) (p : Parameter (List WordPart)) (t : Transform) :
    Option (List UInt8) :=
  match varName? p with
  | none => none
  | some n =>
    match Env.lookup env n with
    | none => some []
    | some v =>
      let bs := v.toUTF8.toList
      if !asciiBytes bs then none
      else match t with
        | .upper => some (applyCase true true none bs)
        | .lower => some (applyCase false true none bs)
        | .upperFirst => some (applyCase true false none bs)
        | .quoted => some (quoteBytes bs)
        | .assignment => some (n.toUTF8.toList ++ [61] ++ quoteBytes bs)
        | .escaped => some (decodeEscapes bs)
        | _ => none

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
  | env, false, p, .transform t => expandTransform env p t
termination_by _ _ _ op => sizeOf op + 2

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
not a second copy. Every operator the direct form expands is handled
here, including substring, case conversion and toggle. -/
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
  | env, p, .transform t =>
    match resolveIndirect env p with
    | some q => expandTransform env q t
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
termination_by _ _ op => sizeOf op + 1

/-- Expand `${NAME:offset[:length]}` for a named variable. The bounds
expand recursively and must read as statically determined integers
(`boundsOk`, `intBound?`); the value is then taken character-wise, a negative offset
counts from the end, and a negative length drops that many characters
from the end of the value. A start before the value, or an end before
the start, rejects the word, matching Bash's error; an absent length
runs to the end. An unset variable expands to empty. -/
def expandSubstring : Env → Parameter (List WordPart) → List WordPart →
    Option (List WordPart) → Option (List UInt8)
  | env, p, offset, length =>
    match if boundsOk offset length then lookupVar p env else none with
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
