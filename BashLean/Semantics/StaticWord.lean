import BashLean.Parser.Parser
import BashLean.OS.Env
import BashLean.Semantics.CaseConversion
import BashLean.Semantics.LiteralMatch
import BashLean.Semantics.BracketRun
import BashLean.Semantics.Substring
import BashLean.Semantics.TransformQuoting
import BashLean.Semantics.ArithExpand
import BashLean.Semantics.Brace

/-!
# Static word expansion

The statically determined fragment of word expansion: literals, backslash
escapes, single quotes, ANSI-C quoting, continuations, bare `$NAME` /
`${NAME}` / `${#NAME}` lookups, brace expansion `{a,b,...}` and `{x..y[..step]}`
through the word-list layer in `BashLean.Semantics.Brace` (a word
expanding to zero or several words is rejected by `staticWord?`), the non-assigning, non-aborting default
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
slicing), and indirect expansions `${!NAME}` whose value names the
variable to expand (see `resolveIndirect`), the prefix name lists
`${!prefix*}` and `${!prefix@}` (see `expandNames`), the scalar indices
`${!name[@]}` and `${!name[*]}` (see `expandIndices`), and the transforms
`${NAME@U}`, `${NAME@L}`, `${NAME@u}`, `${NAME@Q}`, `${NAME@E}`,
`${NAME@K}`, `${NAME@k}` and `${NAME@P}` (state-free fragment) on
plain named variables (ASCII values only; see `expandTransform`), and
pure arithmetic expansions `$(( ... ))` and `$[...]` (see
`expandArith`). Every other construct — command or process
substitution, mutating arithmetic, globs, tilde, the
assigning defaults `${NAME=word}` / `${NAME:=word}` and the aborting
`${NAME?word}` / `${NAME:?word}` (both change state or exit, so no pure
expansion exists), the other transforms (`@A`, `@a`), positional and
special parameters,
subscripts — is rejected with `none`
rather than approximated. This is the boundary at which the redirection
and pipeline layer below takes over: a redirect operand is only acted on
when its expansion is statically determined.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The name of a bare variable parameter, if plain. -/
def varName? : Parameter (List WordPart) → Option String
  | .variable name none => String.fromUTF8? name
  | _ => none

/-- Expand a statically determined parameter: plain named variables only. -/
def expandParam (env : Env) : Parameter (List WordPart) → Option (List UInt8)
  | .variable name none =>
    match String.fromUTF8? name with
    | some n => some (Option.getD ((Env.lookup env n).map (fun s => s.toUTF8.toList)) [])
    | none => none
  | _ => none

/-- Look up a plain named variable, or `none` for other shapes. -/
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

/-- Does removing double quotes join a `$` or name with following text? -/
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

/-- Is `s` a plain variable name? -/
def isVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlpha || d.isDigit || d == '_')

/-- Character-list form of `hasNamePrefix`. -/
def hasNamePrefixList : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: cs => (p == c) && hasNamePrefixList ps cs

/-- Does `name` begin with `prefix`, on character lists? -/
def hasNamePrefix (stem name : String) : Bool :=
  hasNamePrefixList stem.toList name.toList

/-- Deduplicate a name list, keeping the first occurrence. -/
def dedupNamesAux : List String → List String → List String
  | [], seen => seen
  | n :: ns, seen =>
    if n ∈ seen then dedupNamesAux ns seen
    else dedupNamesAux ns (n :: seen)

def dedupNames (l : List String) : List String := (dedupNamesAux l []).reverse

/-- The names in `env` beginning with `prefix`, once each, in order. -/
def matchingNames (env : Env) (stem : String) : List String :=
  dedupNames ((env.map Prod.fst).filter (hasNamePrefix stem))

/-- The separator joining a `${!prefix*}` result: the UTF-8 bytes of
the first character of `IFS`, so a multibyte separator is kept whole
rather than truncated to its low byte. -/
def starSeparator (env : Env) : List UInt8 :=
  match Env.lookup env "IFS" with
  | none => [32]
  | some "" => []
  | some v => match v.toList with
    | [] => []
    | c :: _ => (String.singleton c).toUTF8.toList

/-- Expand `${!prefix*}` and `${!prefix@}`. Empty or invalid prefixes
reject; an empty match is empty. -/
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
/-- Expand `${!name[@]}` and `${!name[*]}`: the indices of a variable.
Under the scalar reading of `Env` a set variable has the single index
`0`, including a set-but-empty value, and an unset variable has no
indices. A name that is not a plain variable name or not valid UTF-8
is a bad substitution and rejects with `none`, as in Bash. -/
def expandIndices (env : Env) (name : ByteArray) (_mode : AllElements) : Option (List UInt8) :=
  match String.fromUTF8? name with
  | some n =>
    if !isVarName n then none
    else match Env.lookup env n with
      | some _ => some [48]
      | none => some []
  | none => none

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
  | .parameter (.indices name mode) => expandIndices env name mode
  | .arithmetic _ parts => expandArith env parts
  -- Brace parts are handled by the word-list layer (`expandPartsWords`)
  -- through `staticWord?`; as single words they never expand here.
  | _ => none
termination_by p  => (sizeOf p, 0)

/-- Expand a sequence of statically determined word parts. -/
def expandParts (env : Env) : List WordPart → Option (List UInt8)
  | [] => some []
  | p :: ps =>
    match expandPart env p with
    | none => none
    | some v =>
      match expandParts env ps with
      | none => none
      | some rest => some (v ++ rest)
termination_by ps  => (sizeOf ps, 0)

/-- Expand a pure arithmetic part `$(( ... ))` or `$[...]`. The body
parts expand recursively to the arithmetic source text, which is
parsed and evaluated by `expandArithWord`; a mutating expression, an
evaluation error, or a variable whose text mutates `Env` when
evaluated rejects with `none`. Bash expands the body as if it were in
double quotes, so single quotes and most backslashes stay in the source
and make it invalid. -/
def expandArith (env : Env) : List WordPart → Option (List UInt8)
  | parts =>
    match whenQuotedOk parts (expandParts env parts) with
    | none => none
    | some bs =>
      match String.fromUTF8? bs.toByteArray with
      | none => none
      | some src =>
        match expandArithWord env src with
        | some (v, env2) => if env2 == env then some v.toUTF8.toList else none
        | none => none
termination_by parts => (sizeOf parts, 1)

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
termination_by _ _ _ _ operand  => (sizeOf operand + 1, 0)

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
termination_by _ _ _ _ pattern  => (sizeOf pattern + 1, 0)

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
termination_by _ _ _ pattern replacement  => (sizeOf pattern + sizeOf replacement + 1, 0)

/-- Parts for `bracketTok` from a literal trailing or between `.bracket`
parts, with a trailing `]` (a class's close) dropped. -/
def bracketTailParts (b : ByteArray) : List WordPart :=
  match b.toList.reverse with
  | _ :: restRev => if restRev.isEmpty then [] else [.literal restRev.reverse.toByteArray]
  | [] => []
def bracketMidParts (b : ByteArray) : List WordPart :=
  if b.toList.getLast? == some 93 then bracketTailParts b else [.literal b]

/-- Compile a case-conversion pattern operand into glob tokens.
Literals, escapes and quoted pieces are literal bytes; `star`,
`question` and `bracket` parts are glob operators. Unquoted
expansions are re-read as glob syntax; quoted ones are literal. -/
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
  | .bracket parts :: .literal b :: .bracket inner :: .literal close :: rest =>
    -- The literal between the brackets continues the first class
    -- only while it is still open and does not close it; a literal
    -- ending in `]` (`[[:alpha:]][[:digit:]]`, `[a-c][b]`) closes
    -- the first bracket and the second `.bracket` is separate.
    if bracketStillOpen parts && b.toList.getLast? != some 93 then
      if close.toList.getLast? == some 93 then
        match compilePattern env rest with
        | none => none
        | some restToks =>
          (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner]
            ++ bracketTailParts close)).map (· :: restToks)
      else
        match compilePattern env (.literal close :: rest) with
        | none => none
        | some restToks =>
          (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner])).map (· :: restToks)
    else
      match compilePattern env (.literal b :: .bracket inner :: .literal close :: rest) with
      | none => none
      | some restToks => (bracketTok parts).map (· :: restToks)
  | .bracket parts :: .literal b :: .bracket inner :: rest =>
    -- A literal between brackets continues the first class only
    -- while it is still open and the literal does not close it.
    -- A literal ending in `]` closes the first bracket, so the
    -- second `.bracket` is a separate class that must match a
    -- second character.
    if bracketStillOpen parts && b.toList.getLast? != some 93 then
      match compilePattern env rest with
      | none => none
      | some restToks =>
        (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner])).map (· :: restToks)
    else
      match compilePattern env (.literal b :: .bracket inner :: rest) with
      | none => none
      | some restToks => (bracketTok parts).map (· :: restToks)
  | .bracket parts :: .literal b :: rest =>
    -- An inner literal ending in `[` (`[a[]a]`) opens a nested
    -- bracket that the following literal does not close as Bash
    -- reads it; the whole bracket is a literal there, so reject.
    if parts.any (fun p => match p with
        | .literal c => c.toList.getLast? == some 91 | _ => false) then
      none
    else if b.toList.getLast? == some 93 then
      match compilePattern env rest with
      | none => none
      | some restToks => (bracketTok (parts ++ bracketTailParts b)).map (· :: restToks)
    else
      match compilePattern env (.literal b :: rest) with
      | none => none
      | some restToks => (bracketTok parts).map (· :: restToks)
  | .bracket parts :: .bracket inner :: .literal close :: rest =>
    -- A class followed directly by another class (`[[:alpha:][:digit:]]`)
    -- shares the same closing `]` when the first is still open;
    -- absorb it into the bracket, as the literal-between case
    -- above does. A closed first bracket (`[a][b]`) leaves the
    -- second class to match a second character.
    if bracketStillOpen parts then
      if close.toList.getLast? == some 93 then
        match compilePattern env rest with
        | none => none
        | some restToks =>
          (bracketTok (parts ++ [.bracket inner] ++ bracketTailParts close)).map (· :: restToks)
      else
        match compilePattern env (.literal close :: rest) with
        | none => none
        | some restToks =>
          (bracketTok (parts ++ [.bracket inner])).map (· :: restToks)
    else
      match compilePattern env (.bracket inner :: .literal close :: rest) with
      | none => none
      | some restToks => (bracketTok parts).map (· :: restToks)
  | .bracket parts :: .bracket inner :: .bracket inner2 :: rest =>
    -- Three or more classes directly inside one bracket
    -- (`[[:alpha:][:digit:][:upper:]]`) while the first is still
    -- open: gather the whole run of consecutive `.bracket` parts
    -- plus a trailing closing `]` into one `bracketTok` call,
    -- then compile the rest. A closed first bracket (`[a][b][c]`)
    -- is separate from the rest.
    if bracketStillOpen parts then
      bracketRunCase env parts inner (.bracket inner2 :: rest)
    else
      match compilePattern env (.bracket inner :: .bracket inner2 :: rest) with
      | none => none
      | some restToks => (bracketTok parts).map (· :: restToks)
  | .bracket parts :: .bracket inner :: rest =>
    -- A second `.bracket` continues the first class only when the
    -- first is still open, i.e. its last literal opens a POSIX
    -- class or collating element (`[:alpha:` / `[[.c.`). When the
    -- first bracket is already closed (`[a-c][b]`,
    -- `[[:alpha:]][[:digit:]]`) the second is a separate class
    -- that must match a second character, so it compiles on its
    -- own; merging the two would match one character.
    if bracketStillOpen parts then
      match compilePattern env rest with
      | none => none
      | some restToks => (bracketTok (parts ++ [.bracket inner])).map (· :: restToks)
    else
      match compilePattern env (.bracket inner :: rest) with
      | none => none
      | some restToks => (bracketTok parts).map (· :: restToks)
  | .bracket parts :: ps =>
    -- A bracket whose last inner literal opens a nested class
    -- (`[:alpha:` or `[.a.`) is only closed by a following literal
    -- ending in `]`; without one it is unterminated (`[[:alpha:]`,
    -- `[a[]a]`), and Bash treats it as a literal, so reject.
    if parts.any (fun p => match p with
        | .literal b => b.toList.head? == some 91 &&
            (b.toList.getLast? == some 58 || b.toList.getLast? == some 46)
        | _ => false) && !ps.any (fun p => match p with
            | .literal b => b.toList.getLast? == some 93 | _ => false) then
      none
    else
      match compilePattern env ps with
      | none => none
      | some rest => (bracketTok parts).map (· :: rest)
  | _ :: _ => none
termination_by ps  => (sizeOf ps, 0)

/-- Compile a bracket run gathered by `bracketRun`: the run plus a
trailing literal ending in `]` (the shared closing bracket) form
one bracket token; the parts after it compile recursively. The
recursive call is on a strict suffix of the input, since the run
consumes at least two `.bracket` parts. -/
def bracketRunCase (env : Env) (parts : List WordPart) (inner : List WordPart) :
    List WordPart → Option (List GlobTok)
  | rest =>
    match hrun : bracketRun (.bracket inner :: rest) with
    | (run, .literal close :: rest') =>
      if close.toList.getLast? == some 93 then
        match compilePattern env rest' with
        | none => none
        | some restToks =>
          (bracketTok (parts ++ run ++ bracketTailParts close)).map (· :: restToks)
      else none
    | _ => none
termination_by rest => (sizeOf (.bracket inner :: rest), 0)
decreasing_by
  -- `hrun` gives the tail shape, so `bracketRun_rest'_lt` bounds
  -- `rest'` below the input.
  have hlt : sizeOf rest' < sizeOf (.bracket inner :: rest) := by
    have h := bracketRun_rest'_lt (inner := inner) (rest := rest) (close := close) (rest' := rest')
      (by rw [hrun])
    exact h
  exact Prod.Lex.left (b₁ := 0) (b₂ := 0) hlt


/-- Expand `${NAME^pat}` etc. for a named variable. Values and patterns
outside `caseSupported` reject the word. -/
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
termination_by _ _ _ _ pattern  => (sizeOf pattern + 1, 0)

/-- Expand `${NAME~pat}` / `${NAME~~pat}` for a named variable. -/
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
termination_by _ _ _ pattern  => (sizeOf pattern + 1, 0)


/-- Expand a transform `${NAME@…}`. Only plain named variables are
statically determined, with an unset variable treated as empty.
`@U`, `@L` and `@u` reuse `applyCase` (every character, or only the
first, no pattern) and accept only values whose characters
`transformCaseOk` admits: ASCII and Latin-1 pairs, whose case maps
stay inside the pair; every other multibyte character rejects, so
the bytewise maps never print a wrong case. `@Q`, `@K` and `@k`
re-quote the value's bytes (for a scalar, Bash 5.2 prints `@K` and
`@k` exactly as `@Q`) with `quoteBytesUtf8`, which prints assigned
characters unchanged and escapes control, unassigned and
noncharacter characters byte-wise; `@E` decodes ANSI-C escapes in
the value (see `decodeEscapes`), which is bytewise; `@P` decodes
the state-free
fragment of the prompt-string escapes (see `decodePrompt`),
rejecting escapes that read shell state or run a substitution.
The remaining transforms (`@A`, `@a`) read variable attributes, as
do values outside the accepted fragments. An unset variable expands
to empty for every transform, matching Bash, where only a set-but-empty
value quotes as `''` under `@Q`, `@K` and `@k`. `@A` and `@a` report
whether a variable is exported, and `Env` records no attributes, so a
set variable rejects: an environment variable is exported in Bash and
would report `declare -x` / `x`, which this model cannot show. -/
def expandTransform (env : Env) (p : Parameter (List WordPart)) (t : Transform) :
    Option (List UInt8) :=
  match varName? p with
  | none => none
  | some n =>
    match Env.lookup env n with
    | none => some []
    | some v =>
      let bs := v.toUTF8.toList
      match t with
        | .upper => if transformCaseOk bs then some (applyCase true true none bs) else none
        | .lower => if transformCaseOk bs then some (applyCase false true none bs) else none
        | .upperFirst => if transformCaseOk bs then some (applyCase true false none bs) else none
        | .quoted => some (quoteBytesUtf8 bs)
        | .quotedPairs | .splitPairs => some (quoteBytesUtf8 bs)
        | .escaped => some (decodeEscapes bs)
        | .promptString => if asciiBytes bs then decodePrompt bs else none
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
termination_by _ _ _ op  => (sizeOf op + 2, 0)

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
termination_by _ _ op  => (sizeOf op + 1, 0)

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
termination_by _ _ offset length  => (sizeOf offset + sizeOf length + 1, 0)
end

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
