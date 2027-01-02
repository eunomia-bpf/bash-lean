import BashLean.Semantics.Names
import BashLean.Semantics.WEnv
import BashLean.Parser.Parser
import BashLean.OS.Env
import BashLean.Semantics.CaseConversion
import BashLean.Semantics.LiteralMatch
import BashLean.Semantics.BracketRun
import BashLean.Semantics.Substring
import BashLean.Semantics.EmptyPattern
import BashLean.Semantics.TransformQuoting
import BashLean.Semantics.ArithExpand
import BashLean.Semantics.Tilde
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
`${NAME@U}`, `${NAME@L}`, `${NAME@u}`, `${NAME@Q}`, `${NAME@E}`, `${NAME@K}`,
`${NAME@k}` and `${NAME@P}` (state-free fragment) on plain named variables
(ASCII values only; see `expandTransform`), and pure arithmetic expansions
`$(( ... ))` and `$[...]` (see `expandArith`), and tilde prefixes `~`,
`~+` and `~-` (see `expandTilde`). Every other construct — command or
process substitution, mutating arithmetic, globs, named tilde stems (`~user`), the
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

/-- The separator joining a `${!prefix*}` result: the UTF-8 bytes of
the first character of `IFS`, so a multibyte separator is kept whole
rather than truncated to its low byte. -/
def starSeparator (ctx : WEnv) : List UInt8 :=
  match Env.lookup ctx.env "IFS" with
  | none => [32]
  | some "" => []
  | some v => match v.toList with
    | [] => []
    | c :: _ => (String.singleton c).toUTF8.toList

/-- The value of a special parameter that this layer models: `$#` is the
number of positional parameters, and `$@` / `$*` join them with the
first character of `IFS` (a space when `IFS` is unset, empty when
`IFS` is empty). `$?`, `$$`, `$!`, `$0` and `$-` read shell state
this layer does not carry, so they reject. -/
def expandSpecial (ctx : WEnv) : SpecialParam → Option (List UInt8)
  | .count => some ((toString ctx.params.length).toUTF8.toList)
  | .at | .star =>
    some (List.intercalate (starSeparator ctx)
      (ctx.params.map (fun s => (String.toUTF8 s).toList)))
  | _ => none


/-- Expand a statically determined parameter: plain named variables,
positional parameters `$1` … `$n`, and the `$#` / `$@` / `$*`
specials. A positional index past the end expands to empty, as in
Bash; index `0` is the shell name and rejects here. -/
def expandParam (ctx : WEnv) : Parameter (List WordPart) → Option (List UInt8)
  | .variable name none =>
    match String.fromUTF8? name with
    | some n => some (Option.getD ((Env.lookup ctx.env n).map (fun s => s.toUTF8.toList)) [])
    | none => none
  | .positional i =>
    match ctx.params[i - 1]? with
    | some s => some (String.toUTF8 s).toList
    | none => some []
  | .special sp => expandSpecial ctx sp
  | _ => none

/-- Expand `${!prefix*}` and `${!prefix@}`. Empty or invalid prefixes
reject; an empty match is empty. -/
def expandNames (ctx : WEnv) (stem : ByteArray) (mode : AllElements) :
    Option (List UInt8) :=
  match String.fromUTF8? stem with
  | some stemStr =>
    if stemStr.isEmpty || !isVarName stemStr then none
    else some (List.intercalate
      (match mode with | .at => [32] | .star => starSeparator ctx)
      ((matchingNames ctx stemStr).map (fun n => n.toUTF8.toList)))
  | none => none

mutual
/-- Expand `${!name[@]}` and `${!name[*]}`: the indices of a variable.
Under the scalar reading of `Env` a set variable has the single index
`0`, including a set-but-empty value, and an unset variable has no
indices. A name that is not a plain variable name or not valid UTF-8
is a bad substitution and rejects with `none`, as in Bash. -/
def expandIndices (ctx : WEnv) (name : ByteArray) (_mode : AllElements) : Option (List UInt8) :=
  match String.fromUTF8? name with
  | some n =>
    if !isVarName n then none
    else match Env.lookup ctx.env n with
      | some _ => some [48]
      | none => some []
  | none => none

/-- Expand one statically determined word part. Dynamic parts return
`none`. -/
def expandPart (ctx : WEnv) : WordPart → Option (List UInt8)
  | .literal b => some b.toList
  | .escaped b => some [b]
  | .continuation => some []
  | .singleQuoted b => some b.toList
  | .tilde stem => expandTilde ctx stem
  | .ansiCQuoted spelling =>
    match decodeAnsiC .utf8 spelling with
    | .ok b => some b.toList
    | .error _ => none
  | .doubleQuoted parts => whenQuotedOk parts (expandParts ctx parts)
  | .localized parts => whenQuotedOk parts (expandParts ctx parts)
  | .parameter (.bare p) => expandParam ctx p
  | .parameter (.braced indirect p op) => expandBraced ctx indirect p op
  | .parameter (.names stem mode) => expandNames ctx stem mode
  | .parameter (.indices name mode) => expandIndices ctx name mode
  | .arithmetic _ parts => expandArith ctx parts
  -- Brace parts are handled by the word-list layer (`expandPartsWords`)
  -- through `staticWord?`; as single words they never expand here.
  | _ => none
termination_by p  => (sizeOf p, 0)

/-- Expand a sequence of statically determined word parts. -/
def expandParts (ctx : WEnv) : List WordPart → Option (List UInt8)
  | [] => some []
  | p :: ps =>
    match expandPart ctx p with
    | none => none
    | some v =>
      match expandParts ctx ps with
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
def expandArith (ctx : WEnv) : List WordPart → Option (List UInt8)
  | parts =>
    match whenQuotedOk parts (expandParts ctx parts) with
    | none => none
    | some bs =>
      match String.fromUTF8? bs.toByteArray with
      | none => none
      | some src =>
        match expandArithWord ctx.env src with
        | some (v, env2) => if env2 == ctx.env then some v.toUTF8.toList else none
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
def expandDefaulting : WEnv → Parameter (List WordPart) → DefaultOp → Bool →
    List WordPart → Option (List UInt8)
  | ctx, p, op, testNull, operand =>
    match lookupVar p ctx with
    | none => none
    | some val =>
      match op with
      | .useDefault =>
        match val with
        | some v => if testNull && v.isEmpty then expandParts ctx operand
                    else some v.toUTF8.toList
        | none => expandParts ctx operand
      | .useAlternate =>
        match val with
        | some v => if testNull && v.isEmpty then some []
                    else expandParts ctx operand
        | none => some []
      | .assignDefault | .errorIfUnset => none
termination_by _ _ _ _ operand  => (sizeOf operand + 1, 0)


/-- Expand pattern removal `${NAME#pat}` / `${NAME##pat}` / `${NAME%pat}` /
`${NAME%%pat}` for a named variable. -/
def expandRemove : WEnv → Parameter (List WordPart) → Side → Bool → List WordPart →
    Option (List UInt8)
  | ctx, p, side, _, pattern =>
    match lookupVar p ctx with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match expandParts ctx pattern with
        | some bs => if bs.isEmpty && emptyPatternPartsOk pattern
                     then some v.toUTF8.toList
                     else if !bs.isEmpty && literalBytesOk bs && literalPartsOk pattern
                     then some (match side with
                      | .start => removePrefix bs v.toUTF8.toList
                      | .finish => removeSuffix bs v.toUTF8.toList)
                     else none
        | none => none
termination_by _ _ _ _ pattern  => (sizeOf pattern + 1, 0)

/-- Expand replacement `${NAME/pat/repl}`, `${NAME//pat/repl}`,
`${NAME/#pat/repl}` and `${NAME/%pat/repl}` for a named variable. An
absent replacement deletes the matched bytes. -/
def expandReplace : WEnv → Parameter (List WordPart) → ReplaceMode → List WordPart →
    Option (List WordPart) → Option (List UInt8)
  | ctx, p, mode, pattern, replacement =>
    match lookupVar p ctx with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match expandParts ctx pattern with
        | some pat => if pat.isEmpty && emptyPatternPartsOk pattern
                      then match replacement with
                      | none => some (emptyReplaceMode mode [] v.toUTF8.toList)
                      | some replParts =>
                        match expandParts ctx replParts with
                        | some repl => if replacementBytesOk repl && literalPartsOk replParts
                                       then some (emptyReplaceMode mode repl v.toUTF8.toList)
                                       else none
                        | none => none
                      else if !pat.isEmpty && literalBytesOk pat && literalPartsOk pattern
                      then match replacement with
                      | none => some (replaceMode mode pat [] v.toUTF8.toList)
                      | some replParts =>
                        match expandParts ctx replParts with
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
def compilePattern (ctx : WEnv) : List WordPart → Option (List GlobTok)
  | [] => some []
  | .literal b :: ps =>
    match compilePattern ctx ps with
    | none => none
    | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .escaped b :: ps =>
    match compilePattern ctx ps with
    | none => none
    | some rest => some (.lit b :: rest)
  | .continuation :: ps => compilePattern ctx ps
  | .singleQuoted b :: ps =>
    match compilePattern ctx ps with
    | none => none
    | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .ansiCQuoted spelling :: ps =>
    match decodeAnsiC .utf8 spelling with
    | .error _ => none
    | .ok b =>
      match compilePattern ctx ps with
      | none => none
      | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .doubleQuoted parts :: ps =>
    match expandParts ctx parts with
    | none => none
    | some bs =>
      match compilePattern ctx ps with
      | none => none
      | some rest => some (bs.map GlobTok.lit ++ rest)
  | .localized parts :: ps =>
    match expandParts ctx parts with
    | none => none
    | some bs =>
      match compilePattern ctx ps with
      | none => none
      | some rest => some (bs.map GlobTok.lit ++ rest)
  | .parameter (.bare p) :: ps =>
    match expandParam ctx p with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks =>
        match compilePattern ctx ps with
        | none => none
        | some rest => some (toks ++ rest)
  | .parameter (.braced false p op) :: ps =>
    match expandBraced ctx false p op with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks =>
        match compilePattern ctx ps with
        | none => none
        | some rest => some (toks ++ rest)
  | .star :: ps =>
    match compilePattern ctx ps with
    | none => none
    | some rest => some (.all :: rest)
  | .question :: ps =>
    match compilePattern ctx ps with
    | none => none
    | some rest => some (.any :: rest)
  | .bracket parts :: .literal b :: .bracket inner :: .literal close :: rest =>
    -- The literal between the brackets continues the first class
    -- only while it is still open and does not close it; a literal
    -- ending in `]` (`[[:alpha:]][[:digit:]]`, `[a-c][b]`) closes
    -- the first bracket and the second `.bracket` is separate.
    if bracketStillOpen parts && b.toList.getLast? != some 93 then
      if close.toList.getLast? == some 93 then
        match compilePattern ctx rest with
        | none => none
        | some restToks =>
          (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner]
            ++ bracketTailParts close)).map (· :: restToks)
      else
        match compilePattern ctx (.literal close :: rest) with
        | none => none
        | some restToks =>
          (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner])).map (· :: restToks)
    else
      match compilePattern ctx (.literal b :: .bracket inner :: .literal close :: rest) with
      | none => none
      | some restToks => (bracketTok parts).map (· :: restToks)
  | .bracket parts :: .literal b :: .bracket inner :: rest =>
    -- A literal between brackets continues the first class only
    -- while it is still open and the literal does not close it.
    -- A literal ending in `]` closes the first bracket, so the
    -- second `.bracket` is a separate class that must match a
    -- second character.
    if bracketStillOpen parts && b.toList.getLast? != some 93 then
      match compilePattern ctx rest with
      | none => none
      | some restToks =>
        (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner])).map (· :: restToks)
    else
      match compilePattern ctx (.literal b :: .bracket inner :: rest) with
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
      match compilePattern ctx rest with
      | none => none
      | some restToks => (bracketTok (parts ++ bracketTailParts b)).map (· :: restToks)
    else
      match compilePattern ctx (.literal b :: rest) with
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
        match compilePattern ctx rest with
        | none => none
        | some restToks =>
          (bracketTok (parts ++ [.bracket inner] ++ bracketTailParts close)).map (· :: restToks)
      else
        match compilePattern ctx (.literal close :: rest) with
        | none => none
        | some restToks =>
          (bracketTok (parts ++ [.bracket inner])).map (· :: restToks)
    else
      match compilePattern ctx (.bracket inner :: .literal close :: rest) with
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
      bracketRunCase ctx parts inner (.bracket inner2 :: rest)
    else
      match compilePattern ctx (.bracket inner :: .bracket inner2 :: rest) with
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
      match compilePattern ctx rest with
      | none => none
      | some restToks => (bracketTok (parts ++ [.bracket inner])).map (· :: restToks)
    else
      match compilePattern ctx (.bracket inner :: rest) with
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
      match compilePattern ctx ps with
      | none => none
      | some rest => (bracketTok parts).map (· :: rest)
  | _ :: _ => none
termination_by ps  => (sizeOf ps, 0)

/-- Compile a bracket run gathered by `bracketRun`: the run plus a
trailing literal ending in `]` (the shared closing bracket) form
one bracket token; the parts after it compile recursively. The
recursive call is on a strict suffix of the input, since the run
consumes at least two `.bracket` parts. -/
def bracketRunCase (ctx : WEnv) (parts : List WordPart) (inner : List WordPart) :
    List WordPart → Option (List GlobTok)
  | rest =>
    match hrun : bracketRun (.bracket inner :: rest) with
    | (run, .literal close :: rest') =>
      if close.toList.getLast? == some 93 then
        match compilePattern ctx rest' with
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
def expandChangeCase : WEnv → Parameter (List WordPart) → Bool → Bool →
    Option (List WordPart) → Option (List UInt8)
  | ctx, p, upper, all, pattern =>
    match lookupVar p ctx with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match pattern with
        | none => if caseSupported none v.toUTF8.toList
                  then some (applyCase upper all none v.toUTF8.toList) else none
        | some patParts =>
          match compilePattern ctx patParts with
          | some toks =>
            -- An empty expansion is the same as no pattern.
            let empty := toks.isEmpty
            let toks := if empty then none else some toks
            if (!empty || emptyCasePartsOk patParts) && caseSupported toks v.toUTF8.toList
            then some (applyCase upper all toks v.toUTF8.toList) else none
          | none => none
termination_by _ _ _ _ pattern  => (sizeOf pattern + 1, 0)

/-- Expand `${NAME~pat}` / `${NAME~~pat}` for a named variable. -/
def expandToggleCase : WEnv → Parameter (List WordPart) → Bool →
    Option (List WordPart) → Option (List UInt8)
  | ctx, p, all, pattern =>
    match lookupVar p ctx with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match pattern with
        | none => if caseSupported none v.toUTF8.toList
                  then some (toggleApply all none v.toUTF8.toList) else none
        | some patParts =>
          match compilePattern ctx patParts with
          | some toks =>
            let empty := toks.isEmpty
            let toks := if empty then none else some toks
            if (!empty || emptyCasePartsOk patParts) && caseSupported toks v.toUTF8.toList
            then some (toggleApply all toks v.toUTF8.toList) else none
          | none => none
termination_by _ _ _ pattern  => (sizeOf pattern + 1, 0)

/-- Expand a transform `${NAME@…}`. Only plain named variables are
statically determined, with an unset variable treated as empty.
`@U`, `@L` and `@u` reuse `applyCase` (every character, or only the
first, no pattern) and accept values whose characters `transformCaseOk`
admits: ASCII and Latin-1 pairs, plus the multibyte characters the
bytewise maps leave unchanged. `@Q`, `@K` and `@k` re-quote the
value's bytes (for a scalar, Bash 5.2 prints `@K` and `@k` exactly
as `@Q`) with `quoteBytesUtf8`, which prints well-formed multibyte
characters unchanged; `@E` decodes ANSI-C escapes in the value (see
`decodeEscapes`), which is bytewise; `@P` decodes the state-free
fragment of the prompt-string escapes (see `decodePrompt`),
rejecting escapes that read shell state or run a substitution.
The remaining transforms (`@A`, `@a`) read variable attributes, as
do values outside the accepted fragments. An unset variable expands
to empty for every transform, matching Bash, where only a set-but-empty
value quotes as `''` under `@Q`, `@K` and `@k`. `@A` and `@a` report
whether a variable is exported, and `Env` records no attributes, so a
set variable rejects: an environment variable is exported in Bash and
would report `declare -x` / `x`, which this model cannot show. -/
def expandTransform (ctx : WEnv) (p : Parameter (List WordPart)) (t : Transform) :
    Option (List UInt8) :=
  match varName? p with
  | none => none
  | some n =>
    match Env.lookup ctx.env n with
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
def expandBraced : WEnv → Bool → Parameter (List WordPart) → ParamOp (List WordPart) →
    Option (List UInt8)
  | ctx, true, p, op => expandIndirect ctx p op
  | ctx, false, p, .value => expandParam ctx p
  | ctx, false, p, .length =>
    match p with
    | .variable name none =>
      match String.fromUTF8? name with
      | some n => some ((toString (Option.getD ((Env.lookup ctx.env n).map String.length) 0)).toUTF8.toList)
      | none => none
    | .positional i =>
      match ctx.params[i - 1]? with
      | some s => some ((toString (String.length s)).toUTF8.toList)
      | none => some "0".toUTF8.toList
    | .special .at | .special .star =>
      some (toString (ctx.params.map String.length).sum).toUTF8.toList
    | _ => none
  | ctx, false, p, .defaulting op testNull operand => expandDefaulting ctx p op testNull operand
  | ctx, false, p, .remove side longest pattern => expandRemove ctx p side longest pattern
  | ctx, false, p, .replace mode pattern replacement =>
    expandReplace ctx p mode pattern replacement
  | ctx, false, p, .changeCase upper all pattern => expandChangeCase ctx p upper all pattern
  | ctx, false, p, .toggleCase all pattern => expandToggleCase ctx p all pattern
  | ctx, false, p, .substring offset length => expandSubstring ctx p offset length
  | ctx, false, p, .transform t => expandTransform ctx p t
termination_by _ _ _ op  => (sizeOf op + 2, 0)

/-- Resolve an indirect expansion `${!NAME…}` to the parameter the
operator applies to. The referrer must be a plain named variable whose
value is a plain variable name: Bash expands one level only, so a
chain resolves to the intermediate name, not the final value. An
unset referrer, a non-name value, a subscripted or positional or
special referrer, or a subscripted target (arrays are not modelled by
`Env`) all fail closed with `none`, as Bash reports an invalid
indirect expansion there. -/
def resolveIndirect : WEnv → Parameter (List WordPart) → Option (Parameter (List WordPart))
  | ctx, .variable name none =>
    match String.fromUTF8? name with
    | some n =>
      match Env.lookup ctx.env n with
      | some target => if isVarName target then some (.variable target.toUTF8 none) else none
      | none => none
    | none => none
  | _, _ => none

/-- Expand an indirect braced parameter `${!NAME…}`: resolve `NAME`
once and apply the operator to the resolved variable through the same
expanders as the direct form, so the semantics is the generic one and
not a second copy. Every operator the direct form expands is handled
here, including substring, case conversion and toggle. -/
def expandIndirect : WEnv → Parameter (List WordPart) → ParamOp (List WordPart) →
    Option (List UInt8)
  | ctx, p, .value =>
    match resolveIndirect ctx p with
    | some q => expandParam ctx q
    | none => none
  | ctx, p, .length =>
    match resolveIndirect ctx p with
    | some q =>
      match varName? q with
      | some n => some ((toString (Option.getD ((Env.lookup ctx.env n).map String.length) 0)).toUTF8.toList)
      | none => none
    | none => none
  | ctx, p, .defaulting op testNull operand =>
    match resolveIndirect ctx p with
    | some q => expandDefaulting ctx q op testNull operand
    | none => none
  | ctx, p, .remove side longest pattern =>
    match resolveIndirect ctx p with
    | some q => expandRemove ctx q side longest pattern
    | none => none
  | ctx, p, .replace mode pattern replacement =>
    match resolveIndirect ctx p with
    | some q => expandReplace ctx q mode pattern replacement
    | none => none
  | ctx, p, .transform t =>
    match resolveIndirect ctx p with
    | some q => expandTransform ctx q t
    | none => none
  | ctx, p, .substring offset length =>
    match resolveIndirect ctx p with
    | some q => expandSubstring ctx q offset length
    | none => none
  | ctx, p, .changeCase upper all pattern =>
    match resolveIndirect ctx p with
    | some q => expandChangeCase ctx q upper all pattern
    | none => none
  | ctx, p, .toggleCase all pattern =>
    match resolveIndirect ctx p with
    | some q => expandToggleCase ctx q all pattern
    | none => none
termination_by _ _ op  => (sizeOf op + 1, 0)

/-- Expand `${NAME:offset[:length]}`. Bounds expand recursively and
must read as statically determined integers (`boundsOk`, `intBound?`);
a negative offset counts from the end, a negative length drops
characters from the end. A start before the value, or an end before
the start, rejects, as in Bash; an absent length runs to the end.
An unset variable expands to empty. The length is read only when
the start is inside the value (`substringStartInRange`): Bash
short-circuits to empty for a start before the value or strictly
past its end without evaluating it, so `${X:6:08}` is empty. -/
def expandSubstring : WEnv → Parameter (List WordPart) → List WordPart →
    Option (List WordPart) → Option (List UInt8)
  | ctx, p, offset, length =>
    match if boundsOk offset length then lookupVar p ctx else none with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match expandParts ctx offset with
        | none => none
        | some obs =>
          match intBound? obs with
          | none => none
          | some off =>
            match length with
            | none => substringOf off none v
            | some lenParts =>
              if !substringStartInRange off v then some []
              else if !lengthOk lenParts then none
              else
                match expandParts ctx lenParts with
                | none => none
                | some lbs =>
                  match intBound? lbs with
                  | none => none
                  | some len => substringOf off (some len) v
termination_by _ _ offset length  => (sizeOf offset + sizeOf length + 1, 0)
end

/-- Expand a word through the word-list layer, or `none` if dynamic. -/
def staticWords? (ctx : WEnv) (w : Word) : Option (List (List UInt8)) :=
  expandPartsWords (fun p => expandPart ctx p) (fun ps => expandParts ctx ps) w.parts

/-- Expand a statically determined word to bytes, or `none` when any part
is dynamic or the word expands to zero or several words. Quote removal
is exact: quotes are consumed by the case analysis, backslash escapes
keep the escaped byte, and `literal` payloads are already post-parse.
Brace parts expand through `expandPartsWords`; only a single
resulting word is a static word. -/
def staticWord? (ctx : WEnv) (w : Word) : Option (List UInt8) :=
  match staticWords? ctx w with
  | some [bs] => some bs
  | _ => none

/-- The same expansion decoded as a UTF-8 string, or `none` if not. -/
def staticString? (ctx : WEnv) (w : Word) : Option String :=
  (staticWord? ctx w).bind fun bytes => String.fromUTF8? (List.toByteArray bytes)
/-- Whether any part of the word is quoted. An unquoted empty expansion
yields no field; a quoted word yields exactly one. -/
def wordHasQuotedPart : Word → Bool
  | ⟨_, parts⟩ => parts.any fun p =>
      match p with
      | .doubleQuoted _ | .singleQuoted _ | .ansiCQuoted _ | .localized _ => true
      | _ => false

end BashLean.Semantics
