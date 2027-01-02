import BashLean.Parser.Parser
import BashLean.OS.Env
import BashLean.Semantics.CaseConversion
import BashLean.Semantics.GlobPattern
import BashLean.Semantics.BracketRun
import BashLean.Semantics.Substring
import BashLean.Semantics.TransformQuoting
import BashLean.Semantics.ArithExpand

/-!
# Static word expansion

The statically determined fragment of word expansion: literals, escapes,
quotes, `$NAME` / `${NAME}` / `${#NAME}` lookups, the non-assigning,
non-aborting defaults `${NAME-word}`, `${NAME:-word}`, `${NAME+word}`,
`${NAME:+word}`, the glob removal/replacement operators (see
`BashLean.Semantics.GlobPattern`), case conversion (see
`BashLean.Semantics.CaseConversion`), substrings (see
`BashLean.Semantics.Substring`), indirect expansions (see
`resolveIndirect`), prefix name lists and scalar indices, the
state-free transforms `@U`, `@L`, `@u`, `@Q`, `@E`, `@K`, `@k`, `@P`
(ASCII only; see `expandTransform`), and pure arithmetic expansions
(see `expandArith`). Everything else — command or process substitution,
mutating arithmetic, tilde, brace expansion, assigning or aborting
defaults, the other transforms, positional and special parameters,
subscripts — is rejected with `none` rather than approximated.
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
/-- Whether a part is expanded by the same rules inside double quotes
or a heredoc body. Single quotes, ANSI-C quotes, localized parts and
tildes are not; a backslash only before `$`, `` ` ``, `"`, `\\` or `}`;
a defaulting operand recurses, and a `$` joined to following text
rejects. -/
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

/-- The separator joining a `${!prefix*}` result. -/
def starSeparator (env : Env) : List UInt8 :=
  match Env.lookup env "IFS" with
  | none => [32]
  | some "" => []
  | some v => match v.toList with
    | [] => []
    | c :: _ => c.toNat.toUInt8 :: []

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
/-- Expand `${!name[@]}` and `${!name[*]}`: a set variable has the
single index `0` (including set-but-empty); an unset variable has
none. A non-plain or non-UTF-8 name rejects with `none`. -/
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

/-- Expand a pure arithmetic part `$(( ... ))` or `$[...]`: the body
expands to arithmetic source text, parsed and evaluated by
`expandArithWord`. Mutation, an evaluation error, or an `Env` change
rejects with `none`. The body expands as if in double quotes. -/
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

/-- Expand a defaulting parameter `${NAME…word}`. Without a colon only
an unset variable triggers the default or suppresses the alternate; with
a colon, an empty value triggers or suppresses as well. The operand is
expanded only when selected. Assigning (`=` / `:=`) and error (`?` /
`:?`) operators have no pure expansion and return `none`. -/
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

/-- Expand pattern removal `${NAME#pat}` / `${NAME##pat}` / `${NAME%pat}` /
`${NAME%%pat}` for a named variable, through `compilePattern` and
`globRemove`: `#` / `%` remove the shortest matching prefix / suffix,
`##` / `%%` the longest; an empty compiled pattern removes nothing. -/
def expandRemove : Env → Parameter (List WordPart) → Side → Bool → List WordPart →
    Option (List UInt8)
  | env, p, side, longest, pattern =>
    match lookupVar p env with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match compilePattern env pattern with
        | some toks => some (globRemove side longest toks v.toUTF8.toList)
        | none => none
termination_by _ _ _ _ pattern  => (sizeOf pattern + 1, 0)

/-- Split a byte string at unquoted `&` markers: each `&` becomes a
`matched` piece and the runs between them become literal pieces. -/
def splitMatched : List UInt8 → List ReplPiece
  | [] => []
  | 38 :: bs => .matched :: splitMatched bs
  | b :: bs =>
    match splitMatched bs with
    | .lit rest :: more => .lit (b :: rest) :: more
    | rest => .lit [b] :: rest

/-- Compile a replacement operand into pieces Bash splices in for
each match. Unquoted literals, `*`, `?` and expansions contribute
their bytes verbatim, with an unquoted `&` standing for the matched
text; quoted and escaped pieces are literal. -/
def compileReplacement (env : Env) : List WordPart → Option (List ReplPiece)
  | [] => some []
  | .literal b :: ps =>
    match compileReplacement env ps with
    | none => none
    | some rest => some (splitMatched b.toList ++ rest)
  | .escaped b :: ps =>
    match compileReplacement env ps with
    | none => none
    | some rest => some (.lit [b] :: rest)
  | .continuation :: ps => compileReplacement env ps
  | .singleQuoted b :: ps =>
    match compileReplacement env ps with
    | none => none
    | some rest => some (.lit b.toList :: rest)
  | .ansiCQuoted spelling :: ps =>
    match decodeAnsiC spelling with
    | .error _ => none
    | .ok b =>
      match compileReplacement env ps with
      | none => none
      | some rest => some (.lit b.toList :: rest)
  | .doubleQuoted parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compileReplacement env ps with
      | none => none
      | some rest => some (.lit bs :: rest)
  | .localized parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compileReplacement env ps with
      | none => none
      | some rest => some (.lit bs :: rest)
  | .parameter (.bare p) :: ps =>
    match expandParam env p with
    | none => none
    | some bs =>
      match compileReplacement env ps with
      | none => none
      | some rest => some (splitMatched bs ++ rest)
  | .parameter (.braced false p op) :: ps =>
    match expandBraced env false p op with
    | none => none
    | some bs =>
      match compileReplacement env ps with
      | none => none
      | some rest => some (splitMatched bs ++ rest)
  | .arithmetic _ parts :: ps =>
    match expandArith env parts with
    | none => none
    | some bs =>
      match compileReplacement env ps with
      | none => none
      | some rest => some (splitMatched bs ++ rest)
  | .star :: ps =>
    match compileReplacement env ps with
    | none => none
    | some rest => some (.lit [42] :: rest)
  | .question :: ps =>
    match compileReplacement env ps with
    | none => none
    | some rest => some (.lit [63] :: rest)
  | .bracket parts :: ps =>
    -- A bracket class in the replacement is literal text, not a
    -- class: its members re-read as ordinary unquoted bytes.
    match compileReplacementParts env parts with
    | none => none
    | some head =>
      match compileReplacement env ps with
      | none => none
      | some rest => some (head ++ rest)
  | _ :: _ => none
termination_by ps => (sizeOf ps, 0)

/-- Compile a bracket class's member parts as replacement bytes:
the members are ordinary text, so a class's `*` / `?` are literal
bytes and any `&` stands for the matched text. -/
def compileReplacementParts (env : Env) : List WordPart → Option (List ReplPiece)
  | [] => some []
  | .literal b :: ps =>
    match compileReplacementParts env ps with
    | none => none
    | some rest => some (splitMatched b.toList ++ rest)
  | .escaped b :: ps =>
    match compileReplacementParts env ps with
    | none => none
    | some rest => some (.lit [b] :: rest)
  | .continuation :: ps => compileReplacementParts env ps
  | .star :: ps =>
    match compileReplacementParts env ps with
    | none => none
    | some rest => some (.lit [42] :: rest)
  | .question :: ps =>
    match compileReplacementParts env ps with
    | none => none
    | some rest => some (.lit [63] :: rest)
  | .bracket inner :: ps =>
    match compileReplacementParts env inner with
    | none => none
    | some head =>
      match compileReplacementParts env ps with
      | none => none
      | some rest => some (head ++ rest)
  | _ :: _ => none
termination_by ps => (sizeOf ps, 0)

/-- Expand replacement `${NAME/pat/repl}`, `${NAME//pat/repl}`,
`${NAME/#pat/repl}` and `${NAME/%pat/repl}` for a named variable. An
absent replacement deletes the matched bytes. The pattern compiles
through `compilePattern` as in `expandRemove`; the replacement
compiles through `compileReplacement`, where an unquoted `&` (or one
from an unquoted expansion) stands for the matched text. -/
def expandReplace : Env → Parameter (List WordPart) → ReplaceMode → List WordPart →
    Option (List WordPart) → Option (List UInt8)
  | env, p, mode, pattern, replacement =>
    match lookupVar p env with
    | none => none
    | some val =>
      match val with
      | none => some []
      | some v =>
        match compilePattern env pattern with
        | none => none
        | some toks =>
          match replacement with
          | none => some (globReplace mode toks [] v.toUTF8.toList)
          | some replParts =>
            match compileReplacement env replParts with
            | none => none
            | some repl => some (globReplace mode toks repl v.toUTF8.toList)
termination_by _ _ _ pattern replacement  => (sizeOf pattern + sizeOf replacement + 1, 0)

/-- Parts for `bracketTok` from a literal trailing or between `.bracket`
parts, with a trailing `]` (a class's close) dropped. -/
def bracketTailParts (b : ByteArray) : List WordPart :=
  match b.toList.reverse with
  | _ :: restRev => if restRev.isEmpty then [] else [.literal restRev.reverse.toByteArray]
  | [] => []
def bracketMidParts (b : ByteArray) : List WordPart :=
  if b.toList.getLast? == some 93 then bracketTailParts b else [.literal b]

/-- Compile a pattern operand into glob tokens. Unquoted literal
bytes and `star` / `question` / `bracket` parts are glob operators;
escapes and quoted pieces are literal bytes; unquoted expansions
are re-read as glob syntax. -/
def compilePattern (env : Env) : List WordPart → Option (List GlobTok)
  | [] => some []
  | .literal b :: ps =>
    -- Unquoted literal bytes are glob syntax: `*`, `?` and `[...]` in
    -- them are operators, as for an unquoted expansion.
    match compileBytes b.toList with
    | none => none
    | some toks =>
      match compilePattern env ps with
      | none => none
      | some rest => some (toks ++ rest)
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
  | .bracket parts :: .literal b :: .bracket inner :: rest =>
    match compilePattern env rest with
    | none => none
    | some restToks =>
      (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner])).map (· :: restToks)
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
    -- shares the same closing `]`; absorb it into the bracket, as the
    -- literal-between case above does.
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
  | .bracket parts :: .bracket inner :: .bracket inner2 :: rest =>
    -- Three or more classes directly inside one bracket
    -- (`[[:alpha:][:digit:][:upper:]]`): gather the whole run of
    -- consecutive `.bracket` parts plus a trailing closing `]`
    -- into one `bracketTok` call, then compile the rest.
    bracketRunCase env parts inner (.bracket inner2 :: rest)
  | .bracket parts :: .bracket inner :: rest =>
    match compilePattern env rest with
    | none => none
    | some restToks => (bracketTok (parts ++ [.bracket inner])).map (· :: restToks)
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
trailing literal ending in `]` form one bracket token, then the
parts after it compile recursively (a strict suffix). -/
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
statically determined; an unset variable expands to empty for every
transform. `@U`, `@L`, `@u` reuse `applyCase` for values
`transformCaseOk` admits (ASCII and Latin-1 pairs, plus multibyte
characters the bytewise maps leave unchanged). `@Q`, `@K`, `@k`
re-quote the value's bytes with `quoteBytesUtf8` (for a scalar Bash
5.2 prints `@K` and `@k` exactly as `@Q`); `@E` decodes ANSI-C
escapes (see `decodeEscapes`); `@P` decodes the state-free
prompt-string fragment (see `decodePrompt`). `@A` and `@a` read
variable attributes, which `Env` does not record, so a set variable
rejects. -/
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

/-- Expand a statically determined braced parameter: the value and
length forms, defaults (`expandDefaulting`), pattern removal and
replacement (`expandRemove`, `expandReplace`), case conversion
(`expandChangeCase`, `expandToggleCase`), substrings, and transforms. -/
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
once and apply the operator through the same expanders as the direct
form, every operator the direct form expands. -/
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
(`boundsOk`, `intBound?`); the value is then taken character-wise, a
negative offset counts from the end, and a negative length drops that
many characters from the end. A start before the value, or an end
before the start, rejects the word. An unset variable expands to
empty. -/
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

/-- Expand a statically determined word to bytes, or `none` when any part
is dynamic. Quote removal is exact: quotes are consumed by the case
analysis, backslash escapes keep the escaped byte. -/
def staticWord? (env : Env) (w : Word) : Option (List UInt8) :=
  expandParts env w.parts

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

end BashLean.Semantics
