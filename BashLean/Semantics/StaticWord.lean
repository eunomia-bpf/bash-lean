import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# Static word expansion

The statically determined fragment of word expansion: literals, backslash
escapes, single quotes, ANSI-C quoting, continuations, bare `$NAME` /
`${NAME}` / `${#NAME}` lookups, the non-assigning, non-aborting
default operators `${NAME-word}`, `${NAME:-word}`, `${NAME+word}` and
`${NAME:+word}` with recursively expanded operands, and the case
conversion operators `${NAME^}`, `${NAME^^}`, `${NAME,}`, `${NAME,,}`,
`${NAME~}` and `${NAME~~}` with an optional glob pattern, evaluated
against an `Env` (the ordered `environ` list). Every other construct —
command or process substitution, arithmetic, globs, tilde, brace
expansion, pattern removal and replacement, the assigning defaults
`${NAME=word}` / `${NAME:=word}` and the aborting `${NAME?word}` /
`${NAME:?word}` (both change state or exit, so no pure expansion exists),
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

/-- ASCII upper-case letter. -/
def isAsciiUpper (c : Char) : Bool := 65 ≤ c.toNat && c.toNat ≤ 90

/-- ASCII lower-case letter. -/
def isAsciiLower (c : Char) : Bool := 97 ≤ c.toNat && c.toNat ≤ 122

/-- Latin-1 upper-case letter: `À`–`Þ`, excluding `×`. -/
def isLatinUpper (c : Char) : Bool :=
  (192 ≤ c.toNat && c.toNat ≤ 214) || (216 ≤ c.toNat && c.toNat ≤ 222)

/-- Latin-1 lower-case letter: `à`–`þ`, excluding `÷`. -/
def isLatinLower (c : Char) : Bool :=
  (224 ≤ c.toNat && c.toNat ≤ 246) || (248 ≤ c.toNat && c.toNat ≤ 254)

/-- Upper-case a single character. Covers ASCII and Latin-1 letters;
every other character is unchanged. -/
def caseUpChar (c : Char) : Char :=
  if isAsciiLower c then Char.ofNat (c.toNat - 32)
  else if isLatinLower c then Char.ofNat (c.toNat - 32)
  else c

/-- Lower-case a single character. Covers ASCII and Latin-1 letters;
every other character is unchanged. -/
def caseDownChar (c : Char) : Char :=
  if isAsciiUpper c then Char.ofNat (c.toNat + 32)
  else if isLatinUpper c then Char.ofNat (c.toNat + 32)
  else c

/-- Toggle the case of a single character. -/
def caseToggleChar (c : Char) : Char :=
  if isAsciiLower c || isLatinLower c then caseUpChar c else caseDownChar c

/-- Apply a per-character case map to a string. -/
def caseMap (f : Char → Char) (s : String) : String :=
  String.ofList (s.toList.map f)

/-- A single-character glob atom: a literal character, `*`, `?`, or a
`[...]` bracket set. Only these can match one character, which is all
case conversion needs. -/
inductive GlobAtom where
  | literal (c : Char)
  | star
  | question
  | bracket (body : List Char)
  | poison

/-- Does a bracket body (after stripping any leading `^` / `!`) match
`c`? A leading `]` is a literal item, a backslash quotes the next
character, `lo-hi` is a code-point range, and a trailing `-` is literal.
A reversed range matches nothing. -/
def bracketItemMatch : List Char → Char → Bool
  | [], _ => false
  | [lo], c => lo == c
  | '\\' :: next :: rest, c => (next == c) || bracketItemMatch rest c
  | lo :: hi :: rest, c =>
      if hi == '-' && !rest.isEmpty then
        (lo.toNat ≤ c.toNat && c.toNat ≤ (rest.headD 'a').toNat) ||
          bracketItemMatch (List.drop 1 rest) c
      else (lo == c) || bracketItemMatch (hi :: rest) c
termination_by bs _ => bs.length

/-- Does a bracket body match `c`, honouring a leading `^` or `!`
negation? -/
def bracketMatch (body : List Char) (c : Char) : Bool :=
  match body with
  | '^' :: rest => !bracketItemMatch rest c
  | '!' :: rest => !bracketItemMatch rest c
  | _ => bracketItemMatch body c

/-- Does a single-character glob atom match the character `c`? -/
def globMatchesChar : GlobAtom → Char → Bool
  | .literal d, c => d == c
  | .star, _ => true
  | .question, _ => true
  | .bracket body, c => bracketMatch body c
  | .poison, _ => false

/-- Does a pattern atom list match exactly the character `c` as a whole?
A trailing `star` matches the empty remainder, so a `star` anywhere
except the end makes the whole pattern unmatchable for one character;
a pattern with no atoms matches nothing. -/
def patternMatchesChar : List GlobAtom → Char → Bool
  | [], _ => false
  | .star :: rest, c =>
      match rest with
      | [] => true
      | _ => patternMatchesChar rest c
  | a :: rest, c =>
      match rest with
      | [] => globMatchesChar a c
      | [.star] => globMatchesChar a c
      | _ => false

/-- Split the bracket starting at `cs` into its body and the characters
after the closing `]`. A leading `]` is a literal item; a backslash
quotes the next character. Returns `none` when the bracket is
unterminated. -/
def scanBracketTail : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | ']' :: rest, body => some (body.reverse, rest)
  | '\\' :: next :: rest, body => scanBracketTail rest (next :: body)
  | c :: rest, body => scanBracketTail rest (c :: body)

def scanBracket : List Char → Option (List Char × List Char)
  | [] => none
  | ']' :: rest => some ([']'], rest)
  | '\\' :: next :: rest => scanBracketTail rest (next :: [])
  | c :: rest => scanBracketTail rest (c :: [])

theorem scanBracketTail_length_le_aux (n : Nat) :
    ∀ (cs body : List Char), cs.length = n →
      ∀ (b tail : List Char), scanBracketTail cs body = some (b, tail) →
        tail.length ≤ cs.length := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro cs body hn b tail h
      cases cs with
      | nil => simp [scanBracketTail] at h
      | cons c cs =>
          by_cases hc : c = ']'
          · subst hc
            simp only [scanBracketTail] at h
            obtain ⟨_, rfl⟩ := h
            simp
          · by_cases hbs : c = '\\'
            · subst hbs
              cases cs with
              | nil => simp [scanBracketTail] at h
              | cons next rest =>
                  have h' : scanBracketTail rest (next :: body) = some (b, tail) := by
                    simp only [scanBracketTail] at h ⊢
                    exact h
                  have := ih rest.length (by simp_all [List.length_cons] <;> omega)
                    rest (next :: body) rfl b tail h'
                  simp_all [List.length_cons] <;> omega
            · have h' : scanBracketTail cs (c :: body) = some (b, tail) := by
                have e : scanBracketTail (c :: cs) body = scanBracketTail cs (c :: body) := by
                  simp [scanBracketTail, hc, hbs]
                rw [e] at h
                exact h
              have := ih cs.length (by simp_all [List.length_cons] <;> omega)
                cs (c :: body) rfl b tail h'
              simp_all [List.length_cons] <;> omega

theorem scanBracketTail_length_le (cs body : List Char) :
    ∀ (b tail : List Char), scanBracketTail cs body = some (b, tail) →
      tail.length ≤ cs.length :=
  scanBracketTail_length_le_aux cs.length cs body rfl

theorem scanBracket_length_le (cs : List Char) :
    ∀ (b tail : List Char), scanBracket cs = some (b, tail) → tail.length ≤ cs.length := by
  intro b tail h
  cases cs with
  | nil => simp [scanBracket] at h
  | cons c cs =>
      by_cases hc : c = ']'
      · subst hc
        simp only [scanBracket] at h
        obtain ⟨_, rfl⟩ := h
        simp
      · by_cases hbs : c = '\\'
        · subst hbs
          cases cs with
          | nil => simp [scanBracket, scanBracketTail] at h
          | cons next rest =>
              have e : scanBracket ('\\' :: next :: rest) = scanBracketTail rest [next] := by
                simp [scanBracket]
              rw [e] at h
              have := scanBracketTail_length_le rest [next] b tail h
              simp_all [List.length_cons] <;> omega
        · have e : scanBracket (c :: cs) = scanBracketTail cs [c] := by
            simp [scanBracket, hc, hbs]
          rw [e] at h
          have := scanBracketTail_length_le cs [c] b tail h
          simp_all [List.length_cons] <;> omega

/-- The tail after a bracket is strictly shorter than the `[…]` prefix. -/
theorem scanBracket_tail_length_lt (rest body tail : List Char)
    (h : scanBracket rest = some (body, tail)) :
    tail.length < ('[' :: rest).length := by
  have hle := scanBracket_length_le rest body tail h
  have hlen : ('[' :: rest).length = rest.length + 1 := rfl
  rw [hlen]
  exact Nat.lt_succ_of_le hle

/-- Same, with the bracket pair packaged. -/
theorem scanBracket_tail_length_lt_of_h (rest : List Char) {v : List Char × List Char}
    (h : scanBracket rest = some v) : v.2.length < ('[' :: rest).length := by
  obtain ⟨body, tail⟩ := v
  exact scanBracket_tail_length_lt rest body tail h

/-- Turn a pattern string into a single-character glob atom list.
`none` when a bracket is unterminated. -/
def patternAtomsOfCharsAux : Nat → List Char → Option (List GlobAtom)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, '\\' :: next :: rest =>
      (patternAtomsOfCharsAux fuel rest).map fun atoms => GlobAtom.literal next :: atoms
  | fuel + 1, '*' :: rest =>
      (patternAtomsOfCharsAux fuel rest).map fun atoms => .star :: atoms
  | fuel + 1, '?' :: rest =>
      (patternAtomsOfCharsAux fuel rest).map fun atoms => .question :: atoms
  | fuel + 1, '[' :: rest =>
      (scanBracket rest).bind fun (body, tail) =>
        (patternAtomsOfCharsAux fuel tail).map fun atoms => GlobAtom.bracket body :: atoms
  | fuel + 1, c :: rest =>
      (patternAtomsOfCharsAux fuel rest).map fun atoms => GlobAtom.literal c :: atoms

def patternAtomsOfChars (cs : List Char) : Option (List GlobAtom) :=
  patternAtomsOfCharsAux (cs.length + 1) cs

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

/-- Apply a case map to `value` using a parsed single-character glob
pattern. With no pattern every character converts; with a pattern only
the first character converts for the single forms and every matching
character for the doubled forms. -/
def expandCasePattern (env : Env) (f : Char → Char) (all : Bool)
    (atoms : Option (List GlobAtom)) (value : String) : Option (List UInt8) :=
  match atoms with
  | none => none
  | some atoms =>
      if all then
        some (String.ofList (value.toList.map fun c =>
          if patternMatchesChar atoms c then f c else c)).toUTF8.toList
      else
        some (String.ofList
          (match value.toList with
           | [] => []
           | c :: rest =>
               (if patternMatchesChar atoms c then f c else c) :: rest)
          ).toUTF8.toList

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
termination_by part => sizeOf part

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
termination_by parts => sizeOf parts

/-- Expand a defaulting parameter `${NAME…word}`. Without a colon, only an
unset variable triggers the default or suppresses the alternate; with a
colon, an empty value triggers or suppresses as well. The operand is
expanded recursively and only when it is selected, so an unselected
operand containing dynamic parts does not reject the word. The assigning
operators `=` / `:=` mutate the environment and the error operators `?` /
`:?` abort the shell, so neither has a pure expansion and both return
`none`. -/
def expandDefaulting (env : Env) (p : Parameter (List WordPart))
    (op : DefaultOp) (testNull : Bool) : List WordPart → Option (List UInt8)
  | operand => match lookupVar p env with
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
termination_by operand => sizeOf operand + 1
decreasing_by
  all_goals
    first
      | (have h : sizeOf (List.cons p ps) = 1 + sizeOf p + sizeOf ps := rfl; omega)
      | simp_all

/-- Build the single-character glob atom list for a present case
pattern. Quoted and escaped parts stay literal; an unquoted expansion is
re-scanned as a glob. Dynamic parts, and non-variable parameters, fail
closed. -/
def patternAtomsOfParts (env : Env) : List WordPart → Option (List GlobAtom)
  | [] => some []
  | .literal b :: parts =>
      match String.fromUTF8? b with
      | none => none
      | some text =>
          match patternAtomsOfChars text.toList with
          | none => none
          | some atoms =>
              (patternAtomsOfParts env parts).map fun rest => atoms ++ rest
  | .escaped _ :: parts =>
      (patternAtomsOfParts env parts).map fun rest => GlobAtom.poison :: rest
  | .singleQuoted b :: parts =>
      match String.fromUTF8? b with
      | none => none
      | some text =>
          (patternAtomsOfParts env parts).map fun rest =>
            (text.toList.map GlobAtom.literal) ++ rest
  | .doubleQuoted inner :: parts =>
      match expandParts env inner with
      | none => none
      | some bytes =>
          match String.fromUTF8? (List.toByteArray bytes) with
          | none => none
          | some text =>
              match patternAtomsOfChars text.toList with
              | none => none
              | some atoms =>
                  (patternAtomsOfParts env parts).map fun rest => atoms ++ rest
  | .parameter (.bare p) :: parts =>
      match expandParam env p with
      | none => none
      | some bytes =>
          match String.fromUTF8? (List.toByteArray bytes) with
          | none => none
          | some text =>
              match patternAtomsOfChars text.toList with
              | none => none
              | some atoms =>
                  (patternAtomsOfParts env parts).map fun rest => atoms ++ rest
  | .parameter (.braced _ p .value) :: parts =>
      match expandParam env p with
      | none => none
      | some bytes =>
          match String.fromUTF8? (List.toByteArray bytes) with
          | none => none
          | some text =>
              match patternAtomsOfChars text.toList with
              | none => none
              | some atoms =>
                  (patternAtomsOfParts env parts).map fun rest => atoms ++ rest
  | .star :: parts =>
      (patternAtomsOfParts env parts).map fun rest => GlobAtom.star :: rest
  | .question :: parts =>
      (patternAtomsOfParts env parts).map fun rest => GlobAtom.question :: rest
  | .bracket inner :: parts =>
      match expandParts env inner with
      | none => none
      | some bytes =>
          match String.fromUTF8? (List.toByteArray bytes) with
          | none => none
          | some text =>
              (patternAtomsOfParts env parts).map fun rest =>
                GlobAtom.bracket text.toList :: rest
  | _ :: _ => none
termination_by parts => sizeOf parts

/-- Expand a case conversion `${NAME^…}`, `${NAME,}`, `${NAME~…}`. An
unset variable expands to the empty string; a non-variable parameter is
rejected. -/
def expandCase (env : Env) (p : Parameter (List WordPart))
    (f : Char → Char) (all : Bool) : Option (List WordPart) → Option (List UInt8)
  | none => match lookupVar p env with
    | none => none
    | some none => some []
    | some (some value) =>
        some (String.ofList (if all then value.toList.map f
          else match value.toList with
               | [] => []
               | c :: rest => f c :: rest)).toUTF8.toList
  | some parts => match lookupVar p env with
    | none => none
    | some none => some []
    | some (some value) =>
        match patternAtomsOfParts env parts with
        | none => none
        | some atoms => expandCasePattern env f all atoms value
termination_by pattern => sizeOf pattern + 1

/-- Expand a statically determined braced parameter: the plain value form
`${NAME}`, the length form `${#NAME}`, the non-assigning, non-aborting
default forms handled by `expandDefaulting`, and the case conversion
forms handled by `expandCase`. -/
def expandBraced (env : Env) (indirect : Bool) (p : Parameter (List WordPart))
    : ParamOp (List WordPart) → Option (List UInt8)
  | .value => if indirect then none else expandParam env p
  | .length =>
      if indirect then none
      else match varName? p with
      | some n => some ((toString (Option.getD ((Env.lookup env n).map String.length) 0)).toUTF8.toList)
      | none => none
  | .defaulting op testNull operand =>
      if indirect then none else expandDefaulting env p op testNull operand
  | .changeCase upper all pattern =>
      if indirect then none
      else expandCase env p (if upper then caseUpChar else caseDownChar) all pattern
  | .toggleCase all pattern =>
      if indirect then none else expandCase env p caseToggleChar all pattern
  | _ => none
termination_by op => sizeOf op
decreasing_by
  all_goals
    first
      | omega
      | (have h : sizeOf (ParamOp.defaulting op testNull operand)
            = 1 + sizeOf op + sizeOf testNull + sizeOf operand := rfl
         have h2 : sizeOf testNull = 1 := by cases testNull <;> rfl
         omega)
      | (have h : sizeOf (ParamOp.changeCase upper all pattern)
            = 1 + sizeOf upper + sizeOf all + sizeOf pattern := rfl
         have h2 : sizeOf upper = 1 := by cases upper <;> rfl
         have h3 : sizeOf all = 1 := by cases all <;> rfl
         omega)
      | (have h : sizeOf (ParamOp.toggleCase all pattern)
            = 1 + sizeOf all + sizeOf pattern := rfl
         have h2 : sizeOf all = 1 := by cases all <;> rfl
         omega)
      | simp_all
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

namespace BashLean.Semantics

/-- Case maps: ASCII and Latin-1 boundaries, excluded `×`/`÷`, and
non-letters are unchanged. -/
theorem caseUpChar_a : caseUpChar 'a' = 'A' := rfl
theorem caseUpChar_z : caseUpChar 'z' = 'Z' := rfl
theorem caseUpChar_upper : caseUpChar 'A' = 'A' := rfl
theorem caseUpChar_digit : caseUpChar '0' = '0' := rfl
theorem caseUpChar_e_acute : caseUpChar 'é' = 'É' := rfl
theorem caseUpChar_div : caseUpChar '÷' = '÷' := rfl
theorem caseUpChar_mul : caseUpChar '×' = '×' := rfl
theorem caseUpChar_thorn : caseUpChar 'þ' = 'Þ' := rfl

theorem caseDownChar_A : caseDownChar 'A' = 'a' := rfl
theorem caseDownChar_E_acute : caseDownChar 'É' = 'é' := rfl
theorem caseDownChar_Thorn : caseDownChar 'Þ' = 'þ' := rfl
theorem caseDownChar_mul : caseDownChar '×' = '×' := rfl
theorem caseDownChar_lower : caseDownChar 'a' = 'a' := rfl

theorem caseToggleChar_a : caseToggleChar 'a' = 'A' := rfl
theorem caseToggleChar_A : caseToggleChar 'A' = 'a' := rfl
theorem caseToggleChar_e_acute : caseToggleChar 'é' = 'É' := rfl
theorem caseToggleChar_E_acute : caseToggleChar 'É' = 'é' := rfl
theorem caseToggleChar_digit : caseToggleChar '1' = '1' := rfl
theorem caseToggleChar_mul : caseToggleChar '×' = '×' := rfl

/-- Bracket matching: ranges, negation, reversed ranges, trailing `-`,
leading `]`, and range-plus-literal bodies. -/
theorem bracketMatch_range_hit : bracketMatch ['a', '-', 'z'] 'm' = true := by
  simp [bracketMatch, bracketItemMatch]
theorem bracketMatch_range_miss : bracketMatch ['a', '-', 'z'] 'M' = false := by
  simp [bracketMatch, bracketItemMatch]
theorem bracketMatch_neg_range_hit : bracketMatch ['^', 'a', '-', 'z'] 'M' = true := by
  simp [bracketMatch, bracketItemMatch]
theorem bracketMatch_bang_neg_range_hit : bracketMatch ['!', 'a', '-', 'z'] 'M' = true := by
  simp [bracketMatch, bracketItemMatch]
theorem bracketMatch_reversed_range : bracketMatch ['z', '-', 'a'] 'm' = false := by
  simp [bracketMatch, bracketItemMatch]
theorem bracketMatch_trailing_dash : bracketMatch ['a', '-'] '-' = true := by
  simp [bracketMatch, bracketItemMatch]
theorem bracketMatch_leading_close_bracket : bracketMatch [']', 'a'] ']' = true := by
  simp [bracketMatch, bracketItemMatch]
theorem bracketMatch_range_and_literal : bracketMatch ['a', '-', 'c', 'x'] 'x' = true := by
  simp [bracketMatch, bracketItemMatch]

/-- Whole-pattern single-character matching: a trailing `*` allows a
single non-`*` atom, a leading `*` before a non-`*` atom never matches,
and a poison atom never matches. -/
theorem patternMatchesChar_literal_star : patternMatchesChar [.literal 'h', .star] 'h' = true := rfl
theorem patternMatchesChar_literal_star_miss : patternMatchesChar [.literal 'h', .star] 'e' = false := rfl
theorem patternMatchesChar_literal_star_literal : patternMatchesChar [.literal 'h', .literal '*'] 'h' = false := rfl
theorem patternMatchesChar_star : patternMatchesChar [.star] 'x' = true := rfl
theorem patternMatchesChar_star_literal : patternMatchesChar [.star, .literal 'h'] 'h' = true := by
  simp [patternMatchesChar, globMatchesChar]
theorem patternMatchesChar_question : patternMatchesChar [.question] 'x' = true := rfl
theorem patternMatchesChar_nil : patternMatchesChar [] 'x' = false := rfl
theorem patternMatchesChar_bracket : patternMatchesChar [.bracket ['a', '-', 'z']] 'm' = true := by
  simp [patternMatchesChar, globMatchesChar, bracketMatch, bracketItemMatch]
theorem patternMatchesChar_poison : patternMatchesChar [.poison] 'h' = false := rfl

end BashLean.Semantics
