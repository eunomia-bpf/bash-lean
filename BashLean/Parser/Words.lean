import BashLean.Parser.Lexer

namespace BashLean.Parser
open BashLean.Syntax

abbrev Parts := List WordPart
abbrev ReadList := List String → Bool → P CommandList

inductive Mode where
  | normal | hereString | quoted | delimiterQuote | here | hereStrip | arithmetic | operand | defaultWord
  | quotedDefault | delimiter | regex | testPattern | pattern | bracket | brace
  deriving BEq

abbrev ReadParts := Mode → String → P Parts

def singleQuote (ansi : Bool) : P ByteArray := do
  let start ← position
  for _ in [:(← remaining)] do
    if (← get).done then break
    if (← peek) == '\'' then
      let bytes ← bytesFrom start
      advance
      return bytes
    if ansi && (← peek) == '\\' && (← remaining) > 1 then advance
    advance
  syntaxError "unterminated single quote"

def special? : Char → Option SpecialParam
  | '@' => some .at | '*' => some .star | '?' => some .status
  | '#' => some .count | '-' => some .flags | '$' => some .pid
  | '!' => some .lastAsync | '0' => some .shellName
  | _ => none

def subscript (read : ReadParts) : P (Option (Subscript Parts)) := do
  if !(← eat "[") then return none
  if ← eat "@]" then return some (.all .at)
  if ← eat "*]" then return some (.all .star)
  let key ← read .arithmetic "]"
  expect "]"
  return some (.index key)

def parameter (read : ReadParts) (braced : Bool) : P (Option (Parameter Parts)) := do
  let c ← peek
  if nameStart c then
    let name ← takeJoinedWhile nameChar
    let sub ← if braced then subscript read else pure none
    return some (.variable name sub)
  if c.isDigit && braced then
    let digits ← takeJoinedWhile Char.isDigit
    let n := digits.data.foldl (fun n d => n * 10 + d.toNat - 48) 0
    return some (if n == 0 then .special .shellName else .positional n)
  if let some sp := special? c then
    advance
    return some (.special sp)
  if c.isDigit then
    advance
    return some (.positional (c.toNat - 48))
  return none

def transform? : Char → Option Transform
  | 'U' => some .upper | 'u' => some .upperFirst | 'L' => some .lower
  | 'E' => some .escaped | 'Q' => some .quoted | 'P' => some .promptString
  | 'A' => some .assignment | 'a' => some .attributes
  | 'K' => some .quotedPairs | 'k' => some .splitPairs
  | _ => none

def parameterOp (read : ReadParts) : P (Except SubstitutionError (ParamOp Parts)) := do
  if (← peek) == '}' then return .ok .value
  let colon ← eat ":"
  let c ← peek
  if "-+=?".contains c then
    advance
    let op := match c with
      | '-' => DefaultOp.useDefault | '+' => .useAlternate
      | '=' => .assignDefault | _ => .errorIfUnset
    return .ok (.defaulting op colon (← read .defaultWord "}"))
  if colon then
    let offset ← read .arithmetic ":}"
    let len ← if ← eat ":" then some <$> read .arithmetic "}" else pure none
    return .ok (.substring offset len)
  if c == '#' || c == '%' then
    advance
    let longest ← eat (String.singleton c)
    return .ok (.remove (if c == '#' then .start else .finish) longest (← read .operand "}"))
  if ← eat "/" then
    -- At most one of these belongs to the operator. Without `do`, all three
    -- reads would run.
    let mode ← do
      if ← eat "/" then pure ReplaceMode.all
      else if ← eat "#" then pure (.anchored .start)
      else if ← eat "%" then pure (.anchored .finish)
      else pure .first
    let pat ← read .operand "/}"
    let repl ← if ← eat "/" then some <$> read .operand "}" else pure none
    return .ok (.replace mode pat repl)
  if c == '^' || c == ',' || c == '~' then
    advance
    let all ← eat (String.singleton c)
    let pat ← read .operand "}"
    let pattern := if pat.isEmpty then none else some pat
    if c == '~' then return .ok (.toggleCase all pattern)
    return .ok (.changeCase (c == '^') all pattern)
  if ← eat "@" then
    let some op := transform? (← peek) | return .error .transformation
    if (← peek 1) != '}' then return .error .transformation
    advance
    return .ok (.transform op)
  return .error .operator

/-- Only a definite parameter grammar violation is deferred. Scan the suffix
in operand mode so quotes, substitutions and escaped braces still nest. A
missing closing brace or a nested parser failure propagates normally. -/
private def badSubstitution (read : ReadParts) (start : Nat) (why : SubstitutionError) :
    P (Expansion Parts) := do
  discard <| read .operand "}"
  expect "}"
  return .badSubstitution why (← spanFrom start)

def bracedExpansion (read : ReadParts) (start : Nat) : P (Expansion Parts) := do
  modify Cursor.skipContinuations
  let c ← peek
  let next ← peek 1
  if c == '$' && "({[".contains next then return ← badSubstitution read start .name
  let ambiguous := (if c == '#' then "#-?" else "-").contains next && (← peek 2) != '}'
  let pre := (c == '#' || c == '!') && !ambiguous &&
    (nameStart next || next.isDigit || (special? next).isSome)
  if pre then advance
  let some param ← parameter read true | return ← badSubstitution read start .name
  if let .variable _ (some (.index [])) := param then
    return ← badSubstitution read start .emptySubscript
  if pre && c == '#' then
    if (← peek) != '}' then return ← badSubstitution read start .lengthSuffix
    advance
    return .braced false param .length
  let indirect := pre && c == '!'
  if indirect then
    match param with
    | .variable name none =>
      if ← eat "@}" then return .names name .at
      if ← eat "*}" then return .names name .star
    | .variable name (some (.all m)) =>
      if ← eat "}" then return .indices name m
    | _ => pure ()
  match ← parameterOp read with
  | .error why => badSubstitution read start why
  | .ok op =>
    expect "}"
    return .braced indirect param op

/-- Substitutions have their own heredoc queue and closing-token context. -/
def nested (parse : ReadList) (tick : Bool) (escaped : Bool := false) : P CommandList := do
  let outer ← get
  let closer := if tick then "`" else ")"
  modify fun s => { s with
    backtick := tick, escapedCloser := escaped,
    inBackquote := tick || s.inBackquote, pending := #[] }
  let body ← parse [closer] false
  if escaped then expect "\\"
  expect closer
  if !(← get).pending.isEmpty then unsupported "heredoc after substitution"
  modify fun s => { s with
    backtick := outer.backtick, escapedCloser := outer.escapedCloser,
    inBackquote := outer.inBackquote, pending := outer.pending }
  return body

/-- A single closing parenthesis followed by a separator can instead
close a subshell inside another subshell or a command substitution. -/
def doubleParen? (read : ReadParts) : P (Option Word) := do
  let s ← get
  if !(← eatJoined "((") then return none
  let start ← position
  let ps ← read .arithmetic ")"
  let span ← spanFrom start
  if ← eatJoined "))" then return some ⟨span, ps⟩
  set s
  return none

def dollar (parse : ReadList) (read : ReadParts) (quotes : Bool) : P WordPart := do
  let start ← position
  modify Cursor.nextJoined
  if quotes && (← peek) == '\'' then
    advance
    return .ansiCQuoted (← singleQuote true)
  if quotes && (← peek) == '"' then
    advance
    let ps ← read .quoted "\""
    expect "\""
    return .localized ps
  if let some expr ← doubleParen? read then return .arithmetic .doubleParen expr.parts
  if ← eat "[" then
    let ps ← read .arithmetic "]"
    expect "]"
    return .arithmetic .brackets ps
  if ← eat "(" then return .command .dollarParen (← nested parse false)
  if ← eat "{" then return .parameter (← bracedExpansion read start)
  if let some p ← parameter read false then return .parameter (.bare p)
  return .literal "$".toUTF8

def globOp? : Char → Option GlobOp
  | '?' => some .optional | '*' => some .zeroOrMore | '+' => some .oneOrMore
  | '@' => some .exactlyOne | '!' => some .except
  | _ => none

def extglob (read : ReadParts) (op : GlobOp) : P WordPart := do
  advance 2
  let first ← read .pattern "|)"
  let mut rest := #[]
  for _ in [:(← remaining)] do
    if !(← eat "|") then break
    rest := rest.push (← read .pattern "|)")
  expect ")"
  return .extglob op ⟨first, rest.toList⟩

private def sequence? (raw : ByteArray) : Option WordPart := do
  let str ← String.fromUTF8? raw
  let a :: b :: tail := str.splitOn ".." | none
  let valid := (a.toInt?.isSome && b.toInt?.isSome) ||
    (a.length == 1 && b.length == 1 && a.toList.all Char.isAlpha && b.toList.all Char.isAlpha)
  guard (valid && tail.length ≤ 1 && tail.all (·.toInt?.isSome))
  return .sequence a.toUTF8 b.toUTF8 (tail.head?.map String.toUTF8)

/-- Keep already-scanned inner words when the braces turn out to be literal.
This avoids repeated descent through nested, non-expanding braces. -/
def braceParts (read : ReadParts) : P Parts := do
  advance
  let start ← position
  let first ← read .brace ",}"
  let mut others := #[]
  for _ in [:(← remaining)] do
    if !(← eat ",") then break
    others := others.push (← read .brace ",}")
  let raw ← bytesFrom start
  let closed ← eat "}"
  if closed then
    if let second :: rest := others.toList then return [.alternatives first second rest]
    if let some seq := sequence? raw then return [seq]
  let tail := others.toList.flatMap (fun ps => WordPartF.literal ",".toUTF8 :: ps)
  return .literal "{".toUTF8 :: first ++ tail ++ (if closed then [.literal "}".toUTF8] else [])

def stopWord (s : Cursor) (m : Mode) (stops : String) (depth : Nat) : Bool :=
  s.done || (depth == 0 && stops.contains s.char) ||
    ((m == .normal || m == .testPattern || m == .brace || m == .delimiter || m == .bracket) &&
      boundary s && !s.processStart) ||
    (m == .regex && depth == 0 && (blank s.char || "\n)".contains s.char))

private def heredocMode (m : Mode) : Bool :=
  m == .here || m == .hereStrip || m == .delimiter || m == .delimiterQuote

/-- In a backquoted substitution one layer of backslash quoting
precedes heredoc parsing, including with a quoted delimiter. -/
def hereUnquoteAt (src : ByteArray) (pos : Nat) : Nat :=
  if src[pos]? == some 92 then
    match src[pos + 1]? with
    | some 92 | some 36 | some 96 => pos + 1
    | _ => pos
  else pos

theorem hereUnquoteAt_lt {src : ByteArray} {pos : Nat} (h : pos < src.size) :
    hereUnquoteAt src pos < src.size := by
  by_cases next : pos + 1 < src.size
  · unfold hereUnquoteAt
    split
    · split <;> assumption
    · exact h
  · have last : src[pos + 1]? = none := getElem?_neg src (pos + 1) next
    simp [hereUnquoteAt, last, h]

private def unquoteHereByte : P Unit :=
  modify fun s => { s with pos := hereUnquoteAt s.src s.pos }

def escapedPart (m : Mode) : P WordPart := do
  advance
  if heredocMode m && (← get).inBackquote then
    -- The outer layer can join lines before the next inner byte.
    modify (·.skipJoins false)
    unquoteHereByte
  if (← get).done then syntaxError "trailing backslash"
  let c ← peek
  let quoted := m == .quoted || m == .delimiterQuote
  if (quoted || m == .here || m == .hereStrip) && !"\\$`\n".contains c && !(quoted && c == '"') then
    return .literal "\\".toUTF8
  advance
  if c == '\n' then return .continuation
  return .escaped c.toNat.toUInt8

/-- Return none for ordinary bytes, including unmatched pattern brackets. -/
def part? (parse : ReadList) (read : ReadParts) (m : Mode) (first : Bool) :
    P (Option WordPart) := do
  let here := heredocMode m
  let rawStart ← position
  if here && (← get).inBackquote then unquoteHereByte
  let s ← get
  let c := s.char
  let quoted := m == .quoted || m == .delimiterQuote || m == .here || m == .hereStrip
  if c == '\\' then
    -- In the older substitution form one layer of backslash quoting
    -- precedes the normal tokenization of the inner command.
    if !here && s.inBackquote && s.char 1 == '\\' && s.char 2 != '`' && s.pos + 2 < s.src.size then
      advance
      -- Each of the two inner backslashes may itself be quoted.
      if s.char 2 == '\\' && s.char 3 == '\\' then advance
    return some (← escapedPart m)
  if m == .delimiter && c == '$' && s.char 1 == '(' then
    advance 2
    discard <| read .arithmetic ")"
    expect ")"
    return some (.literal (← bytesFrom s.pos))
  if m == .delimiter && c == '$' && s.nextJoined.char == '\'' then
    modify Cursor.nextJoined
    advance
    return some (.ansiCQuoted (← singleQuote true))
  if m == .delimiter && c == '$' && s.nextJoined.char == '"' then
    modify Cursor.nextJoined
    advance
    let ps ← read .delimiterQuote "\""
    expect "\""
    return some (.localized ps)
  -- A literal dollar or backtick decoded from the outer layer must
  -- exclude its quoting backslash from the delimiter's payload.
  if s.pos != rawStart && (m == .delimiter || m == .delimiterQuote) then
    advance
    return some (.literal (← bytesFrom s.pos))
  if c == '$' && m != .delimiter && m != .delimiterQuote then return some (← dollar parse read (!quoted))
  if c == '`' && m != .delimiter && m != .delimiterQuote then
    advance
    return some (.command .backquote (← nested parse true (s.pos != rawStart)))
  if quoted then return none
  if c == '\'' then
    advance
    return some (.singleQuoted (← singleQuote false))
  if c == '"' then
    advance
    let ps ← read (if m == .delimiter then .delimiterQuote else .quoted) "\""
    expect "\""
    return some (.doubleQuoted ps)
  if m == .delimiter || m == .arithmetic || m == .bracket then return none
  if s.processStart then
    modify Cursor.nextJoined
    advance
    return some (.process (if c == '<' then .input else .output) (← nested parse false))
  if first && c == '~' then
    advance
    let stem ← takeWhile fun b => nameChar b || ".+-".contains b
    if boundary (← get) || "/:".contains (← peek) || (← peek) == '}' then
      return some (.tilde stem)
    set s
  -- Pattern punctuation in a double-quoted default is literal. Leave
  -- quotes and substitutions visible to the quoted operand check.
  if m == .regex || m == .quotedDefault then return none
  if s.char 1 == '(' && (s.ctx.extglob || m == .pattern || m == .testPattern) then
    if let some op := globOp? c then
      if m != .defaultWord then return some (← extglob read op)
      -- A default word may end before the closing parenthesis.
      -- In that case read the opening punctuation as ordinary parts.
      match (extglob read op).run s with
      | .ok (part, t) =>
        set t
        return some part
      | .error d =>
        if d.kind != .error || ({ s with pos := d.offset } : Cursor).char != '}' then throw d
  if c == '*' then advance; return some .star
  if c == '?' then advance; return some .question
  if c == '[' then
    advance
    let start ← position
    if "!^".contains (← peek) then advance
    if (← peek) == ']' then advance
    let pre ← bytesFrom start
    if let .ok (ps, t) := (read .bracket "]").run (← get) then
      if t.char == ']' then
        set { t with pos := t.pos + 1 }
        return some (.bracket (if pre.size == 0 then ps else .literal pre :: ps))
    set s
  return none

/-- First byte outside the run of tabs at `pos`. Scanning in the original
buffer keeps the absolute positions of nested syntax. -/
def hereTabEnd (src : ByteArray) (pos : Nat) : Nat :=
  if h : pos < src.size then
    if src[pos] == 9 then hereTabEnd src (pos + 1) else pos
  else pos
termination_by src.size - pos

/-- The skipped interval contains exactly the leading tabs at this
position, including when the interval ends at the input boundary. -/
theorem hereTabEnd_iff {src : ByteArray} {pos stop : Nat} (h : pos ≤ src.size) :
    hereTabEnd src pos = stop ↔
      pos ≤ stop ∧ stop ≤ src.size ∧
      (∀ i, pos ≤ i → i < stop → src[i]? = some 9) ∧ src[stop]? ≠ some 9 := by
  unfold hereTabEnd
  split
  next hp =>
    have get : src[pos]? = some src[pos] := getElem?_pos src pos hp
    split
    next tab =>
      have hit : src[pos]? = some 9 := get.trans (congrArg some (eq_of_beq tab))
      rw [hereTabEnd_iff (pos := pos + 1) (by omega)]
      constructor
      · rintro ⟨lo, hi, all, last⟩
        refine ⟨by omega, hi, fun i h₁ h₂ => ?_, last⟩
        by_cases eq : i = pos
        · exact eq.symm ▸ hit
        · exact all i (by omega) h₂
      · rintro ⟨lo, hi, all, last⟩
        have ne : pos ≠ stop := fun e => last (e ▸ hit)
        exact ⟨by omega, hi, fun i h₁ => all i (by omega), last⟩
    next tab =>
      have miss : src[pos]? ≠ some 9 := by simpa [get] using tab
      constructor
      · rintro rfl
        exact ⟨by omega, h, fun i h₁ h₂ => by omega, miss⟩
      · rintro ⟨lo, _, all, _⟩
        exact Nat.le_antisymm lo (Nat.le_of_not_lt fun lt => miss (all pos (by omega) lt))
  next hp =>
    have endPos : pos = src.size := by omega
    subst pos
    constructor
    · rintro rfl
      exact ⟨by omega, by omega, fun i h₁ h₂ => by omega, by simp⟩
    · rintro ⟨lo, hi, _, _⟩
      exact Nat.le_antisymm lo hi
termination_by src.size - pos

/-- Remove indentation from one logical heredoc line. -/
def trimHereTabs (line : ByteArray) : ByteArray :=
  line.extract (hereTabEnd line 0) line.size

/-- Once a non-tab has been seen, joining another physical line
preserves the entire suffix, even if it starts with tabs. -/
theorem trimHereTabs_append {a : ByteArray} (b : ByteArray)
    (h : trimHereTabs a ≠ ByteArray.empty) :
    trimHereTabs (a ++ b) = trimHereTabs a ++ b := by
  have lt : hereTabEnd a 0 < a.size := by
    simpa [trimHereTabs, ByteArray.extract_eq_empty_iff] using h
  have spec := (hereTabEnd_iff (src := a) (pos := 0) (by omega)).mp rfl
  have before (i : Nat) (hi : i < a.size) : (a ++ b)[i]? = a[i]? := by
    rw [getElem?_pos a i hi, getElem?_pos (a ++ b) i (by simp; omega),
      ByteArray.getElem_append_left hi]
  have endPos : hereTabEnd (a ++ b) 0 = hereTabEnd a 0 := by
    apply (hereTabEnd_iff (by omega)).mpr
    refine ⟨Nat.zero_le _, by simp; omega, fun i lo hi => ?_, ?_⟩
    · rw [before i (by omega)]
      exact spec.2.2.1 i lo hi
    · rw [before _ lt]
      exact spec.2.2.2
  unfold trimHereTabs
  rw [endPos, ByteArray.extract_eq_extract_append_extract a.size (by omega) (by simp),
    ByteArray.extract_append_size_left, ByteArray.size_append,
    ByteArray.extract_append_eq_right rfl rfl]

/-- A prefix consisting solely of tabs is still indentation when joined. -/
theorem trimHereTabs_append_empty {a : ByteArray} (b : ByteArray)
    (h : trimHereTabs a = ByteArray.empty) :
    trimHereTabs (a ++ b) = trimHereTabs b := by
  have tabs : a.size ≤ hereTabEnd a 0 := by
    simpa [trimHereTabs, ByteArray.extract_eq_empty_iff] using h
  have left := (hereTabEnd_iff (src := a) (pos := 0) (by omega)).mp rfl
  have right := (hereTabEnd_iff (src := b) (pos := 0) (by omega)).mp rfl
  have after (i : Nat) : (a ++ b)[a.size + i]? = b[i]? := by
    by_cases hi : i < b.size
    · rw [getElem?_pos b i hi, getElem?_pos (a ++ b) _ (by simp [hi]),
        ByteArray.getElem_append_right (by omega)]
      simp
    · rw [getElem?_neg b i hi, getElem?_neg (a ++ b) _ (by simp [hi])]
  have endPos : hereTabEnd (a ++ b) 0 = a.size + hereTabEnd b 0 := by
    apply (hereTabEnd_iff (by omega)).mpr
    refine ⟨Nat.zero_le _, by simpa using right.2.1, fun i lo hi => ?_, ?_⟩
    · by_cases lt : i < a.size
      · rw [getElem?_pos (a ++ b) i (by simp; omega), ByteArray.getElem_append_left lt,
          ← getElem?_pos a i lt]
        exact left.2.2.1 i lo (by omega)
      · rw [← Nat.add_sub_of_le (Nat.le_of_not_lt lt), after]
        exact right.2.2.1 _ (Nat.zero_le _) (by omega)
    · rw [after]
      exact right.2.2.2
  unfold trimHereTabs
  rw [endPos, ByteArray.size_append, ByteArray.extract_append_size_add]

/-- In a here-string an unquoted colon also introduces a tilde prefix.
Keep the source position through continuations. A pattern arm ending
in a parenthesis or bar is still inside the same word. -/
private def hereTilde? (m : Mode) : P (Option WordPart) := do
  let s ← get
  let mut t := s.nextJoined
  let mut stem := ByteArray.empty
  for _ in [s.pos:s.src.size] do
    if nameChar t.char || ".+-".contains t.char then
      stem := stem.push t.char.toNat.toUInt8
      t := t.nextJoined
    else break
  let wordEnd := if m == .defaultWord then t.char == '}'
    else m != .pattern && boundary t && !t.processStart
  if "/:".contains t.char || wordEnd then
    set t
    return some (.tilde stem)
  return none

/-- A default operand inherits the outer quotes. In POSIX mode a
colon introduces another prefix in the here-string itself but not
in a default operand. Braces and patterns remain in the same word. -/
private inductive TildeContext where
  | ordinary | hereString | defaultWord | quoted
  deriving BEq

private def tildeContext (parent : TildeContext) (m : Mode) : TildeContext :=
  if m == .hereString then .hereString
  else if parent == .ordinary then .ordinary
  else if m == .quoted then .quoted
  else if m == .defaultWord && parent != .quoted then .defaultWord
  else if m == .defaultWord || m == .brace || m == .pattern || m == .bracket then parent
  else .ordinary

private def readPartsIn (parse : ReadList) : Nat → TildeContext → ReadParts
  | 0 => fun _ _ _ => depthError
  | fuel + 1 => fun inside m stops => do
    let ctx := tildeContext inside m
    let mut tildeStart := m == .hereString || (m == .defaultWord && ctx == .defaultWord)
    let afterColon := ctx == .hereString || (ctx == .defaultWord && !(← get).ctx.posix)
    let m := if m == .hereString then .normal
      else if m == .defaultWord && ctx == .quoted then .quotedDefault
      else m
    -- Pattern scans must not consume the closing brace of a default
    -- operand. Quotes and nested substitutions have their own stops.
    let bounded := m == .defaultWord || (m == .pattern && stops.contains '}')
    let read : ReadParts := fun mode ends =>
      let guardBrace := bounded && (mode == .bracket || mode == .pattern)
      readPartsIn parse fuel ctx mode (if guardBrace then ends.push '}' else ends)
    let mut ps : Array WordPart := #[]
    let mut start ← position
    -- Continuations contribute no input to a logical heredoc line. Every
    -- other part counts, including a parameter that may expand to nothing.
    let mut leading := true
    let mut depth := 0
    for _ in [:(← remaining)] do
      let s ← get
      if stopWord s m stops depth then break
      if s.char == '{' && !s.ctx.posix && (m == .normal || m == .brace) then
        if start < s.pos then ps := ps.push (.literal (s.src.extract start s.pos))
        ps := ps ++ (← braceParts read).toArray
        tildeStart := false
        start ← position
        continue
      if m == .hereStrip && leading && s.char == '\t' then
        if start < s.pos then ps := ps.push (.literal (s.src.extract start s.pos))
        start := hereTabEnd s.src s.pos
        set { s with pos := start }
        continue
      if (m == .arithmetic || m == .regex) && s.char == '(' then depth := depth + 1
      if (m == .arithmetic || m == .regex) && s.char == ')' then depth := depth - 1
      if m == .arithmetic && stops == "]" && s.char == '[' then depth := depth + 1
      if m == .arithmetic && stops == "]" && s.char == ']' then depth := depth - 1
      let part ← if tildeStart && s.char == '~' then hereTilde? m
        else part? parse read m (ctx == .ordinary && ps.isEmpty && start == s.pos)
      if let some part := part then
        -- Quoted, escaped and expanded colons cannot start a new prefix.
        tildeStart := match part with | .continuation => tildeStart | _ => false
        if start < s.pos then ps := ps.push (.literal (s.src.extract start s.pos))
        ps := ps.push part
        leading := match part with | .continuation => leading | _ => false
        start ← position
      else
        tildeStart := afterColon && s.char == ':'
        leading := s.char == '\n'
        advance
    if start < (← position) then ps := ps.push (.literal (← bytesFrom start))
    return ps.toList

def readParts (parse : ReadList) (fuel : Nat) : ReadParts :=
  readPartsIn parse fuel .ordinary

def word (read : ReadParts) (mode : Mode := .normal) (stops : String := "")
    (allowEmpty := false) : P Word := do
  let start ← position
  let ps ← read mode stops
  if !allowEmpty && start == (← position) then syntaxError "expected word"
  return ⟨← spanFrom start, ps⟩

end BashLean.Parser
