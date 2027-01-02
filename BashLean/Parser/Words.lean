import BashLean.Parser.Lexer

namespace BashLean.Parser
open BashLean.Syntax

abbrev Parts := List WordPart
abbrev ReadList := List String → Bool → P CommandList

inductive Mode where
  | normal | hereString | quoted | delimiterQuote | here | hereStrip | arithmetic | operand | defaultWord
  | quotedDefault | delimiter | regex | testPattern | pattern | bracket | brace | casePattern
  | conditional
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
    modify Cursor.skipContinuations
    let longest ← eat (String.singleton c)
    return .ok (.remove (if c == '#' then .start else .finish) longest (← read .operand "}"))
  if ← eat "/" then
    -- At most one of these belongs to the operator. Without `do`, all three
    -- reads would run.
    modify Cursor.skipContinuations
    let mode ← do
      if ← eat "/" then pure ReplaceMode.all
      else if ← eat "#" then pure (.anchored .start)
      else if ← eat "%" then pure (.anchored .finish)
      else pure .first
    -- In `${NAME///x}`, the third slash is the first byte of the pattern.
    if mode == .all then modify Cursor.skipContinuations
    let slash ← if mode == .all then eat "/" else pure false
    let pat ← read .operand "/}"
    let pat := if slash then .literal "/".toUTF8 :: pat else pat
    let repl ← if ← eat "/" then some <$> read .operand "}" else pure none
    return .ok (.replace mode pat repl)
  if c == '^' || c == ',' || c == '~' then
    advance
    modify Cursor.skipContinuations
    let all ← eat (String.singleton c)
    let pat ← read .casePattern "}"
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

/-- Recognize an extended pattern operator and its opening parenthesis
in the logical word. The caller decides whether patterns are enabled. -/
def globStart? (s : Cursor) : Option GlobOp :=
  (globOp? s.char).filter fun _ => s.nextJoined.char == '('

theorem globStart?_iff {s : Cursor} {op : GlobOp} :
    globStart? s = some op ↔ globOp? s.char = some op ∧
      ∃ t, Cursor.Joins s.inBackquote { s with pos := s.pos + 1 } t ∧ t.char = '(' := by
  simp only [globStart?, Option.filter_eq_some_iff, beq_iff_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨s.nextJoined, s.joins_nextJoined, h⟩
  · rintro ⟨t, steps, paren⟩
    have eq : s.nextJoined = t := steps.skipJoins (by rw [paren]; decide)
    rw [eq, paren]

def extglobBody (read : ReadParts) (op : GlobOp) (stops : String) : P WordPart := do
  let first ← read .pattern "|)"
  let mut rest := #[]
  for _ in [:(← remaining)] do
    if !(← eat "|") then break
    rest := rest.push (← read .pattern "|)")
  let c ← peek
  if "/}]".contains c && stops.contains c then
    return .unclosedExtglob op ⟨first, rest.toList⟩
  expect ")"
  return .extglob op ⟨first, rest.toList⟩

def extglob (read : ReadParts) (op : GlobOp) (stops : String := "") : P WordPart := do
  modify Cursor.nextJoined
  advance
  extglobBody read op stops

/-- Even across an arbitrary run of joins, enter the pattern body
just past the first logical parenthesis. All other state is intact. -/
theorem extglob_run {s : Cursor} {op : GlobOp} (read : ReadParts)
    (h : globStart? s = some op) (stops : String := "") :
    ∃ t, Cursor.Joins s.inBackquote { s with pos := s.pos + 1 } t ∧ t.char = '(' ∧
      s.pos + 2 ≤ t.pos + 1 ∧ t.pos + 1 ≤ s.src.size ∧
      (extglob read op stops).run s = (extglobBody read op stops).run { s with pos := t.pos + 1 } := by
  obtain ⟨_, t, steps, paren⟩ := globStart?_iff.mp h
  have eq : s.nextJoined = t := steps.skipJoins (by rw [paren]; decide)
  have lt := Cursor.pos_lt_of_char (s := t) (by rw [paren]; decide)
  have frame : t = { s with pos := t.pos } := steps.frame.2
  have src := congrArg Cursor.src frame
  change t.src = s.src at src
  refine ⟨t, steps, paren, Nat.succ_le_succ steps.frame.1, by rw [← src]; exact lt, ?_⟩
  change (extglobBody read op stops).run { s.nextJoined with pos := s.nextJoined.pos + 1 } = _
  rw [eq, frame]

/-- Pattern arms, conditional pattern operands and case-conversion
patterns also accept extended patterns when the option is off: Bash
reads those positions as patterns regardless. Case conversion is
handled by recognising the extended node and failing closed on it,
not by modelling its matching. -/
def Mode.globEnabled (m : Mode) (ctx : ParseCtx) : Bool :=
  match m with
  | .pattern | .testPattern | .casePattern => true
  | .normal | .hereString | .operand | .defaultWord | .brace => ctx.extglob
  | .conditional => false
  | _ => false

/-- A plus may be part of a tilde prefix or begin an extended pattern.
Abandon the whole prefix when a pattern starts inside the proposed stem. -/
private def tildeStem? (patterns : Bool) (s : Cursor) (stem : ByteArray) :
    Option (ByteArray × Cursor) :=
  if patterns && (globStart? s).isSome then none
  else if _more : s.pos < s.src.size && (nameChar s.char || ".+-".contains s.char) then
    tildeStem? patterns s.nextJoined (stem.push s.char.toNat.toUInt8)
  else some (stem, s)
termination_by s.src.size - s.pos
decreasing_by
  have step : s.pos + 1 ≤ s.nextJoined.pos := s.joins_nextJoined.frame.1
  have src := congrArg Cursor.src s.joins_nextJoined.frame.2
  change s.nextJoined.src = s.src at src
  simp at _more
  rw [src]
  omega

/-- The caller selects sites, including colons in here-strings. The
end of a pattern arm is still inside the same here-string word. -/
def tilde? (m : Mode) (stops : String) : P (Option WordPart) := do
  let s ← get
  let some (stem, t) := tildeStem? (m.globEnabled s.ctx) s.nextJoined ByteArray.empty
    | return none
  let wordEnd := match m with
    | .operand | .defaultWord => stops.contains t.char
    | .regex => t.done || blank t.char || "\n)".contains t.char
    | .pattern => t.char == '}' && stops.contains '}'
    | .brace => stops.contains t.char || (boundary t && !t.processStart)
    | _ => boundary t && !t.processStart
  if "/:".contains t.char || wordEnd then
    set t
    return some (.tilde stem)
  return none

/-- A sequence of possible tilde stem bytes, with continuations
between logical bytes. The empty prefix covers a bare tilde. -/
inductive TildePrefix : Cursor → Cursor → Prop where
  | refl (s) : TildePrefix s s
  | step {s t : Cursor} (byte : nameChar s.char || ".+-".contains s.char)
      (tail : TildePrefix s.nextJoined t) : TildePrefix s t

private theorem tildeStem?_before_glob {s t : Cursor} {op : GlobOp}
    (prefixBytes : TildePrefix s t) (start : globStart? t = some op) (stem : ByteArray) :
    tildeStem? true s stem = none := by
  induction prefixBytes generalizing stem with
  | refl =>
    rw [tildeStem?]
    simp [start]
  | @step s t byte _ ih =>
    have lt := Cursor.pos_lt_of_char (s := s) (by
      intro h
      rw [h] at byte
      simp at byte
      revert byte
      decide)
    rw [tildeStem?]
    split
    · rfl
    · simp only [lt, decide_true, byte, Bool.and_self, ↓reduceDIte]
      exact ih start _

/-- A pattern after any candidate stem leaves the entire prefix
unconsumed. Joins are allowed on either side of the operator. -/
theorem tilde?_before_glob {m : Mode} {s t : Cursor} {op : GlobOp} (stops : String)
    (enabled : m.globEnabled s.ctx = true) (prefixBytes : TildePrefix s.nextJoined t)
    (start : globStart? t = some op) :
    (tilde? m stops).run s = .ok (none, s) := by
  simp only [tilde?, StateT.run_bind, StateT.run_get, pure_bind, enabled,
    tildeStem?_before_glob prefixBytes start]
  rfl

/-- A signed decimal integer spelling for a brace sequence: one
optional `+` or `-` followed by at least one ASCII digit, nothing
else. `String.toInt?` rejects a leading `+`, which GNU Bash accepts
(`{+1..3..+2}` expands to `1 3`), so the sign is checked here and the
original spelling is retained by the caller for rendering. -/
private def signedInt? (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    let asciiDigit (d : Char) : Bool := d.toNat ≤ 57 && 48 ≤ d.toNat
    let asciiDigits (ds : List Char) : Bool :=
      ds ≠ [] && ds.all asciiDigit
    ((c == '+' || c == '-') && asciiDigits cs) || asciiDigits (c :: cs)

private def sequence? (raw : ByteArray) : Option WordPart := do
  let str ← String.fromUTF8? raw
  let a :: b :: tail := str.splitOn ".." | none
  let valid := (signedInt? a && signedInt? b) ||
    (a.length == 1 && b.length == 1 && a.toList.all Char.isAlpha && b.toList.all Char.isAlpha)
  guard (valid && tail.length ≤ 1 && tail.all signedInt?)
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
    ((m == .normal || m == .testPattern || m == .conditional || m == .brace || m == .delimiter || m == .bracket) &&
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
def part? (parse : ReadList) (read : ReadParts) (m : Mode) (first : Bool)
    (stops : String := "") : P (Option WordPart) := do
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
  if first && c == '~' && m != .pattern then return ← tilde? m stops
  -- Pattern punctuation in a double-quoted default is literal. Leave
  -- quotes and substitutions visible to the quoted operand check.
  if m == .regex || m == .quotedDefault then return none
  if m.globEnabled s.ctx then
    if let some op := globStart? s then
      return some (← extglob read op stops)
  -- Inside `[[ ... ]]` a value operand is not a pattern: `*`, `?` and
  -- `[` stay literal bytes, as brace syntax already does in this mode.
  if m == .conditional && (c == '*' || c == '?' || c == '[') then
    advance
    return some (.escaped c.toNat.toUInt8)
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

/-- Outside a substitution pattern, an unmatched opener contributes
ordinary punctuation. Reuse its parts so nested substitutions are
read only once. The enclosing delimiter is still at the cursor. -/
private def pushPart (ps : Array WordPart) (s : Cursor) (stops : String)
    (part : WordPart) : Array WordPart := Id.run do
  let .unclosedExtglob op arms := part | return ps.push part
  if stops.contains '/' then return ps.push part
  let head : WordPart := match op with
    | .optional => WordPartF.question
    | .zeroOrMore => .star
    | _ => .literal (s.src.extract s.pos (s.pos + 1))
  let mut out := (ps.push head).push (.literal "(".toUTF8) ++ arms.first.toArray
  for arm in arms.rest do
    out := out.push (.literal "|".toUTF8) ++ arm.toArray
  return out

private def readPartsIn (parse : ReadList) : Nat → TildeContext → ReadParts
  | 0 => fun _ _ _ => depthError
  | fuel + 1 => fun inside m stops => do
    let ctx := tildeContext inside m
    let mut tildeStart := m == .hereString || (m == .defaultWord && ctx == .defaultWord)
    let afterColon := ctx == .hereString || (ctx == .defaultWord && !(← get).ctx.posix)
    let m := if m == .hereString then .normal
      else if m == .defaultWord && ctx == .quoted then .quotedDefault
      else m
    -- Pattern arms and brackets inherit the outer operand delimiters.
    -- Quotes and substitutions have their own delimiters.
    let bounded := m == .defaultWord || m == .operand || m == .pattern
    let read : ReadParts := fun mode ends =>
      let ends := if bounded && (mode == .bracket || mode == .pattern) then
          ends ++ String.ofList (stops.toList.filter (fun c => "/}]".contains c))
        else ends
      readPartsIn parse fuel ctx mode ends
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
      let part ← if tildeStart && s.char == '~' then
          -- A here-string retains brace punctuation as data.
          tilde? m (if m == .brace then "" else stops)
        else part? parse read m (ctx == .ordinary && ps.isEmpty && start == s.pos) stops
      if let some part := part then
        -- Quoted, escaped and expanded colons cannot start a new prefix.
        tildeStart := match part with | .continuation => tildeStart | _ => false
        if start < s.pos then ps := ps.push (.literal (s.src.extract start s.pos))
        ps := pushPart ps s stops part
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
