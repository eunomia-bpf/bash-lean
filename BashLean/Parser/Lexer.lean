import BashLean.Syntax.Ast
import BashLean.Parser.AnsiC

/-! Byte-oriented shell token boundaries. Words are scanned in their grammar
context, since a nested substitution can itself contain a full command list. -/

namespace BashLean.Parser
open BashLean.Syntax

structure ParseCtx where
  aliases : List (String × String) := []
  posix : Bool := false
  extglob : Bool := false
  maxDepth : Nat := 128
  /-- Encoding used to decode `\u` / `\U` escapes in heredoc
  delimiters. Defaults to UTF-8, matching word expansion. A
  single-byte locale rejects code points above 127 in a
  delimiter instead of accepting the UTF-8 spelling. -/
  ansiLocale : AnsiCLocale := .utf8

inductive Problem where
  | error | incomplete | unsupported
  deriving BEq, Repr

structure Diagnostic where
  kind : Problem
  offset : Nat
  message : String
  deriving Repr

/-- Active substitutions end at byte offsets in the expanded input. -/
structure AliasRange where
  name : String
  stop : Nat
  nextWord : Bool

structure Cursor where
  ctx : ParseCtx
  src : ByteArray
  pos : Nat := 0
  backtick : Bool := false
  inBackquote : Bool := false
  active : List AliasRange := []
  pending : Array HereDoc := #[]
  documents : Array HereDoc := #[]
  replay : Bool := false
  escapedCloser : Bool := false

abbrev P := StateT Cursor (Except Diagnostic)

def failAt {α : Type} (kind : Problem) (msg : String) : P α := do
  throw ⟨kind, (← get).pos, msg⟩

def unsupported {α : Type} (msg : String) : P α := failAt .unsupported msg

def Cursor.done (s : Cursor) : Bool := s.pos >= s.src.size

def syntaxError {α : Type} (msg : String) : P α := do
  failAt (if (← get).done then .incomplete else .error) msg

def depthError {α : Type} : P α := unsupported "nesting limit"

def position : P Nat := return (← get).pos
def remaining : P Nat := return (← get).src.size - (← position)

def Cursor.char (s : Cursor) (n : Nat := 0) : Char :=
  Char.ofNat (s.src[s.pos + n]?.getD 0).toNat

def peek (n : Nat := 0) : P Char := return (← get).char n

def advance (n : Nat := 1) : P Unit :=
  modify fun s => { s with pos := s.pos + n }

def spanFrom (i : Nat) : P Span := return ⟨i, (← position) - i⟩
def bytesFrom (i : Nat) : P ByteArray := return (← get).src.extract i (← position)

def takeWhile (test : Char → Bool) : P ByteArray := do
  let s ← get
  let mut endPos := s.pos
  for i in [s.pos:s.src.size] do
    if !test (Char.ofNat s.src[i]!.toNat) then break
    endPos := i + 1
  modify fun t => { t with pos := endPos }
  return s.src.extract s.pos endPos

def Cursor.starts (s : Cursor) (str : String) : Bool := Id.run do
  let b := str.toUTF8
  for i in [:b.size] do
    if s.src[s.pos + i]? != some b[i]! then return false
  return true

def eat (str : String) : P Bool := do
  if !(← get).starts str then return false
  advance str.utf8ByteSize
  return true

def expect (str : String) : P Unit := do
  if !(← eat str) then syntaxError s!"expected {str}"

def blank (c : Char) := c == ' ' || c == '\t'
def nameStart (c : Char) := c.isAlpha || c == '_'
def nameChar (c : Char) := nameStart c || c.isDigit
def metaChar (c : Char) := "\n;|&()<>".contains c

/-- The closing backtick of a substitution opened through an enclosing
backquote is itself escaped in the source. -/
def Cursor.atBacktick (s : Cursor) : Bool :=
  s.backtick && (if s.escapedCloser then s.starts "\\`" else s.char == '`')

def boundary (s : Cursor) :=
  s.done || blank (s.char) || metaChar (s.char) || s.atBacktick

/-- Skip trivia only between tokens. A newline can trigger deferred bodies. -/
def spaces : P Unit := do
  for _ in [:(← remaining)] do
    if blank (← peek) then discard <| takeWhile blank
    else if ← eat "\\\n" then continue
    else
      if (← peek) == '#' then discard <| takeWhile (· != '\n')
      break

def redirOps := ["&>>", "<<<", "<<-", "&>", "<<", ">>", "<&", ">&", ">|", "<>", "<", ">"]

theorem Cursor.pos_lt_of_char {s : Cursor} (h : s.char ≠ '\x00') : s.pos < s.src.size := by
  apply Decidable.byContradiction
  intro out
  apply h
  unfold Cursor.char
  rw [Nat.add_zero, getElem?_neg s.src s.pos out]
  rfl

/-- Backslash-newline disappears before unquoted token recognition. Keep
the physical position so that spans still address the original buffer. -/
def Cursor.skipJoins (s : Cursor) (backquoted : Bool) : Cursor :=
  if _slash : s.char = '\\' then
    if s.char 1 == '\n' then
      Cursor.skipJoins { s with pos := s.pos + 2 } backquoted
    else if backquoted && s.char 1 == '\\' && s.char 2 == '\n' then
      -- The enclosing backquote decodes a pair to one backslash,
      -- which then joins the newline in the inner command.
      Cursor.skipJoins { s with pos := s.pos + 3 } backquoted
    else s
  else s
termination_by s.src.size - s.pos
decreasing_by
  all_goals
    have := Cursor.pos_lt_of_char (s := s) (by rw [_slash]; decide)
    omega

/-- Zero or more source continuations, possibly ending before another
continuation. The second spelling requires an enclosing backquote. -/
inductive Cursor.Joins (b : Bool) : Cursor → Cursor → Prop where
  | refl (s) : Joins b s s
  | single {s t : Cursor} (slash : s.char = '\\') (lf : s.char 1 = '\n')
      (tail : Joins b { s with pos := s.pos + 2 } t) : Joins b s t
  | double {s t : Cursor} (outer : b = true) (slash : s.char = '\\')
      (next : s.char 1 = '\\') (lf : s.char 2 = '\n')
      (tail : Joins b { s with pos := s.pos + 3 } t) : Joins b s t

theorem Cursor.joins_skipJoins (s : Cursor) (b : Bool) : Joins b s (s.skipJoins b) := by
  fun_induction Cursor.skipJoins s b
  · apply Joins.single <;> simp_all
  · apply Joins.double <;> simp_all
  · exact .refl _
  · exact .refl _

theorem Cursor.Joins.skipJoins {s t : Cursor} {b : Bool} (h : Joins b s t)
    (stop : t.char ≠ '\\') : s.skipJoins b = t := by
  induction h with
  | refl => rw [Cursor.skipJoins, dite_eq_right stop]
  | single slash lf _ ih =>
    rw [Cursor.skipJoins]
    simp [slash, lf, ih stop]
  | double outer slash next lf _ ih =>
    rw [Cursor.skipJoins]
    subst b
    simp [slash, next, lf, ih stop]

theorem Cursor.Joins.frame {s t : Cursor} {b : Bool} (h : Joins b s t) :
    s.pos ≤ t.pos ∧ t = { s with pos := t.pos } := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, rfl⟩
  | single _ _ _ ih | double _ _ _ _ _ ih =>
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) ih.1, ih.2⟩

def Cursor.skipContinuations (s : Cursor) : Cursor := s.skipJoins s.inBackquote

def Cursor.nextJoined (s : Cursor) : Cursor :=
  Cursor.skipContinuations { s with pos := s.pos + 1 }

theorem Cursor.joins_nextJoined (s : Cursor) :
    Joins s.inBackquote { s with pos := s.pos + 1 } s.nextJoined :=
  Cursor.joins_skipJoins _ _

def Cursor.joinedEnd? (s : Cursor) (str : String) : Option Nat := Id.run do
  let b := str.toUTF8
  let mut t := s
  for i in [:b.size] do
    if i > 0 then t := t.skipContinuations
    if t.src[t.pos]? != some b[i]! then return none
    t := { t with pos := t.pos + 1 }
  return some t.pos

def Cursor.scanJoined (s : Cursor) (test : Char → Bool) : ByteArray × Cursor := Id.run do
  let mut t := s
  let mut bytes := ByteArray.empty
  for _ in [s.pos:s.src.size] do
    if t.done || !test t.char then break
    bytes := bytes.push t.src[t.pos]!
    t := t.nextJoined
  return (bytes, t)

def takeJoinedWhile (test : Char → Bool) : P ByteArray := do
  let (bytes, t) := (← get).scanJoined test
  set t
  return bytes

def eatJoined (str : String) : P Bool := do
  let some pos := (← get).joinedEnd? str | return false
  modify fun s => { s with pos }
  return true

def Cursor.processStart (s : Cursor) :=
  (s.char == '<' || s.char == '>') && !s.ctx.posix && s.nextJoined.char == '('

def Cursor.operator (s : Cursor) : Option String := Id.run do
  if s.done || s.processStart then return none
  if s.atBacktick then return some "`"
  if !metaChar s.char then return none
  return (redirOps ++ [";;&", ";;", ";&", "&&", "||", "|&", ";", "&", "|", "(", ")", "\n"]).find?
    fun op => (s.joinedEnd? op).isSome

/-- A keyword must be a whole, unquoted token. Empty denotes EOF and the
sentinel denotes a word with non-keyword spelling. -/
def Cursor.token (s : Cursor) : String := Id.run do
  if s.done then return ""
  if let some op := s.operator then return op
  let (bytes, t) := s.scanJoined fun c => !blank c && !metaChar c && !"'\"\\$`".contains c
  if t.processStart || !boundary t then return "<word>"
  return (String.fromUTF8? bytes).getD "<word>"

def token : P String := return (← get).token

def accept (k : String) : P Bool := do
  let s ← get
  let some pos := s.joinedEnd? k | return false
  if s.token != k then return false
  set { s with pos }
  return true

def requireToken (k : String) : P Unit := do
  if !(← accept k) then syntaxError s!"expected {k}"

def Cursor.redir? (s : Cursor) : Option (FdSource × String × Nat) := Id.run do
  let mut t := s
  let mut fd := FdSource.implicitFd
  if s.char.isDigit then
    let mut n := 0
    for _ in [s.pos:s.src.size] do
      if !t.char.isDigit then break
      n := n * 10 + t.char.toNat - '0'.toNat
      t := t.nextJoined
    fd := .number n
  else if s.char == '{' && nameStart s.nextJoined.char then
    let (name, u) := s.nextJoined.scanJoined nameChar
    if u.char != '}' then return none
    fd := .variable name
    t := u.nextJoined
  if t.pos != s.pos && t.char == '&' then return none
  let some op := t.operator | return none
  if !redirOps.contains op then return none
  let some stop := t.joinedEnd? op | return none
  return some (fd, op, stop - s.pos)

/-- Replace just an eligible token, retaining recursion guards across chains.
The caller supplies the current alias environment for each complete input. -/
def expandAlias (commandPosition : Bool) : P Unit := do
  if (← get).ctx.aliases.isEmpty then return
  let mut eligible := commandPosition
  for _ in [:(← get).ctx.aliases.length + 1] do
    let s ← get
    let (expired, active) := s.active.partition (·.stop ≤ s.pos)
    modify fun t => { t with active }
    unless eligible || expired.any (·.nextWord) do return
    eligible := true
    let key := s.token
    if key == "<word>" || key.isEmpty || s.operator.isSome ||
        active.any (·.name == key) then return
    let some value := s.ctx.aliases.lookup key | return
    let stop := s.pos + value.utf8ByteSize
    let some tailPos := s.joinedEnd? key | return
    let src := s.src.extract 0 s.pos ++ value.toUTF8 ++ s.src.extract tailPos s.src.size
    let outer := active.map fun a => { a with stop := a.stop - tailPos + stop }
    let more := value.endsWith " " || value.endsWith "\t"
    set { s with src, active := ⟨key, stop, more⟩ :: outer }
    spaces

end BashLean.Parser
