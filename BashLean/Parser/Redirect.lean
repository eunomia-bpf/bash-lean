import BashLean.Parser.Words
import BashLean.Parser.AnsiC

namespace BashLean.Parser
open BashLean.Syntax

private def unquote (ps : Parts) : P (ByteArray × Bool) := do
  let mut bytes := ByteArray.empty
  let mut quoted := false
  for part in ps do
    match part with
    | .literal b => bytes := bytes ++ b
    | .continuation => continue
    | .singleQuoted b => quoted := true; bytes := bytes ++ b
    | .escaped b => quoted := true; bytes := bytes.push b
    | .ansiCQuoted spelling =>
      quoted := true
      match decodeAnsiC spelling with
      | .ok b => bytes := bytes ++ b
      | .error why => unsupported why
    -- In the absence of a message catalog the localized spelling is unchanged.
    | .localized parts | .doubleQuoted parts =>
      quoted := true
      for inner in parts do
        match inner with
        | .literal b => bytes := bytes ++ b
        | .escaped b => bytes := bytes.push b
        | .continuation => continue
        | _ => unsupported "delimiter quoting"
    | _ => unsupported "delimiter quoting"
  return (bytes, quoted)

/-- Record headers in lexical order. On replay, use the body found at the
corresponding newline, even for a command that ended before that newline. -/
def hereHeader (read : ReadParts) (stripTabs : Bool) : P HereDoc := do
  let w ← word read .delimiter
  let (delim, quoted) ← unquote w.parts
  let s ← get
  let mut doc : HereDoc := ⟨stripTabs, w, delim, ⟨s.pos, 0⟩,
    if quoted then .literal ByteArray.empty else .expandable [], none⟩
  if s.replay then
    let some resolved := s.documents.find? (·.delimiterWord.span == w.span)
      | unsupported "unresolved heredoc header"
    doc := resolved
  set { s with pending := s.pending.push doc }
  return doc

private def continued (line : ByteArray) : Bool := Id.run do
  let mut odd := false
  for i in [:line.size] do
    if line[line.size - i - 1]! != 92 then break
    odd := !odd
  return odd

private def readDocument (read : ReadParts) (header : HereDoc) : P HereDoc := do
  let start ← position
  let expand := match header.body with | .expandable _ => true | _ => false
  let mut body := ByteArray.empty
  let mut term := none
  let mut lineStart := start
  let mut joined := ByteArray.empty
  for _ in [:(← remaining)] do
    if (← get).done then break
    if header.stripTabs then discard <| takeWhile (· == '\t')
    let line ← takeWhile (· != '\n')
    if (← get).backtick && line == (header.delimiter.push 96) then
      modify fun s => { s with pos := s.pos - 1 }
      term := some (← spanFrom lineStart)
      break
    let lf ← eat "\n"
    if lf && expand && continued line then
      joined := joined ++ line.extract 0 (line.size - 1)
      continue
    if joined ++ line == header.delimiter then
      term := some (← spanFrom lineStart)
      break
    if !expand then
      body := body ++ line
      if lf then body := body.push 10
    joined := ByteArray.empty
    lineStart ← position
  let after ← get
  let stop := (term.map Span.start).getD after.pos
  let mut content := HereBody.literal body
  if expand then
    -- Limit word scanning to the body while retaining absolute byte offsets.
    let initial := { after with src := after.src.extract 0 stop, pos := start }
    let scan := read (if header.stripTabs then .hereStrip else .here) ""
    set initial
    let mut ps ← scan
    let resolved ← get
    if !after.ctx.aliases.isEmpty && resolved.src != initial.src then
      unsupported "alias in heredoc substitution"
    -- A substitution in this body can itself queue documents. Outer replay
    -- jumps over the body, so attach those documents here, innermost first.
    if resolved.documents.size > after.documents.size then
      set { initial with documents := resolved.documents, replay := true }
      ps ← scan
    set { after with documents := resolved.documents }
    content := .expandable ps
  return { header with bodySpan := ⟨start, stop - start⟩, body := content, terminator := term }

def drain (read : ReadParts) : P Unit := do
  let queue := (← get).pending
  modify fun s => { s with pending := #[] }
  for header in queue do
    if (← get).replay then
      let stop := (header.terminator.map Span.stop).getD header.bodySpan.stop
      modify fun s => { s with pos := stop }
    else
      let doc ← readDocument read header
      modify fun s => { s with documents := s.documents.push doc }

def linebreak (read : ReadParts) : P Unit := do
  spaces
  for _ in [:(← remaining)] do
    if !(← eat "\n") then break
    drain read
    spaces

private def dupTarget (w : Word) : DupTarget Word := Id.run do
  let mut bytes := ByteArray.empty
  for part in w.parts do
    match part with
    | .literal b => bytes := bytes ++ b
    | .continuation => continue
    | _ => return .word w
  let some str := String.fromUTF8? bytes | return .word w
  if let some n := str.toNat? then return .copy n
  if str.endsWith "-" then
    if let some n := (str.dropEnd 1).toString.toNat? then return .move n
  return .word w

def redirect? (read : ReadParts) : P (Option Redirection) := do
  let s ← get
  let some (fd, op, len) := s.redir? | return none
  advance len
  spaces
  -- After a duplication operator, a number belongs to that operator
  -- even if immediately followed by another redirect, as in 2>&1>file.
  let dup := op == ">&" || op == "<&"
  if dup && (← peek) == '-' then
    advance
    let dir := if op == ">&" then Direction.output else .input
    return some ⟨← spanFrom s.pos, fd, .dup dir .close⟩
  if !(dup && (← peek).isDigit) && (← get).redir?.isSome then
    syntaxError "missing redirection operand"
  let value ← if op == "<<" || op == "<<-" then
      RedirOpF.hereDoc <$> hereHeader read (op == "<<-")
    else do
      let w ← word read
      match op with
      | ">" => pure (.file .write w)
      | "<" => pure (.file .read w)
      | ">>" => pure (.file .append w)
      | ">|" => pure (.file .clobber w)
      | "<>" => pure (.file .readWrite w)
      | "&>" | "&>>" => pure (.both (op == "&>>") w)
      | ">&" | "<&" => pure (.dup (if op == ">&" then .output else .input) (dupTarget w))
      | "<<<" => pure (.hereString w)
      | _ => unsupported "redirection"
  return some ⟨← spanFrom s.pos, fd, value⟩

end BashLean.Parser
