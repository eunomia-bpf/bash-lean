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

/-- Bind one header and append the resulting document to the current queue.
Nested substitutions may have added unrelated entries to the replay table. -/
def enqueueHereDoc (header : HereDoc) : P HereDoc := fun s =>
  let found := if s.replay then
      s.documents.find? (·.delimiterWord.span == header.delimiterWord.span)
    else some header
  match found with
  | none => unsupported "unresolved heredoc header" s
  | some doc => .ok (doc, { s with pending := s.pending.push doc })

/-- Record headers in lexical order. On replay, use the body found at the
corresponding newline, even for a command that ended before that newline. -/
def hereHeader (read : ReadParts) (stripTabs : Bool) : P HereDoc := do
  let w ← word read .delimiter
  let (delim, quoted) ← unquote w.parts
  let s ← get
  enqueueHereDoc ⟨stripTabs, w, delim, ⟨s.pos, 0⟩,
    if quoted then .literal ByteArray.empty else .expandable [], none⟩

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
      let w ← word read (if op == "<<<" then .hereString else .normal)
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

private theorem enqueueHereDocs_cons_iff {s t : Cursor} {header : HereDoc}
    {headers docs : List HereDoc} :
    ((header :: headers).mapM enqueueHereDoc).run s = .ok (docs, t) ↔
      ∃ d ds, docs = d :: ds ∧
        (if s.replay then s.documents.find? (·.delimiterWord.span == header.delimiterWord.span)
         else some header) = some d ∧
        (headers.mapM enqueueHereDoc).run { s with pending := s.pending.push d } = .ok (ds, t) := by
  rw [List.mapM_cons, StateT.run_bind, StateT.run]
  simp only [enqueueHereDoc]
  generalize (if s.replay then s.documents.find? (·.delimiterWord.span == header.delimiterWord.span)
    else some header) = found
  cases found with
  | none =>
    simp
    intro h
    contradiction
  | some d =>
    change ((headers.mapM enqueueHereDoc >>= fun ds => pure (d :: ds)).run
      { s with pending := s.pending.push d }) = _ ↔ _
    rw [StateT.run_bind]
    simp only [Option.some.injEq, and_left_comm (a := docs = _), exists_and_left, exists_eq_left']
    cases (headers.mapM enqueueHereDoc).run { s with pending := s.pending.push d } with
    | error => simp [bind, Except.bind]
    | ok result =>
      obtain ⟨ds, out⟩ := result
      simp [bind, Except.bind, pure, StateT.pure, Except.pure, StateT.run, eq_comm]
      simp only [and_left_comm (a := docs = _), exists_eq_left']

/-- The first pass records the headers in encounter order, before any
document body is read. -/
theorem enqueueHereDocs_collect {s : Cursor} (collect : s.replay = false)
    (headers : List HereDoc) :
    (headers.mapM enqueueHereDoc).run s =
      .ok (headers, { s with pending := s.pending ++ headers.toArray }) := by
  induction headers generalizing s with
  | nil => simp [StateT.run_pure]; rfl
  | cons header headers ih =>
    refine enqueueHereDocs_cons_iff.mpr ⟨header, headers, rfl, by simp [collect], ?_⟩
    rw [List.toArray_cons, ← Array.append_assoc, ← Array.push_eq_append]
    exact ih (s := { s with pending := s.pending.push header }) collect

/-- Exact replay, including tables with conflicting entries. The output
has the input header spans in order, each document is the first table entry
at its span, and the queue gains exactly the returned documents. -/
theorem enqueueHereDocs_replay_iff {s t : Cursor} {headers docs : List HereDoc}
    (replay : s.replay = true) :
    (headers.mapM enqueueHereDoc).run s = .ok (docs, t) ↔
      headers.map (·.delimiterWord.span) = docs.map (·.delimiterWord.span) ∧
      (∀ d ∈ docs, ∃ before after : Array HereDoc, s.documents = before.push d ++ after ∧
        ∀ x ∈ before, x.delimiterWord.span ≠ d.delimiterWord.span) ∧
      t = { s with pending := s.pending ++ docs.toArray } := by
  induction headers generalizing docs s with
  | nil =>
    rw [List.mapM_nil, StateT.run_pure]
    change Except.ok (ε := Diagnostic) ([], s) = _ ↔ _
    cases docs <;> simp
    exact eq_comm
  | cons header headers ih =>
    rw [enqueueHereDocs_cons_iff, ite_eq_left replay]
    cases docs with
    | nil => simp
    | cons d docs =>
      simp only [List.cons.injEq, and_assoc, exists_and_left, exists_eq_left']
      simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons]
      have first :
          s.documents.find? (·.delimiterWord.span == header.delimiterWord.span) = some d ↔
          header.delimiterWord.span = d.delimiterWord.span ∧
          ∃ before after : Array HereDoc, s.documents = before.push d ++ after ∧
            ∀ x ∈ before, x.delimiterWord.span ≠ d.delimiterWord.span := by
        rw [Array.find?_eq_some_iff_append]
        by_cases same : header.delimiterWord.span = d.delimiterWord.span
        · simp [same]
        · simp [same, Ne.symm same]
      have rest := ih (s := { s with pending := s.pending.push d }) (docs := docs) replay
      rw [List.toArray_cons, ← Array.append_assoc, ← Array.push_eq_append]
      rw [← and_assoc, and_and_and_comm, ← first, and_assoc]
      rw [and_assoc, ← rest]

private theorem find_unique_document {documents : Array HereDoc} {doc : HereDoc}
    (present : doc ∈ documents)
    (unique : ∀ d ∈ documents, d.delimiterWord.span = doc.delimiterWord.span → d = doc) :
    documents.find? (·.delimiterWord.span == doc.delimiterWord.span) = some doc := by
  cases h : documents.find? (·.delimiterWord.span == doc.delimiterWord.span) with
  | none => exact absurd (by simp) (Array.find?_eq_none.mp h doc present)
  | some d =>
    have same := Array.find?_some h
    exact congrArg some (unique d (Array.mem_of_find?_eq_some h) (eq_of_beq same))

/-- A single replay step returns and queues the document identified by
this header's span, leaving all other cursor fields unchanged. -/
theorem enqueueHereDoc_replay {s : Cursor} {header doc : HereDoc}
    (replay : s.replay = true) (present : doc ∈ s.documents)
    (span : header.delimiterWord.span = doc.delimiterWord.span)
    (unique : ∀ d ∈ s.documents, d.delimiterWord.span = doc.delimiterWord.span → d = doc) :
    (enqueueHereDoc header).run s = .ok (doc, { s with pending := s.pending.push doc }) := by
  simp [StateT.run, enqueueHereDoc, replay, span, find_unique_document present unique]

/-- Replaying headers from one scope returns the resolved documents in
header order and appends them after any pending documents. Only header
spans must identify documents in the table. Delimiter text may repeat. -/
theorem enqueueHereDocs_replay {s : Cursor} {headers docs : List HereDoc}
    (replay : s.replay = true)
    (spans : headers.map (·.delimiterWord.span) = docs.map (·.delimiterWord.span))
    (present : ∀ d ∈ docs, d ∈ s.documents)
    (unique : ∀ d ∈ docs, ∀ other ∈ s.documents,
      other.delimiterWord.span = d.delimiterWord.span → other = d) :
    (headers.mapM enqueueHereDoc).run s =
      .ok (docs, { s with pending := s.pending ++ docs.toArray }) := by
  refine (enqueueHereDocs_replay_iff replay).mpr ⟨spans, ?_, rfl⟩
  intro d hd
  have found := find_unique_document (present d hd) (unique d hd)
  simpa using (Array.find?_eq_some_iff_append.mp found).2

/-- Replay consumes the pending queue without reading bodies again. The
last queued document sets the resume position, even at EOF without a
terminator. An empty queue leaves the position unchanged. -/
theorem drain_replay {s : Cursor} (read : ReadParts) (replay : s.replay = true) :
    (drain read).run s = .ok ((), { s with
      pending := #[]
      pos := (s.pending.back?.map fun d =>
        (d.terminator.map Span.stop).getD d.bodySpan.stop).getD s.pos }) := by
  let stop (d : HereDoc) := (d.terminator.map Span.stop).getD d.bodySpan.stop
  suffices loop : ∀ (docs : List HereDoc) (pos : Nat),
      (drain read).run { s with pending := docs.toArray, pos } =
        .ok ((), { s with pending := #[], pos := (docs.getLast?.map stop).getD pos }) by
    simpa [stop] using loop s.pending.toList s.pos
  intro docs
  induction docs with
  | nil => intro pos; rfl
  | cons d ds ih =>
    intro pos
    have step : (drain read).run { s with pending := (d :: ds).toArray, pos } =
        (drain read).run { s with pending := ds.toArray, pos := stop d } := by
      simp only [drain, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind,
        List.forIn_toArray, List.forIn_cons, replay, ↓reduceIte, StateT.run_pure, stop]
    rw [step, ih, List.getLast?_cons]
    cases ds.getLast? <;> rfl

/-- After replaying a nonempty sequence, draining at the newline resumes
after the last resolved document, regardless of earlier pending entries. -/
theorem drain_after_replay {s t : Cursor} {headers docs : List HereDoc} {last : HereDoc}
    (read : ReadParts) (replay : s.replay = true)
    (bound : (headers.mapM enqueueHereDoc).run s = .ok (docs, t))
    (finalDoc : docs.getLast? = some last) (pos : Nat) :
    (drain read).run { t with pos } = .ok ((), { s with
      pending := #[]
      pos := (last.terminator.map Span.stop).getD last.bodySpan.stop }) := by
  obtain ⟨_, _, rfl⟩ := (enqueueHereDocs_replay_iff replay).mp bound
  rw [drain_replay]
  · simp [Array.back?_append, finalDoc]
  · exact replay

end BashLean.Parser
