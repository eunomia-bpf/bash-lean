import BashLean.Parser.Command
import BashLean.Syntax.Properties

namespace BashLean.Parser
open BashLean.Syntax

def pipeline (parse : ReadList) (read : ReadParts) : P Pipeline := do
  let mut flags := #[]
  for _ in [:(← remaining)] do
    if ← accept "!" then flags := flags.push PipelinePrefix.negate
    else if ← accept "time" then
      spaces
      let format ← accept "-p"
      spaces
      let endOpts ← accept "--"
      flags := flags.push (.time format endOpts)
    else break
    spaces
  -- A bare `!` / `time` prefix is a complete pipeline only at a list
  -- terminator: end of input, `;` or a newline. Before `&` or `)` the
  -- prefix still needs a command, so fall through and let `command`
  -- reject the bare operator, as GNU Bash does for `! &`, `(!)` and
  -- `(time)`.
  if let x :: xs := flags.toList then
    if ["", ";", "\n"].contains (← token) then return .prefixOnly ⟨x, xs⟩
  let first ← command parse read
  let mut rest := #[]
  for _ in [:(← remaining)] do
    spaces
    let k ← token
    if k != "|" && k != "|&" then break
    requireToken k
    linebreak read
    rest := rest.push (if k == "|" then PipeOp.stdout else .stdoutAndStderr, ← command parse read)
  return .commands flags.toList first rest.toList

def andOr (parse : ReadList) (read : ReadParts) : P AndOr := do
  let first ← pipeline parse read
  let mut rest := #[]
  for _ in [:(← remaining)] do
    spaces
    let k ← token
    if k != "&&" && k != "||" then break
    requireToken k
    linebreak read
    rest := rest.push (if k == "&&" then LogicOp.andThen else .orElse, ← pipeline parse read)
  return ⟨first, rest.toList⟩

/-- Recursive calls descend into a compound command or a substitution.
Sequential chains and words do not consume nesting depth. -/
def lists : Nat → ReadList
  | 0 => fun _ _ => depthError
  | fuel + 1 => fun stops oneLine => do
    let read := readParts (lists fuel) (← get).ctx.maxDepth
    let mut chains := #[]
    linebreak read
    for _ in [:(← remaining) + 1] do
      -- Recheck the list boundary when an alias removes a whole command.
      expandAlias true
      if (← peek) == '\n' then
        if oneLine then
          advance
          drain read
          return ⟨chains.toList, none⟩
        linebreak read
        continue
      let s ← get
      if s.done then
        if !stops.isEmpty then syntaxError "unterminated command list"
        drain read
        return ⟨chains.toList, none⟩
      if stops.contains s.token then
        if chains.isEmpty && !stops.contains ";;" && ![")", "`"].contains s.token then
          syntaxError "empty command list"
        return ⟨chains.toList, none⟩
      let chain ← andOr (lists fuel) read
      spaces
      let k ← token
      if ![";", "\n", "&"].contains k then
        if k.isEmpty && stops.isEmpty then
          drain read
          return ⟨chains.toList, some chain⟩
        if stops.contains k then
          let compoundEnd := match chain.pipelines.getLast?.bind (·.stages.getLast?) with
            | some ⟨_, .compound ..⟩ | some ⟨_, .function ..⟩ => true
            | _ => false
          if compoundEnd || [")", "`", ";;", ";&", ";;&"].contains k then
            return ⟨chains.toList, some chain⟩
        syntaxError "expected command separator"
      let sep := if k == ";" then Separator.semicolon else if k == "&" then .background else .newline
      advance
      chains := chains.push (chain, sep)
      if sep == .newline then drain read
      else spaces
      if oneLine then
        if sep == .newline then return ⟨chains.toList, none⟩
        if ← eat "\n" then
          drain read
          return ⟨chains.toList, none⟩
      linebreak read
    unsupported "alias expansion exceeded input budget"

inductive ParseResult where
  | parsed (script : Script) (rest : ByteArray)
  | failed (diagnostic : Diagnostic)

/-- Reuse the same grammar to attach deferred documents once their ranges
are known. The common case without heredocs needs only the first traversal. -/
private def parseInput (ctx : ParseCtx) (src : ByteArray) (oneLine : Bool) :
    Except Diagnostic (CommandList × Cursor) := do
  let initial : Cursor := { ctx, src }
  let run := lists ctx.maxDepth [] oneLine
  let (body, s) ← run.run initial
  let (body, s) ← if s.documents.isEmpty then pure (body, s)
    else run.run { initial with documents := s.documents, replay := true }
  if s.pos > s.src.size || (!oneLine && !s.done) then
    throw ⟨.error, s.pos, "invalid input boundary"⟩
  return (body, s)

private def checked (script : Script) (rest : ByteArray) : ParseResult :=
  if script.fragments?.isSome then .parsed script rest
  else .failed ⟨.error, 0, "invalid command spans"⟩

/-- Consume one complete input unit. The next call may change the alias
environment and parser modes before scanning the returned suffix. -/
def parseNext (ctx : ParseCtx) (src : ByteArray) : ParseResult :=
  match parseInput ctx src true with
  | .error e => .failed e
  | .ok (body, c) =>
    let b := if ctx.aliases.isEmpty then src else c.src
    checked ⟨b.extract 0 c.pos, body⟩ (b.extract c.pos b.size)

/-- Parse the full buffer under a fixed context, without running commands. -/
def parseScript (ctx : ParseCtx) (src : ByteArray) : ParseResult :=
  match parseInput ctx src false with
  | .error e => .failed e
  | .ok (body, c) =>
    checked ⟨if ctx.aliases.isEmpty then src else c.src, body⟩ ByteArray.empty

private theorem checked_lossless {input s : Script} {suffixBytes rest : ByteArray}
    (h : checked input suffixBytes = .parsed s rest) :
    s = input ∧ rest = suffixBytes ∧ OrderedSpans s.source.size 0 s.body.commands ∧
    ∃ fs, fs.filterMap Fragment.node? = s.body.commands ∧ render fs = s.source := by
  unfold checked at h
  split at h
  · rename_i hsome
    cases h
    obtain ⟨fs, hf⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨rfl, rfl, (fragmentsFrom_isSome _ _ _).mp hsome, fs, input.fragments_lossless fs hf⟩
  · cases h

/-- The command spans are ordered, disjoint and in bounds, even when
aliases changed the buffer. This concerns the returned source. -/
theorem parseNext_ordered {ctx : ParseCtx} {src : ByteArray} {s : Script} {rest : ByteArray}
    (h : parseNext ctx src = .parsed s rest) :
    OrderedSpans s.source.size 0 s.body.commands := by
  unfold parseNext at h
  split at h
  · cases h
  · exact (checked_lossless h).2.2.1

theorem parseScript_ordered {ctx : ParseCtx} {src : ByteArray} {s : Script} {rest : ByteArray}
    (h : parseScript ctx src = .parsed s rest) :
    OrderedSpans s.source.size 0 s.body.commands := by
  unfold parseScript at h
  split at h
  · cases h
  · exact (checked_lossless h).2.2.1

/-- Without alias rewriting, the fragments and unconsumed bytes recover the
entire original input, including trivia and deferred documents. -/
theorem parseNext_lossless {ctx : ParseCtx} {src : ByteArray} (ha : ctx.aliases = [])
    {s : Script} {rest : ByteArray} (h : parseNext ctx src = .parsed s rest) :
    ∃ fs, fs.filterMap Fragment.node? = s.body.commands ∧ render fs ++ rest = src := by
  unfold parseNext at h
  split at h
  · cases h
  · obtain ⟨rfl, rfl, _, fs, nodes, bytes⟩ := checked_lossless h
    refine ⟨fs, nodes, ?_⟩
    rw [bytes]
    simp [ha, ByteArray.extract_zero_max_size]

theorem parseScript_lossless {ctx : ParseCtx} {src : ByteArray} (ha : ctx.aliases = [])
    {s : Script} {rest : ByteArray} (h : parseScript ctx src = .parsed s rest) :
    rest = ByteArray.empty ∧
    ∃ fs, fs.filterMap Fragment.node? = s.body.commands ∧ render fs = src := by
  unfold parseScript at h
  split at h
  · cases h
  · obtain ⟨rfl, rfl, _, fs, nodes, bytes⟩ := checked_lossless h
    exact ⟨rfl, fs, nodes, by simpa [ha] using bytes⟩

end BashLean.Parser
