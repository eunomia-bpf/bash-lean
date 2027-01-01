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
  if let x :: xs := flags.toList then
    if ["", ";", "\n", "&", ")"].contains (← token) then return .prefixOnly ⟨x, xs⟩
  let first ← command parse read
  let mut rest := #[]
  for _ in [:(← remaining)] do
    spaces
    let k ← token
    if k != "|" && k != "|&" then break
    advance k.utf8ByteSize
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
    advance 2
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
    Except Diagnostic (Script × ByteArray) := do
  let initial : Cursor := { ctx, src }
  let run := lists ctx.maxDepth [] oneLine
  let (body, s) ← run.run initial
  let (body, s) ← if s.documents.isEmpty then pure (body, s)
    else run.run { initial with documents := s.documents, replay := true }
  if s.pos > s.src.size || (!oneLine && !s.done) then
    throw ⟨.error, s.pos, "invalid input boundary"⟩
  return (⟨s.src.extract 0 s.pos, body⟩, s.src.extract s.pos s.src.size)

private def checked (result : Except Diagnostic (Script × ByteArray)) : ParseResult :=
  match result with
  | .error e => .failed e
  | .ok (script, rest) =>
    if script.fragments?.isSome then .parsed script rest
    else .failed ⟨.error, 0, "invalid command spans"⟩

/-- Consume one complete input unit. The next call may change the alias
environment and parser modes before scanning the returned suffix. -/
def parseNext (ctx : ParseCtx) (src : ByteArray) : ParseResult :=
  checked (parseInput ctx src true)

/-- Parse the full buffer under a fixed context, without running commands. -/
def parseScript (ctx : ParseCtx) (src : ByteArray) : ParseResult :=
  checked (parseInput ctx src false)

private theorem checked_lossless {result : Except Diagnostic (Script × ByteArray)}
    {s : Script} {rest : ByteArray} (h : checked result = .parsed s rest) :
    ∃ fs, fs.filterMap Fragment.node? = s.body.commands ∧ render fs = s.source := by
  unfold checked at h
  split at h
  · cases h
  · split at h
    · rename_i hsome
      cases h
      obtain ⟨fs, hf⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨fs, s.fragments_lossless fs hf⟩
    · cases h

theorem parseNext_lossless {ctx : ParseCtx} {src : ByteArray}
    {s : Script} {rest : ByteArray} (h : parseNext ctx src = .parsed s rest) :
    ∃ fs, fs.filterMap Fragment.node? = s.body.commands ∧ render fs = s.source :=
  checked_lossless h

theorem parseScript_lossless {ctx : ParseCtx} {src : ByteArray}
    {s : Script} {rest : ByteArray} (h : parseScript ctx src = .parsed s rest) :
    ∃ fs, fs.filterMap Fragment.node? = s.body.commands ∧ render fs = s.source :=
  checked_lossless h

end BashLean.Parser
