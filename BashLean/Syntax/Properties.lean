import BashLean.Syntax.Ast

/-! # Structural projections and lossless source recovery -/

namespace BashLean.Syntax

variable {cmd : Type}

/-! ## Syntactic order, before any expansion or execution -/

def SimplePartF.redirection? : SimplePartF cmd → Option (RedirectionF cmd)
  | .word _ | .assignment _ => none
  | .redirection r => some r

def redirections (parts : List (SimplePartF cmd)) : List (RedirectionF cmd) :=
  parts.filterMap SimplePartF.redirection?

theorem redirections_append (xs ys : List (SimplePartF cmd)) :
    redirections (xs ++ ys) = redirections xs ++ redirections ys := by
  simp [redirections]

/-- Every redirect keeps its position relative to all earlier and later ones. -/
theorem redirections_at (xs ys : List (SimplePartF cmd)) (r : RedirectionF cmd) :
    redirections (xs ++ .redirection r :: ys) =
      redirections xs ++ r :: redirections ys := by
  rw [redirections_append]
  simp [redirections, SimplePartF.redirection?]

/-- Only redirects belonging to this command. A function's body is deferred. -/
def Command.immediateRedirections : Command → List Redirection
  | .simple parts => redirections parts.toList
  | .compound _ rs => rs
  | .function .. | .coproc .. => []

def RedirectionF.hereDoc? (r : RedirectionF cmd) : Option (HereDocF cmd) :=
  match r.op with
  | .hereDoc doc => some doc
  | .file .. | .dup .. | .both .. | .hereString .. => none

/-- Heredocs are read in encounter order, including within a single command. -/
def hereDocs (rs : List (RedirectionF cmd)) : List (HereDocF cmd) :=
  rs.filterMap RedirectionF.hereDoc?

theorem hereDocs_append (xs ys : List (RedirectionF cmd)) :
    hereDocs (xs ++ ys) = hereDocs xs ++ hereDocs ys := by
  simp [hereDocs]

def HereDocF.expands (doc : HereDocF cmd) : Bool :=
  match doc.body with
  | .literal _ => false
  | .expandable _ => true

def PipelineF.stages : PipelineF cmd → List (Located cmd)
  | .commands _ first rest => first :: rest.map Prod.snd
  | .prefixOnly _ => []

theorem PipelineF.stage_count (ps : List PipelinePrefix) (first : Located cmd)
    (rest : List (PipeOp × Located cmd)) :
    (PipelineF.commands ps first rest).stages.length = rest.length + 1 := by
  simp [stages]

def AndOrF.pipelines (chain : AndOrF cmd) : List (PipelineF cmd) :=
  chain.first :: chain.rest.map Prod.snd

theorem AndOrF.pipeline_count (chain : AndOrF cmd) :
    chain.pipelines.length = chain.rest.length + 1 := by
  simp [pipelines]

/-- Visit top-level commands only. Substitutions and compound bodies already
lie within their enclosing command's spelling. -/
def CommandListF.commands (body : CommandListF cmd) : List (Located cmd) :=
  let chains := body.terminated.map Prod.fst ++ body.final.toList
  chains.flatMap fun chain => chain.pipelines.flatMap PipelineF.stages

/-! ## Exact bytes, including text between commands -/

theorem Span.read?_size {s : Span} {src bytes : ByteArray}
    (h : s.read? src = some bytes) : bytes.size = s.length := by
  unfold read? at h
  split at h
  · rename_i bound
    cases h
    rw [ByteArray.size_extract, Nat.min_eq_left bound, stop, Nat.add_sub_cancel_left]
  · contradiction

/-- Intervening bytes can include operators, comments, and deferred bodies. -/
inductive Fragment (cmd : Type) where
  | between (bytes : ByteArray)
  | command (node : Located cmd) (bytes : ByteArray)

def Fragment.bytes : Fragment cmd → ByteArray
  | .between b | .command _ b => b

def Fragment.node? : Fragment cmd → Option (Located cmd)
  | .between _ => none
  | .command node _ => some node

/-- Split at the command spans. Reject overlaps, reversed order and ranges
past EOF. In particular, do not lose bytes by decoding through UTF-8. -/
def fragmentsFrom (src : ByteArray) (pos : Nat) :
    List (Located cmd) → Option (List (Fragment cmd))
  | [] => some [.between (src.extract pos src.size)]
  | node :: nodes => do
    let s := node.span
    if pos > s.start then none else
      let bytes ← s.read? src
      let rest ← fragmentsFrom src s.stop nodes
      return .between (src.extract pos s.start) :: .command node bytes :: rest

def Script.fragments? (s : Script) := fragmentsFrom s.source 0 s.body.commands

/-- Top-level nodes must be in source order, disjoint and within the buffer. -/
def OrderedSpans (size pos : Nat) : List (Located cmd) → Prop
  | [] => True
  | n :: ns => pos ≤ n.span.start ∧ n.span.stop ≤ size ∧ OrderedSpans size n.span.stop ns

theorem fragmentsFrom_isSome (src : ByteArray) (pos : Nat) (nodes : List (Located cmd)) :
    (fragmentsFrom src pos nodes).isSome = true ↔ OrderedSpans src.size pos nodes := by
  induction nodes generalizing pos with
  | nil => simp [fragmentsFrom, OrderedSpans]
  | cons node nodes ih =>
    by_cases h₁ : pos ≤ node.span.start
    · by_cases h₂ : node.span.stop ≤ src.size
      · simp [fragmentsFrom, Nat.not_lt.mpr h₁, Span.read?, h₂, OrderedSpans, h₁,
          ← ih, Option.isSome_bind]
      · simp [fragmentsFrom, Nat.not_lt.mpr h₁, Span.read?, h₂, OrderedSpans]
    · simp [fragmentsFrom, Nat.lt_of_not_ge h₁, OrderedSpans, h₁]

/-- Concatenate in linear time using the growing buffer as the left operand. -/
def render (fs : List (Fragment cmd)) (acc : ByteArray := ByteArray.empty) : ByteArray :=
  fs.foldl (fun buf f => buf ++ f.bytes) acc

theorem fragmentsFrom_spec (src : ByteArray) (pos : Nat) (nodes : List (Located cmd))
    (fs : List (Fragment cmd)) (h : fragmentsFrom src pos nodes = some fs) :
    fs.filterMap Fragment.node? = nodes ∧
    ∀ acc, render fs acc = acc ++ src.extract pos src.size := by
  induction nodes generalizing pos fs with
  | nil =>
    simp only [fragmentsFrom, Option.some.injEq] at h
    subst fs
    exact ⟨rfl, fun _ => rfl⟩
  | cons node nodes ih =>
    by_cases h₁ : pos ≤ node.span.start
    · by_cases h₂ : node.span.stop ≤ src.size
      · cases hr : fragmentsFrom src node.span.stop nodes with
        | none => simp [fragmentsFrom, Nat.not_lt.mpr h₁, Span.read?, h₂, hr] at h
        | some rest =>
          simp [fragmentsFrom, Nat.not_lt.mpr h₁, Span.read?, h₂, hr] at h
          subst fs
          obtain ⟨nodes_eq, bytes_eq⟩ := ih _ _ hr
          constructor
          · exact congrArg (List.cons node) nodes_eq
          · intro acc
            change render rest ((acc ++ src.extract pos node.span.start) ++
              src.extract node.span.start node.span.stop) = _
            rw [bytes_eq, ByteArray.append_assoc, ByteArray.append_assoc,
              ← ByteArray.extract_eq_extract_append_extract node.span.stop
                (Nat.le_add_right node.span.start node.span.length) h₂,
              ← ByteArray.extract_eq_extract_append_extract node.span.start h₁
                (Nat.le_trans (Nat.le_add_right node.span.start node.span.length) h₂)]
      · simp [fragmentsFrom, Nat.not_lt.mpr h₁, Span.read?, h₂] at h
    · simp [fragmentsFrom, Nat.lt_of_not_ge h₁] at h

/-- A successful split reproduces both the ordered command nodes and every
input byte. The parser must still establish that the spans match its tokens. -/
theorem Script.fragments_lossless (s : Script) (fs : List (Fragment Command))
    (h : s.fragments? = some fs) :
    fs.filterMap Fragment.node? = s.body.commands ∧ render fs = s.source := by
  obtain ⟨nodes_eq, bytes_eq⟩ := fragmentsFrom_spec s.source 0 s.body.commands fs h
  exact ⟨nodes_eq, by simpa using bytes_eq ByteArray.empty⟩

end BashLean.Syntax
