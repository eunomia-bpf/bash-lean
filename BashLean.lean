import Lean
import BashLean.PosixFS
import BashLean.OS.Path
import BashLean.OS.Vfs
import BashLean.OS.Env
import BashLean.OS.Precondition
import BashLean.OS.Step
import BashLean.OS.Preservation
import BashLean.OS.Refinement
import BashLean.OS.PipeInstall
import BashLean.Syntax.Ast
import BashLean.Syntax.Properties
import BashLean.Parser.Parser
import BashLean.Semantics.ArithExpand
import BashLean.Semantics.TransformQuoting
import BashLean.Semantics.TransformQuotingProofs
import BashLean.Semantics.Tilde
import BashLean.Semantics.StaticWord
import BashLean.Semantics.SubstringProofs
import BashLean.Semantics.EmptyPatternProofs
import BashLean.Semantics.Brace
import BashLean.Semantics.BraceProofs
import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.StaticWordTildeProofs
import BashLean.Semantics.TransformProofs
import BashLean.Semantics.PromptProofs
import BashLean.Semantics.StaticWordLength
import BashLean.Semantics.IndicesProofs
import BashLean.Semantics.Substring
import BashLean.Semantics.CaseConversion
import BashLean.Semantics.CaseConversionLemmas
import BashLean.Semantics.CaseConversionProofs
import BashLean.Semantics.BracketRun
import BashLean.Semantics.Heredoc
import BashLean.Semantics.Redirection
import BashLean.Semantics.RedirectionPreservation
import BashLean.Semantics.RedirectionExecution
import BashLean.Semantics.StageWire
import BashLean.Semantics.PipelineWire
import BashLean.Semantics.ForkStage
import BashLean.Semantics.DupPlan
import BashLean.Semantics.Arithmetic
import BashLean.Semantics.ArithStop
import BashLean.Semantics.ArithReplay
import BashLean.Semantics.Conditional
import BashLean.Semantics.FileTest
import BashLean.Semantics.ArithParseProofs
import BashLean.Semantics.ArithParseChainProofs
import BashLean.Semantics.ArithParseFacts
import BashLean.Semantics.ConditionalProofs
import BashLean.Semantics.UnsetProofs
import BashLean.Semantics.BraceLiteralProofs
import BashLean.Semantics.ExitFlow
import BashLean.Semantics.Builtins
import BashLean.Semantics.Echo
import BashLean.Semantics.SimpleCommand
import BashLean.Semantics.Unset
import BashLean.Semantics.Let
import BashLean.Semantics.ControlFlow
import BashLean.Semantics.ControlFlowProofs

open Lean

/-!
# BashLean

Root module of the `bash-lean` formalization.

The import block below is the complete module surface of the library; every
`BashLean.*` module reachable from this root is audited at compile time.
-/

namespace BashLean

/--
The three standard Lean axioms admitted by the trust base. No other axiom may be
used anywhere in `BashLean.*` reachable from the root import.
-/
def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

/-- True for declaration names that belong to the library's audited surface. -/
def isOwned (n : Name) : Bool :=
  let s := (Lean.privateToUserName n).getRoot.toString
  s == "BashLean" || s.startsWith "BashLean."

/--
Audit every owned declaration in the current environment: return pairs
`(decl, badAxioms)` for each declaration that reaches an axiom outside
`allowedAxioms`.
-/
def checkTrustBase : CoreM (Array (Name × Array Name)) := do
  let env ← getEnv
  let names := env.constants.toList.toArray.map Prod.fst
  let owned := names.filter isOwned
  let mut out : Array (Name × Array Name) := #[]
  for n in owned do
    let axs ← (Lean.collectAxioms n : CoreM (Array Name))
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    if !bad.isEmpty then
      out := out.push (n, bad)
  pure out

/-- Render disallowed axioms per declaration. -/
def renderBad (bad : Array (Name × Array Name)) : String :=
  let rows := bad.toList.map fun (n, axs) =>
    s!"  {n} uses disallowed axioms: {axs.toList}"
  "\n".intercalate rows

/-- Run the trust-base audit and fail the build on any unexpected axiom. -/
def auditTrustBase : Lean.Elab.Command.CommandElabM Unit := do
  let bad ← Lean.Elab.Command.liftCoreM checkTrustBase
  if !bad.isEmpty then
    throwError s!"BashLean trust-base audit failed:\n{renderBad bad}\nAllowed: {allowedAxioms}"

end BashLean

-- Compile-time meta-audit: every `BashLean.*` declaration in the root closure may
-- depend only on `{propext, Classical.choice, Quot.sound}`.
run_cmd BashLean.auditTrustBase
