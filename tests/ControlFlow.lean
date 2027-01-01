import BashLean.Semantics.ControlFlow
import BashLean.Semantics.ControlFlowPreservation

/-! Guards for the generic control-flow evaluator: command lists,
`&&`/`||` short-circuiting, pipelines and `!`, `if`/`elif`/`else`,
`while`/`until` with `break`/`continue`, `for` over explicit and
positional lists, `case` with `;;`, `;&` and `;;&`, functions with
`return`, `[[ ... ]]` string and file tests, `set --`/`shift`, fuel
exhaustion and unsupported dynamic forms. -/

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.Semantics BashLean.PosixFS

namespace ControlFlowTests

/-- Evaluate a script in the initial world with a generous fuel bound. -/
def run (src : String) : EvalOutcome :=
  match parseScript {} src.toUTF8 with
  | .parsed script _ => evalScript 200 { world := {} } script
  | .failed _ => .unsupported "parse" { world := {} }

-- Status of the last command.
#guard (run "true").state.status == 0
#guard (run "false").state.status == 1
#guard (run "true; false").state.status == 1
#guard (run "false; true").state.status == 0

-- `&&`/`||` short-circuit, keeping the left status.
#guard (run "false && true").state.status == 1
#guard (run "true && false").state.status == 1
#guard (run "true && true").state.status == 0
#guard (run "true || false").state.status == 0
#guard (run "false || false").state.status == 1
#guard (run "false || true && false").state.status == 1

-- Pipelines report the last stage; `!` negates.
#guard (run "true | false").state.status == 1
#guard (run "false | true").state.status == 0
#guard (run "! false").state.status == 0
#guard (run "! true").state.status == 1
#guard (run "false | true | false").state.status == 1

-- `if`/`elif`/`else`.
#guard (run "if true; then false; else true; fi").state.status == 1
#guard (run "if false; then true; else false; fi").state.status == 1
#guard (run "if false; then true; elif true; then true; else false; fi").state.status == 0
#guard (run "if false; then true; fi").state.status == 0

-- `while`/`until`, `break`, `continue`.
#guard (run "while false; do true; done").state.status == 0
#guard (run "while true; do break; done").state.status == 0
#guard (run "until true; do break; done").state.status == 0
#guard (run "until false; do break; done").state.status == 0
#guard (run "while true; do continue; break; done").state.status == 0

-- `for` over explicit words and positional parameters.
#guard (run "for x in a b; do true; done").state.status == 0
#guard (run "for x in a b; do [[ $x = c ]]; done").state.status == 1
#guard (run "for x in a b; do [[ $x = b ]]; done").state.status == 0
#guard (run "set -- a b; for x; do [[ $x = b ]]; done").state.status == 0
#guard (run "set -- a b; for x; do [[ $x = c ]]; done").state.status == 1
#guard (run "for x in a b c; do if [[ $x = b ]]; then break; fi; false; done").state.status == 0

-- `case` with `;;`, `;&` fall-through and `;;&` retesting.
#guard (run "case foo in foo) false;; *) true;; esac").state.status == 1
#guard (run "case foo in bar) false;; foo) true;; esac").state.status == 0
#guard (run "case foo in *) false;;& bar) true;; esac").state.status == 0
#guard (run "case foo in *) false;;& bar) false;; esac").state.status == 0
#guard (run "case foo in bar) false;; *) true;; esac").state.status == 0

-- Functions and `return`.
#guard (run "f() { return 3; }; f").state.status == 3
#guard (run "f() { return 1; }; f; true").state.status == 0
#guard (run "f() { return 2; }; f; f").state.status == 2

-- `[[ ... ]]` string and integer comparisons.
#guard (run "[[ 1 -lt 2 ]]").state.status == 0
#guard (run "[[ 1 -gt 2 ]]").state.status == 1
#guard (run "[[ a = a ]]").state.status == 0
#guard (run "[[ a = b ]]").state.status == 1
#guard (run "[[ a != b ]]").state.status == 0
#guard (run "[[ 1 -lt 2 && 2 -gt 1 ]]").state.status == 0
#guard (run "[[ 1 -gt 2 || 2 -gt 1 ]]").state.status == 0
#guard (run "[[ ! -z x ]]").state.status == 0
#guard (run "x=b; [[ $x = b ]]").state.status == 0
#guard (run "x=b; [[ $x = c ]]").state.status == 1

-- File tests against the initial world: nothing exists yet.
#guard (run "[[ -e /nope ]]").state.status == 1
#guard (run "[[ -d /nope ]]").state.status == 1

-- `set --` and `shift`.
#guard (run "set -- a b; shift; shift").state.status == 0
#guard (run "set -- a b; shift; shift; shift").state.status == 1

-- Fuel exhaustion is visible, never a silent success.
#guard match evalScript 3 { world := {} }
    (match parseScript {} "while true; do true; done".toUTF8 with
      | .parsed s _ => s | .failed _ => ⟨ByteArray.empty, ⟨[], none⟩⟩) with
  | .outOfFuel _ => true
  | _ => false

-- Dynamic and out-of-fragment forms are unsupported, not guessed.
#guard match run "x=$(echo hi)" with
  | .unsupported _ _ => true
  | _ => false
#guard match run "time true" with
  | .unsupported _ _ => true
  | _ => false
#guard match run "true &" with
  | .unsupported _ _ => true
  | _ => false

end ControlFlowTests
