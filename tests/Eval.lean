import BashLean.Semantics.ControlFlow

/-! Behavioural checks for the `bashlean-eval` entry-point contract,
driven through the same `parseScript` + `evalScript` pipeline that
`EvalMain.report` uses. The exit-code and output mapping itself is
exercised by `tests/differential/test_eval.py` against the built
binary. -/

open BashLean.Semantics BashLean.Parser BashLean.OS BashLean.PosixFS

/-- Run a source string from the default shell state with the
entry point's default fuel, exactly as `bashlean-eval` does. -/
def runEval (src : String) : Option FlowResult :=
  match parseScript {} src.toByteArray with
  | .parsed script _ => evalScript 1024 ({}, []) script
  | .failed _ => none

def evalStatus (src : String) : Option UInt8 := (runEval src).map (fun p => flowStatus p.1)

#guard evalStatus "true" == some 0
#guard evalStatus "false" == some 1
#guard evalStatus "true; false" == some 1
#guard evalStatus "false && true" == some 1
#guard evalStatus "false || true" == some 0
#guard evalStatus "! false" == some 0
#guard evalStatus "exit 3" == some 3
#guard evalStatus "exit 258" == some 2
#guard evalStatus "nosuchcmd" == some 127
#guard evalStatus "X=1; [[ $X -eq 1 ]]" == some 0
#guard evalStatus "X=1; [[ $X -eq 2 ]]" == some 1
#guard evalStatus "for i in a b; do X=$i; done" == some 0
#guard (runEval "for i in a b; do X=$i; done").map (fun p => Env.lookup p.2.2 "X") ==
  some (some "b")
#guard evalStatus "case abc in a*) true ;; esac" == some 0
#guard evalStatus "case abc in z*) true ;; esac" == some 0
#guard evalStatus "if true; then false; else true; fi" == some 1
#guard evalStatus "X=0; while [[ $X -eq 0 ]]; do X=1; done" == some 0
#guard evalStatus "(( 1 + 1 ))" == some 0
#guard evalStatus "(( 0 ))" == some 1
-- `&` and multi-stage pipelines fail closed: parsed, but `none`.
#guard evalStatus "true &" == none
#guard evalStatus "true | true" == none
#guard evalStatus "break" == none
#guard evalStatus "X=1" == some 0
#guard (runEval "X=1").map (fun p => Env.lookup p.2.2 "X") == some (some "1")

-- A negative exponent reports status 1 with the environment reached
-- before the `**`: `--B`, `(B=5)` and the comma control keep their
-- updates, while a skipped branch leaves `B` untouched.
#guard evalStatus "B=2; (( --B ** -1 ))" == some 1
#guard (runEval "B=2; (( --B ** -1 ))").map (fun p => Env.lookup p.2.2 "B") ==
  some (some "1")
#guard evalStatus "B=2; (( (B=5) ** -1 + 1 ))" == some 1
#guard (runEval "B=2; (( (B=5) ** -1 + 1 ))").map (fun p => Env.lookup p.2.2 "B") ==
  some (some "5")
#guard evalStatus "B=2; (( B++, 2 ** -1 ))" == some 1
#guard (runEval "B=2; (( B++, 2 ** -1 ))").map (fun p => Env.lookup p.2.2 "B") ==
  some (some "3")
#guard evalStatus "B=2; (( 0 && (--B ** -1) ))" == some 1
#guard (runEval "B=2; (( 0 && (--B ** -1) ))").map (fun p => Env.lookup p.2.2 "B") ==
  some (some "2")
#guard (runEval "B=2; (( --B ** -1 ))").map (fun p => p.2.1) == some {}
#guard (runEval "B=2; (( --B ** -1 )); true").map (fun p => flowStatus p.1) == some 0

-- A syntax error in `(( ... ))` keeps the effects reached before
-- it and reports status 1, with the world unchanged. A comma
-- segment, a parenthesized assignment, a variable re-parse, an
-- invalid octal and a postfix increment all keep their updates;
-- a text after the error never runs.
#guard evalStatus "B=2; (( B=5, )); [[ $B == 5 ]]" == some 0
#guard evalStatus "B=2; (( B=5, )); [[ $B == 2 ]]" == some 1
#guard evalStatus "B=2; (( (B=5) + )); [[ $B == 5 ]]" == some 0
#guard evalStatus "B=2; A=; (( B=5, 1 + $A )); [[ $B == 5 ]]" == some 0
#guard evalStatus "B=2; (( B=5, 08 )); [[ $B == 5 ]]" == some 0
#guard evalStatus "B=2; (( B=5, C=1 )); [[ $B == 5 ]]" == some 0
#guard evalStatus "B=2; (( B=5 + 08 )); [[ $B == 2 ]]" == some 0
#guard evalStatus "B=2; (( B++ + 08 )); [[ $B == 3 ]]" == some 0
#guard evalStatus "B=2; (( B=5, 08 ))" == some 1
#guard (runEval "B=2; (( B=5, 08 ))").map (fun p => Env.lookup p.2.2 "B") ==
  some (some "5")
#guard (runEval "B=2; (( B=5, 08 ))").map (fun p => p.2.1) == some {}
