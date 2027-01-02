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
  | .parsed script _ => evalScript 1024 ({}, [], []) script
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
#guard (runEval "for i in a b; do X=$i; done").map (fun p => Env.lookup p.2.2.1 "X") ==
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
#guard (runEval "X=1").map (fun p => Env.lookup p.2.2.1 "X") == some (some "1")

-- A negative exponent reports status 1 with the environment reached
-- before the `**`: `--B`, `(B=5)` and the comma control keep their
-- updates, while a skipped branch leaves `B` untouched.
#guard evalStatus "B=2; (( --B ** -1 ))" == some 1
#guard (runEval "B=2; (( --B ** -1 ))").map (fun p => Env.lookup p.2.2.1 "B") ==
  some (some "1")
#guard evalStatus "B=2; (( (B=5) ** -1 + 1 ))" == some 1
#guard (runEval "B=2; (( (B=5) ** -1 + 1 ))").map (fun p => Env.lookup p.2.2.1 "B") ==
  some (some "5")
#guard evalStatus "B=2; (( B++, 2 ** -1 ))" == some 1
#guard (runEval "B=2; (( B++, 2 ** -1 ))").map (fun p => Env.lookup p.2.2.1 "B") ==
  some (some "3")
#guard evalStatus "B=2; (( 0 && (--B ** -1) ))" == some 1
#guard (runEval "B=2; (( 0 && (--B ** -1) ))").map (fun p => Env.lookup p.2.2.1 "B") ==
  some (some "2")
#guard (runEval "B=2; (( --B ** -1 ))").map (fun p => p.2.1) == some {}
#guard (runEval "B=2; (( --B ** -1 )); true").map (fun p => flowStatus p.1) == some 0

-- Positional parameters: `set` / `shift` and `$1`, `$#`, `$@`, `$*`.
#guard (runEval "set -- a b c").map (fun p => p.2.2.2) == some ["a", "b", "c"]
#guard (runEval "set -- a b c").map (fun p => flowStatus p.1) == some 0
#guard (runEval "set a b").map (fun p => p.2.2.2) == some ["a", "b"]
#guard (runEval "set --").map (fun p => p.2.2.2) == some []
#guard (runEval "set -- a b; set -- c").map (fun p => p.2.2.2) == some ["c"]
#guard (runEval "set -- a b; set -x").map (fun p => p.2.2.2) == some ["a", "b"]
#guard (runEval "set -- a b; set -z").map (fun p => flowStatus p.1) == some 2
#guard (runEval "set -- a b; set -o badname").map (fun p => flowStatus p.1) == some 1
#guard (runEval "set -- a b; set -o errexit").map (fun p => p.2.2.2) == some ["a", "b"]
#guard (runEval "set -- a b; set -o errexit c").map (fun p => p.2.2.2) == some ["c"]
#guard (runEval "set -- a b c; shift").map (fun p => p.2.2.2) == some ["b", "c"]
#guard (runEval "set -- a b c; shift").map (fun p => flowStatus p.1) == some 0
#guard (runEval "set -- a b c; shift 2").map (fun p => p.2.2.2) == some ["c"]
#guard (runEval "set -- a b c; shift 0").map (fun p => p.2.2.2) == some ["a", "b", "c"]
#guard (runEval "set -- a b c; shift 3").map (fun p => p.2.2.2) == some []
#guard (runEval "set -- a b c; shift 4").map (fun p => flowStatus p.1) == some 1
#guard (runEval "set -- a b c; shift 4").map (fun p => p.2.2.2) == some ["a", "b", "c"]
#guard (runEval "set -- a b c; shift foo").map (fun p => flowStatus p.1) == some 2
#guard (runEval "set -- a b c; shift foo").map (fun p => p.2.2.2) == some ["a", "b", "c"]
#guard (runEval "set -- a b c; shift 1 2").map (fun p => flowStatus p.1) == some 2
#guard (runEval "set -- a b c; shift -1").map (fun p => flowStatus p.1) == some 1
#guard (runEval "set -- a b c; shift +1").map (fun p => p.2.2.2) == some ["b", "c"]
#guard (runEval "set -- a b c; shift \" 1\"").map (fun p => p.2.2.2) == some ["b", "c"]
#guard (runEval "set -- a b c; shift 010").map (fun p => flowStatus p.1) == some 1
#guard (runEval "set -- a b c; shift 08").map (fun p => flowStatus p.1) == some 1
#guard (runEval "set -- a b c; shift 18446744073709551616").map (fun p => p.2.2.2) == some ["a", "b", "c"]
#guard (runEval "shift").map (fun p => flowStatus p.1) == some 1
#guard (runEval "set -- a; shift 1; shift").map (fun p => flowStatus p.1) == some 1
#guard (runEval "set -- a b; shift; X=$1").map (fun p => Env.lookup p.2.2.1 "X") == some (some "b")
#guard (runEval "set -- a b c; shift; X=$#").map (fun p => Env.lookup p.2.2.1 "X") == some (some "2")
#guard (runEval "set -- a b c; shift; X=$2").map (fun p => Env.lookup p.2.2.1 "X") == some (some "c")
#guard (runEval "set -- a b; X=$9").map (fun p => Env.lookup p.2.2.1 "X") == some (some "")
#guard (runEval "set -- a b; X=${#1}").map (fun p => Env.lookup p.2.2.1 "X") == some (some "1")
#guard (runEval "set -- ab cd; X=${#@}").map (fun p => Env.lookup p.2.2.1 "X") == some (some "4")
#guard (runEval "set -- \"a b\" c; X=$*").map (fun p => Env.lookup p.2.2.1 "X") == some (some "a b c")
#guard (runEval "IFS=:; set -- a:b c; X=$*").map (fun p => Env.lookup p.2.2.1 "X") == some (some "a:b:c")
#guard (runEval "IFS=:; set -- a:b c; for x in \"$@\"; do X=$x; done").map (fun p => Env.lookup p.2.2.1 "X") == some (some "c")
#guard (runEval "IFS=:; set -- a:b c; for x in $@; do X=$x; done").map (fun p => Env.lookup p.2.2.1 "X") == some (some "c")
#guard (runEval "IFS=:; set -- a:b c; for x in $*; do X=$x; done").map (fun p => Env.lookup p.2.2.1 "X") == some (some "c")
#guard (runEval "set -- \"a b\" \"c d\"; for x in \"$@\"; do X=$x; done").map (fun p => Env.lookup p.2.2.1 "X") == some (some "c d")
#guard (runEval "set -- \"a b\" \"c d\"; for x in $@; do X=$x; done").map (fun p => Env.lookup p.2.2.1 "X") == some (some "d")
#guard (runEval "set -- \"a b\" \"c d\"; for x in \"$*\"; do X=$x; done").map (fun p => Env.lookup p.2.2.1 "X") == some (some "a b c d")
#guard (runEval "set -- \"a b\" \"c d\"; for x in $*; do X=$x; done").map (fun p => Env.lookup p.2.2.1 "X") == some (some "d")
#guard (runEval "set -- a b c; for x; do X=$x; done").map (fun p => Env.lookup p.2.2.1 "X") == some (some "c")
#guard (runEval "set -- a b c; for x; do X=$x; done").map (fun p => flowStatus p.1) == some 0
#guard (runEval "for x; do X=$x; done").map (fun p => Env.lookup p.2.2.1 "X") == some none
#guard (runEval "set -- a b; (shift; X=$1)").map (fun p => p.2.2.2) == some ["a", "b"]
#guard (runEval "set -- a b; (X=$1); X=$1").map (fun p => Env.lookup p.2.2.1 "X") == some (some "a")
#guard (runEval "set -- a b; [[ $1 == a ]]").map (fun p => flowStatus p.1) == some 0
#guard (runEval "set -- a b; [[ $# -eq 2 ]]").map (fun p => flowStatus p.1) == some 0
#guard evalStatus "set -- a b; shift" == some 0
#guard evalStatus "set -- a b; shift 9" == some 1
