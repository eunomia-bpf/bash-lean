import BashLean.Semantics.ControlFlow
import EvalMain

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
#guard evalStatus "let \"x=1+2\"" == some 0
#guard evalStatus "let \"x=0\"" == some 1
#guard evalStatus "let \"1\"" == some 0
#guard evalStatus "let \"0\"" == some 1
#guard evalStatus "let" == some 1
#guard evalStatus "let \"bad syntax\"" == some 1
#guard evalStatus "let \"x=1\" \"x=x+1\"" == some 0
#guard evalStatus "let \"x=1\" \"x=0\"" == some 1
#guard evalStatus "return" == some 2
#guard evalStatus "return 3" == some 2
#guard evalStatus "return 1 2" == some 1
#guard evalStatus "return abc" == some 2
-- `&` and multi-stage pipelines fail closed: parsed, but `none`.
#guard evalStatus "true &" == none
#guard evalStatus "true | true" == none
#guard evalStatus "break" == none
#guard evalStatus "if [ 1 = 1 ]; then true; else false; fi" == none
#guard evalStatus "echo hi > out" == some 0
#guard evalStatus "echo a > out || false" == some 0
#guard evalStatus "X=1" == some 0
-- `umask` prints to descriptor 1, so these write to a file;
-- the printed bytes are compared with Bash in test_eval.py.
#guard evalStatus "umask > out" == some 0
#guard evalStatus "umask 077 > out" == some 0
#guard evalStatus "umask 077; umask > out" == some 0
#guard evalStatus "umask -S > out" == some 0
#guard evalStatus "umask -p > out" == some 0
#guard evalStatus "umask 888" == some 1
#guard evalStatus "umask 10000" == some 1
#guard evalStatus "umask -x" == some 2
#guard evalStatus "umask 022; umask > out" == some 0
#guard (runEval "X=1").map (fun p => Env.lookup p.2.2 "X") == some (some "1")

-- `--inspect` state reporting: the final environment and filesystem
-- entries below the root, in the same shape `EvalMain.report` prints.
def inspectLines (src : String) : Option (List String) :=
  match runEval src with
  | none => none
  | some (_, (w, env)) => some (BashLean.EvalMain.inspectEnvLines env ++
      BashLean.EvalMain.inspectFsLines w.fs)

#guard inspectLines "X=1; Y=hello" ==
  some ["env\tX\t1", "env\tY\thello"]
#guard inspectLines "X=1 > out" ==
  some ["env\tX\t1", "file\t/out\t"]
#guard inspectLines "echo hi there > out" == some ["file\t/out\thi there\\n"]
#guard inspectLines "echo -n hi > out" == some ["file\t/out\thi"]
#guard inspectLines "echo -e \"a\\tb\" > out" == some ["file\t/out\ta\\tb\\n"]
#guard inspectLines "echo -E \"a\\tb\" > out" == some ["file\t/out\ta\\\\tb\\n"]
#guard inspectLines "echo -- -n > out" == some ["file\t/out\t-- -n\\n"]
#guard inspectLines "echo -e \"a\\cb\" rest > out" == some ["file\t/out\ta"]
#guard inspectLines "true" == some []
#guard inspectLines "true | true" == none
#guard BashLean.EvalMain.escapeBytes [0, 9, 10, 32, 65, 127, 255] ==
  "\\x00\\t\\n A\\x7f\\xff"
-- A backslash is escaped, so a literal `\x00` in the input renders
-- differently from a real NUL byte, and a rendered field never
-- contains a raw tab, newline or backslash.
#guard BashLean.EvalMain.escapeBytes [92] == "\\\\"
#guard BashLean.EvalMain.escapeBytes [92, 120, 48, 48] == "\\\\x00"
#guard BashLean.EvalMain.escapeBytes [92, 9, 10] == "\\\\\\t\\n"
#guard BashLean.EvalMain.escapeString "a\tb\nc\\d" == "a\\tb\\nc\\\\d"
#guard BashLean.EvalMain.inspectEnvLines [("X", "a\tb\nc\\d")] ==
  ["env\tX\ta\\tb\\nc\\\\d"]
#guard BashLean.EvalMain.hexByte 255 == "ff"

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
