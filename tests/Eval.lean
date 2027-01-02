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
-- Separate bracket expressions match two characters, combined
-- ones match one. Bash 5.2: `a7` matches the separated form,
-- `a` and `7` match the combined form.
#guard evalStatus "[[ a == [[:alpha:]][[:digit:]] ]]" == some 1
#guard evalStatus "[[ 7 == [[:alpha:]][[:digit:]] ]]" == some 1
#guard evalStatus "[[ a7 == [[:alpha:]][[:digit:]] ]]" == some 0
#guard evalStatus "[[ a == [[:alpha:][:digit:]] ]]" == some 0
#guard evalStatus "[[ 7 == [[:alpha:][:digit:]] ]]" == some 0
#guard evalStatus "[[ a7 == [[:alpha:][:digit:]] ]]" == some 1
#guard evalStatus "[[ a == '[[:alpha:]][[:digit:]]' ]]" == some 1
#guard evalStatus "case a7 in [[:alpha:]][[:digit:]]) true ;; *) false ;; esac" == some 0
#guard evalStatus "case a in [[:alpha:]][[:digit:]]) true ;; *) false ;; esac" == some 1
#guard evalStatus "case a in [[:alpha:][:digit:]]) true ;; *) false ;; esac" == some 0
#guard evalStatus "case a7 in [[:alpha:][:digit:]]) true ;; *) false ;; esac" == some 1
