import BashLean.Semantics.ControlFlow

/-! Behavioural checks for the generic control-flow evaluator, driven
through the parser on the default world. -/

open BashLean.Semantics BashLean.Parser BashLean.OS BashLean.PosixFS

/-- Run a source string with enough fuel; `none` when it parses or
evaluates outside the modelled fragment. -/
def runSrc (src : String) : Option FlowResult :=
  match parseScript {} src.toByteArray with
  | .parsed script _ => evalScript 64 ({}, []) script
  | .failed _ => none

def statusOf (src : String) : Option UInt8 := (runSrc src).map (fun p => flowStatus p.1)

#guard statusOf "true" == some 0
#guard statusOf "false" == some 1
#guard statusOf ":" == some 0
#guard statusOf "true; false" == some 1
#guard statusOf "false; true" == some 0
#guard statusOf "exit 3" == some 3
#guard statusOf "exit" == some 0
#guard statusOf "false; exit" == some 1
#guard statusOf "exit 258" == some 2
#guard statusOf "exit abc" == some 2
#guard statusOf "true && false" == some 1
#guard statusOf "false && true" == some 1
#guard statusOf "true || false" == some 0
#guard statusOf "false || true" == some 0
#guard statusOf "false && nosuchcmd" == some 1
#guard statusOf "true || nosuchcmd" == some 0
#guard statusOf "! true" == some 1
#guard statusOf "! false" == some 0
#guard statusOf "nosuchcmd" == some 127
#guard statusOf "time true" == some 0
#guard statusOf "{ true; }" == some 0
#guard statusOf "{ false; }" == some 1
#guard statusOf "(false)" == some 1
#guard statusOf "if true; then true; fi" == some 0
#guard statusOf "if false; then true; fi" == some 0
#guard statusOf "if false; then false; else true; fi" == some 0
#guard statusOf "if false; then false; elif true; then false; fi" == some 1
#guard statusOf "(( 1 + 1 ))" == some 0
#guard statusOf "(( 0 ))" == some 1
#guard statusOf "[[ -n x ]]" == some 0
#guard statusOf "[[ -z x ]]" == some 1
#guard statusOf "[[ x = x ]]" == some 0
#guard statusOf "[[ x = y ]]" == some 1
#guard statusOf "[[ ! -z x ]]" == some 0
#guard statusOf "case x in x) true ;; esac" == some 0
#guard statusOf "case x in y) true ;; esac" == some 0
#guard statusOf "case x in x) false ;; esac" == some 1
#guard statusOf "case x in *) false ;; esac" == some 1
#guard statusOf "case abc in a*) true ;; esac" == some 0
#guard statusOf "case abc in *c) true ;; esac" == some 0
#guard statusOf "case abc in a*c) true ;; esac" == some 0
#guard statusOf "case abc in a*d) true ;; esac" == some 0
#guard statusOf "case abc in a*d) false ;; esac" == some 0
#guard statusOf "case foo in *o*) true ;; esac" == some 0
#guard statusOf "case foo in *x*) true ;; esac" == some 0
#guard statusOf "case abc in ?) true ;; esac" == some 0
#guard statusOf "case ab in ?) true ;; esac" == some 0
#guard statusOf "case abc in ???) true ;; esac" == some 0
#guard statusOf "case b in [abc]) true ;; esac" == some 0
#guard statusOf "case d in [abc]) true ;; esac" == some 0
#guard statusOf "case d in [abc]) false ;; esac" == some 0
#guard statusOf "case abc in *) false ;; esac" == some 1
#guard statusOf "case abc in *b*) false ;; esac" == some 1
#guard statusOf "case abc in a*b*c) false ;; esac" == some 1
#guard statusOf "case abc in a*d*c) true ;; esac" == some 0
#guard statusOf "case abc in a*d*c) false ;; esac" == some 0
#guard statusOf "case abc in *a*) true ;; esac" == some 0
#guard statusOf "case abc in *d*) true ;; esac" == some 0
#guard statusOf "case abc in *d*) false ;; esac" == some 0
#guard statusOf "case abc in a*|*c) false ;; esac" == some 1
#guard statusOf "case abc in a*|*c) true ;; esac" == some 0
#guard statusOf "case abc in z*|*d) true ;; esac" == some 0
#guard statusOf "case abc in z*|*d) false ;; esac" == some 0
#guard statusOf "case '' in *) true ;; esac" == some 0
#guard statusOf "case '' in '') true ;; esac" == none
#guard statusOf "case x in '') true ;; esac" == none
#guard statusOf "case '' in x*) true ;; esac" == some 0
#guard statusOf "case '' in x*) false ;; esac" == some 0
#guard statusOf "case abc in a*b) true ;; esac" == some 0
#guard statusOf "case abc in a*b) false ;; esac" == some 0
#guard statusOf "case abc in *c) false ;; esac" == some 1
#guard statusOf "case abcd in a?c?) true ;; esac" == some 0
#guard statusOf "case abcd in a?c?) false ;; esac" == some 1
#guard statusOf "case abcd in a?d?) true ;; esac" == some 0
#guard statusOf "case abcd in a?d?) false ;; esac" == some 0
#guard statusOf "case abc in [a]??) true ;; esac" == some 0
#guard statusOf "case abc in [a]??) false ;; esac" == some 1
#guard statusOf "case abc in [d]??) true ;; esac" == some 0
#guard statusOf "case abc in [d]??) false ;; esac" == some 0
#guard runSrc "case abc in $x) true ;; esac" == none
#guard runSrc "case abc in *(a)) true ;; esac" == none
#guard runSrc "true | true" == none
#guard runSrc "true | true | true" == none
#guard statusOf "for i in a b; do true; done" == some 0
#guard statusOf "for i in a b; do false; done" == some 1
#guard statusOf "for i in; do true; done" == some 0
#guard statusOf "for (( i = 0; i < 3; i++ )); do true; done" == some 0
#guard statusOf "for (( i = 0; i < 3; i++ )); do false; done" == some 1
#guard statusOf "for (( i = 0; i < 0; i++ )); do false; done" == some 0
#guard statusOf "while false; do false; done" == some 0
#guard statusOf "until true; do false; done" == some 0
#guard statusOf "while true; do false; break; done" == none
#guard runSrc "return 3" == none

-- Assignments persist; prefix assignments do not.
#guard (runSrc "X=1").map (fun p => p.2.2) == some [("X", "1")]
#guard (runSrc "X=1; X=2").map (fun p => p.2.2) == some [("X", "2")]
#guard (runSrc "X=new echo $X").map (fun p => flowStatus p.1) == some 127
#guard (runSrc "X=new echo").map (fun p => flowStatus p.1) == some 127
#guard (runSrc "X=new echo $X").map (fun p => p.2.2) == some []
#guard (runSrc "X=1 true").map (fun p => p.2.2) == some []
#guard (runSrc "X=1; (X=2)").map (fun p => p.2.2) == some [("X", "1")]
#guard (runSrc "while false; do false; done").map (fun p => p.2.2) == some []

-- `exit` ends the enclosing shell; only a subshell converts it back.
#guard statusOf "exit 3; true" == some 3
#guard statusOf "exit 3 || true" == some 3
#guard statusOf "exit 3 && true" == some 3
#guard statusOf "if exit 3; then true; fi" == some 3
#guard statusOf "if false; then true; elif exit 3; then true; fi" == some 3
#guard statusOf "for i in 1 2; do exit 3; done; true" == some 3
#guard statusOf "while true; do exit 3; done; true" == some 3
#guard statusOf "for (( i = 0; i < 3; i++ )); do exit 3; done; true" == some 3
#guard statusOf "case x in x) exit 3 ;; esac; true" == some 3
#guard statusOf "case x in x) exit 3 ;& y) true ;; esac" == some 3
#guard statusOf "! exit 3" == some 3
#guard statusOf "! exit 0" == some 0
#guard statusOf "! exit 1" == some 1
#guard statusOf "exit 3; exit 5" == some 3
#guard statusOf "false; exit" == some 1
#guard statusOf "(exit 3)" == some 3
#guard statusOf "(exit 3; true)" == some 3
#guard statusOf "(exit 3) || true" == some 0
#guard statusOf "(exit 3) && false" == some 3
#guard statusOf "{ exit 3; }; X=a" == some 3
#guard (runSrc "{ exit 3; }; X=a").map (fun p => p.2.2) == some []
#guard (runSrc "(exit 3; X=a)").map (fun p => p.2.2) == some []
#guard (runSrc "(exit 3); X=a").map (fun p => p.2.2) == some [("X", "a")]
#guard (runSrc "X=1 exit 3; X=2").map (fun p => p.2.2) == some []
#guard (runSrc "exit 3; X=a").map (fun p => p.2.2) == some []
#guard runSrc "exit 1 2" == none
#guard runSrc "exit abc; true" == some (.exit 2, ({}, []))
