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

/-- Run a source string in a given world, as `runSrc` does from the
default world. -/
def runSrcIn (w : World) (src : String) : Option FlowResult :=
  match parseScript {} src.toByteArray with
  | .parsed script _ => evalScript 64 (w, []) script
  | .failed _ => none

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

-- Each `!` negates, so an even number of them restores the status.
#guard statusOf "! ! true" == some 0
-- A double negation restores a nonzero predecessor's status too.
#guard statusOf "! ! (exit 7)" == some 7
#guard statusOf "false; ! ! (exit 7)" == some 7
#guard statusOf "! ! false" == some 1
#guard statusOf "! ! ! true" == some 1
#guard statusOf "! ! ! false" == some 0
#guard statusOf "! time ! true" == some 0
#guard statusOf "time ! ! true" == some 0
#guard statusOf "false; ! !" == some 0
#guard statusOf "true; ! !" == some 0
#guard statusOf "false; !" == some 1

-- `&` runs the chain in a concurrent subshell; this layer fails
-- closed instead of approximating it as `;`.
#guard statusOf "X=a & true" == none
#guard statusOf "false &" == none
#guard statusOf "true; false & true" == none

-- A body sees the condition's status, not the one before the
-- condition; the same holds for the next `elif` condition.
#guard statusOf "if (exit 4); then :; else (exit); fi" == some 4
#guard statusOf "false; if true; then (exit); fi" == some 0
#guard statusOf "if (exit 4); then :; elif (exit); then X=a; else X=b; fi" == some 0
#guard (runSrc "if (exit 4); then :; elif (exit); then X=a; else X=b; fi").map
  (fun p => Env.lookup p.2.2 "X") == some (some "b")
#guard statusOf "if true; then (exit 3); else (exit); fi" == some 3
#guard statusOf "if false; then (exit); else (exit 3); fi" == some 3
#guard statusOf "false; X=0; until [[ $X = 1 ]]; do X=1; false; done" == some 1
#guard statusOf "false; while false; do (exit); done" == some 0
#guard statusOf "false; until true; do (exit); done" == some 0
-- The loop body observes the condition's status: after the condition
-- succeeds once, the body runs and the loop ends with its status.
#guard statusOf "X=0; while [[ $X -eq 0 ]]; do X=1; done" == some 0
#guard statusOf "X=0; while [[ $X -eq 0 ]]; do X=1; [[ $X -eq 1 ]]; done" == some 0
#guard (runSrc "X=0; while [[ $X -eq 0 ]]; do X=1; [[ $X -eq 1 ]]; done").map
  (fun p => Env.lookup p.2.2 "X") == some (some "1")

-- An empty `for` list succeeds without running the body.
#guard statusOf "false; for i in; do :; done" == some 0
#guard statusOf "false; for i in; do false; done" == some 0
-- `for` without `in` iterates over the positional parameters, which
-- `Env` does not model, so it rejects rather than reporting success
-- with the body skipped; an explicit empty `in` still runs zero
-- iterations (above), and an explicit list still iterates.
#guard statusOf "for i; do :; done" == none
#guard statusOf "for i; do false; done" == none
#guard statusOf "X=1; for x; do X=2; done" == none
#guard (runSrc "X=1; for x; do X=2; done").isNone
#guard statusOf "false && for i; do :; done" == some 1
#guard statusOf "true && for i; do :; done" == none
#guard statusOf "for i in a b; do :; done" == some 0
#guard statusOf "for i in a b; do false; done" == some 1
#guard (runSrc "for i in a b; do X=$i; done").map (fun p => Env.lookup p.2.2 "X") ==
  some (some "b")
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
-- A successful search that never selects a body has result zero.
-- A selected empty action also succeeds, even after a failing command.
#guard statusOf "false; case x in esac" == some 0
#guard statusOf "false; case x in y) false ;; z) false; esac" == some 0
#guard statusOf "false; case x in x) ;; esac" == some 0
#guard statusOf "false; case x in x) esac" == some 0

-- Preserve the selected result across exhausted fall-through and
-- retesting, including an unmatched final arm without a terminator.
#guard statusOf "case x in x) false ;& esac" == some 1
#guard statusOf "case x in x) (exit 7) ;;& esac" == some 7
#guard statusOf "case x in x) false ;;& y) true ;; esac" == some 1
#guard statusOf "case x in a) true ;& x) (exit 7) ;;& y) true ;; z) true; esac" == some 7
#guard statusOf "case x in x) (exit 7) ;;& x) false ;;& y) true ;; esac" == some 1

-- An empty body replaces the result without running a command.
-- A later command can still observe its predecessor's status.
#guard statusOf "case x in x) (exit 7) ;;& x) ;;& y) false ;; esac" == some 0
#guard statusOf "case x in x) (exit 7) ;;& x) ;& y) (exit) ;; esac" == some 7
#guard statusOf "false; case x in x) ;;& x) (exit) ;; esac" == some 1

-- Fall-through skips the pattern completely. Retesting must still
-- reject a pattern that cannot be compiled.
def parsedButUnsupported (src : String) : Bool :=
  match parseScript {} src.toByteArray with
  | .parsed script rest => rest.isEmpty && (evalScript 64 ({}, []) script).isNone
  | .failed _ => false

#guard statusOf "case x in x) false ;& $P) (exit 7); esac" == some 7
#guard parsedButUnsupported "case x in x) false ;;& $P) (exit 7); esac"
#guard parsedButUnsupported "case x in x) false ;;& y) true ;; $P) (exit 7) ;; esac"

-- The first body changes X. Retesting uses the original subject and
-- keeps the assignments. The last result controls both connectors.
#guard (runSrc "X=x; case $X in x) X=y; false ;;& y) X=wrong ;; esac && X=bad || X+=z").map
  (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (0, some "yz")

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
-- A quoted empty pattern is a literal empty string: it matches
-- only the empty subject, so the arm selects or misses as usual.
#guard statusOf "case '' in '') false ;; esac" == some 1
#guard statusOf "case '' in '') true ;; esac" == some 0
#guard statusOf "case x in '') false ;; esac" == some 0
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
-- An omitted `in` iterates over positional parameters, which the
-- environment does not carry: the loop rejects instead of
-- reporting success with the body skipped. An explicit empty `in`
-- still runs zero iterations.
#guard runSrc "for i; do true; done" == none
#guard runSrc "for i; do false; done" == none
#guard runSrc "false; for i; do true; done" == none
#guard statusOf "for (( i = 0; i < 3; i++ )); do true; done" == some 0

-- `(( ... ))` errors keep the environment reached at the failure
-- and report status 1; the next command sees both. A bare `exit`
-- observes the previous status.
#guard (runSrc "B=9; (( B=2, 1 / 0 ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B")) == some (1, some "2")
#guard (runSrc "B=9; (( B=2, 2 ** -1 ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B")) == some (1, some "2")
#guard (runSrc "B=9; C=9; (( B=2, C /= (D=0) ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B", Env.lookup p.2.2 "C", Env.lookup p.2.2 "D")) == some (1, some "2", some "9", some "0")
#guard (runSrc "B=9; (( 0 && (B=2, 2 ** -1) ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B")) == some (1, some "9")
#guard (runSrc "B=9; (( B=2, 1 / 0, C=3 ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B", Env.lookup p.2.2 "C")) == some (1, some "2", none)
#guard statusOf "B=9; (( B=2, 1 / 0 )); exit" == some 1
#guard statusOf "B=9; (( B=2, 1 / 0 )); (( B=5 ))" == some 0
#guard (runSrc "B=9; (( B=2, 1 / 0 )); (( B=5 ))").map (fun p => Env.lookup p.2.2 "B") == some (some "5")
#guard statusOf "B=0; (( 0 && 2 ** (B[2 ** -1]) ))" == some 1
#guard statusOf "B=0; (( 2 ** (B[2 ** -1]) ))" == some 1
#guard statusOf "B=0; (( 0 && B[2 ** -1] ))" == some 1
#guard statusOf "B=0; (( 2 ** (B[0-1]) ))" == some 0
-- Subscript indices are checked only when reached: a skipped index
-- succeeds, a reached bad index errors with status 1.
#guard (runSrc "B=0; (( 0 && 2 ** (B[2 ** -1]) ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B")) == some (1, some "0")
#guard (runSrc "B=0; (( 0 && B[2 ** -1] ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B")) == some (1, some "0")
#guard (runSrc "B=0; (( 2 ** (B[2 ** -1]) ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B")) == some (1, some "0")
#guard (runSrc "B=9; (( 0 && (B=2, 2 ** -1) ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B")) == some (1, some "9")
#guard (runSrc "B=9; (( (B=2, 0) && 2 ** -1 ))").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "B")) == some (1, some "2")


#guard statusOf "for (( i = 0; i < 3; i++ )); do false; done" == some 1
#guard statusOf "for (( i = 0; i < 0; i++ )); do false; done" == some 0
#guard statusOf "while false; do false; done" == some 0
#guard statusOf "until true; do false; done" == some 0
#guard statusOf "while true; do false; break; done" == none
#guard statusOf "return 3" == some 2
#guard statusOf "return" == some 2
#guard statusOf "return 1 2" == some 1
#guard statusOf "return abc" == some 2
#guard statusOf "return 300" == some 2
#guard statusOf "false; return 7" == some 2
#guard statusOf "return 3; true" == some 0

-- `exit` ends the enclosing shell: following commands do not run,
-- chains and conditions stop, `!` passes it through unnegated, and
-- a subshell converts it back to an ordinary status.
#guard (runSrc "exit 3; true").map Prod.fst == some (.exit 3)
#guard statusOf "exit 3; true" == some 3
#guard statusOf "exit 3; X=2" == some 3
#guard (runSrc "X=1; exit 3; X=2").map (fun p => p.2.2) == some [("X", "1")]
#guard statusOf "true && exit 3 && true" == some 3
#guard statusOf "exit 3 && true" == some 3
#guard statusOf "false || exit 3 || true" == some 3
#guard statusOf "exit 3 || true" == some 3
#guard statusOf "! exit 3" == some 3
#guard (runSrc "! exit 3").map Prod.fst == some (.exit 3)
#guard statusOf "{ exit 3; }; true" == some 3
#guard statusOf "if exit 3; then true; fi" == some 3
#guard statusOf "if true; then exit 3; fi; true" == some 3
#guard statusOf "if false; then true; elif exit 3; then true; fi" == some 3
#guard statusOf "(exit 3)" == some 3
#guard (runSrc "(exit 3)").map Prod.fst == some (.normal 3)
#guard statusOf "(exit 3); true" == some 0
#guard statusOf "(exit 3) && false" == some 3
#guard statusOf "case x in x) exit 3 ;; esac; true" == some 3
#guard statusOf "case x in x) (exit 3) ;; esac; true" == some 0
#guard statusOf "case x in x) exit 3 ;& y) true ;; esac" == some 3
#guard statusOf "while true; do exit 3; done; true" == some 3
#guard statusOf "for i in a b; do exit 3; done; true" == some 3
#guard statusOf "for (( i = 0; i < 3; i++ )); do exit 3; done; true" == some 3
#guard statusOf "(( 1 )); exit 2" == some 2

-- Assignments persist; prefix assignments do not.
#guard (runSrc "X=1").map (fun p => p.2.2) == some [("X", "1")]
#guard (runSrc "X=1; X=2").map (fun p => p.2.2) == some [("X", "2")]
#guard (runSrc "X=new nosuchcmd $X").map (fun p => flowStatus p.1) == some 127
#guard (runSrc "X=new nosuchcmd").map (fun p => flowStatus p.1) == some 127
#guard (runSrc "X=new nosuchcmd $X").map (fun p => p.2.2) == some []
-- A builtin that is not modelled rejects: 127 would select a wrong branch.
#guard statusOf "if [ 1 = 1 ]; then true; else false; fi" == none
#guard statusOf "X=new echo $X" == some 1
#guard unmodelledBuiltins.all fun name => statusOf name == none

-- `echo` writes through descriptor `1`, so a redirection captures
-- it; on the default world descriptor `1` is closed, so a bare
-- `echo` reports `1` rather than writing anywhere.
#guard statusOf "echo hi > out" == some 0
#guard statusOf "echo" == some 1
#guard statusOf "echo -n hi > out" == some 0
#guard statusOf "echo -e \"a\\tb\" > out" == some 0
#guard statusOf "echo -- -n > out" == some 0
#guard statusOf "echo a || false" == some 1
#guard statusOf "echo a && false" == some 1

-- `umask` sets the current process's mask through the `umask`
-- syscall; the mask survives `restoreShellWorld` and later file
-- creation sees it through `applyUmask`. A query writes through
-- descriptor `1`, so a redirection captures it; on the default
-- world descriptor `1` is closed, so a bare query reports `1`.
def umaskOf (src : String) : Option UInt32 :=
  (runSrc src).bind fun p => (p.2.1.fs.procs.get p.2.1.pid).map (·.umask)
def umaskFileMode (src : String) : Option UInt32 :=
  (runSrc src).bind fun p => (p.2.1.resolve "out").toOption.map fun r => r.2.2.mode
#guard umaskOf "umask 027" == some 0o027
#guard umaskOf "umask 0777" == some 0o777
#guard statusOf "umask 7777" == some 1
#guard umaskOf "umask 7777" == some 0o022
#guard statusOf "umask 1000" == some 1
#guard umaskOf "umask 1000" == some 0o022
#guard umaskOf "umask 0002" == some 0o002
#guard umaskOf "umask 0" == some 0
#guard statusOf "umask 10000" == some 1
#guard umaskOf "umask 10000" == some 0o022
#guard statusOf "umask 888" == some 1
#guard statusOf "umask 8" == some 1
#guard statusOf "umask 22x" == some 1
#guard statusOf "umask ''" == some 1
#guard statusOf "umask +22" == some 1
#guard umaskOf "umask 027; umask 077" == some 0o077
#guard statusOf "umask 027; umask 888" == some 1
#guard umaskOf "umask 027; umask 888" == some 0o027
#guard umaskOf "umask 022 extra ignored" == some 0o022
#guard umaskOf "umask 022 077" == some 0o022
#guard umaskOf "umask -- 027" == some 0o027
#guard statusOf "umask -- -S" == some 1
#guard umaskOf "umask -" == some 0o022
#guard statusOf "umask -z" == some 2
#guard statusOf "umask -x" == some 2
#guard umaskOf "umask -z" == some 0o022
#guard umaskOf "umask 022; umask u=rwx,go=rx" == some 0o022
#guard umaskOf "umask 022; umask -S u=rx" == some 0o0222
#guard umaskOf "umask 022; umask -S u+r" == some 0o022
#guard umaskOf "umask 022; umask -S u-r" == some 0o0422
#guard umaskOf "umask 022; umask -S u=" == some 0o0722
#guard umaskOf "umask 022; umask -S go=" == some 0o0077
#guard umaskOf "umask 022; umask -S a=" == some 0o777
#guard umaskOf "umask 022; umask -S ug=rw" == some 0o0112
#guard umaskOf "umask 022; umask -S u=rw+x" == some 0o0022
#guard umaskOf "umask 022; umask -S u=rw+x-r" == some 0o0422
#guard umaskOf "umask 022; umask -S '=rwx'" == some 0o0000
#guard umaskOf "umask 022; umask -S u=rw," == some 0o022
#guard statusOf "umask 022; umask -S u=rw," == some 1
#guard statusOf "umask 022; umask -S ',u=r'" == some 1
#guard statusOf "umask 022; umask -S x=r" == some 1
#guard statusOf "umask 022; umask -S u=q" == some 1
#guard statusOf "umask 022; umask -S u" == some 1
#guard statusOf "umask 022; umask -S u=r,garbage" == some 1
#guard statusOf "umask 022; umask -S ''" == some 1
#guard umaskOf "umask 022; umask -S u=rw" == some 0o0122
#guard statusOf "umask > out" == some 0
#guard statusOf "umask -S > out" == some 0
#guard statusOf "umask -p > out" == some 0
#guard statusOf "umask -p -S > out" == some 0
#guard statusOf "umask -pS > out" == some 0
#guard statusOf "umask -Sp > out" == some 0
#guard statusOf "umask -p 027" == some 0
#guard umaskOf "umask -p 027" == some 0o027
#guard statusOf "umask -S 027" == some 0
#guard umaskOf "umask -S 027" == some 0o027
#guard statusOf "umask -ppS 077" == some 0
#guard umaskOf "umask -ppS 077" == some 0o077
#guard umaskOf "umask 077; umask 022; umask" == some 0o022
#guard umaskFileMode "umask 022; true > out" == some (0o666 &&& ~~~(0o022 &&& 0o777))
#guard umaskFileMode "umask 077; true > out" == some (0o666 &&& ~~~(0o077 &&& 0o777))
#guard umaskFileMode "umask -S 'u=rwx,go=rx'; true > out" == some (0o666 &&& ~~~(0o022 &&& 0o777))
#guard umaskFileMode "umask 000; true > out" == some 0o666
#guard symbolicMask 0o022 == "u=rwx,g=rx,o=rx"
#guard symbolicMask 0o777 == "u=,g=,o="
#guard symbolicMask 0 == "u=rwx,g=rwx,o=rwx"
#guard octalDigits 0o022 == "0022"
#guard octalDigits 0o777 == "0777"
#guard octalDigits 0 == "0000"

-- `let` evaluates its arguments as arithmetic expressions, in order,
-- threading the environment; an error stops the remaining arguments
-- and keeps the environment reached at the failure, while a zero
-- value only sets the status and the next argument still runs.
-- `return` reports `2` outside a function, for every argument shape.
#guard statusOf "let" == some 1
#guard statusOf "let \"\"" == some 1
#guard statusOf "let \"1\"" == some 0
#guard statusOf "let \"0\"" == some 1
#guard statusOf "let \"x=1\" \"\"" == some 1
#guard statusOf "let \"12\" \"0\"" == some 1
#guard statusOf "let \"x=1+2\"" == some 0
#guard statusOf "let \"x=0\"" == some 1
#guard statusOf "let \"x=1\" \"x=x+1\" \"x\"" == some 0
#guard statusOf "let \"x=1\" \"x=0\"" == some 1
#guard statusOf "let \"bad syntax\"" == some 1
#guard statusOf "let \"1/0\" \"y=9\"" == some 1
#guard statusOf "let \"x=1\" \"1/0\" \"y=9\"" == some 1
#guard statusOf "let \"bad\" \"y=9\"" == some 0
#guard (runSrc "let \"x=1+2\"").map (fun p => Env.lookup p.2.2 "x") == some (some "3")
#guard (runSrc "let \"x=1\" \"x=x+1\" \"x\"").map (fun p => Env.lookup p.2.2 "x") == some (some "2")
#guard (runSrc "let \"x=1\" \"1/0\" \"y=9\"").map (fun p => Env.lookup p.2.2 "x") == some (some "1")
#guard (runSrc "let \"x=1\" \"1/0\" \"y=9\"").map (fun p => Env.lookup p.2.2 "y") == some none
#guard (runSrc "let \"bad\" \"y=9\"").map (fun p => Env.lookup p.2.2 "y") == some (some "9")
#guard (runSrc "X=9 let \"X+1\"").map (fun p => Env.lookup p.2.2 "X") == some none
#guard (runSrc "x=1; x=5 let \"x+1\"").map (fun p => Env.lookup p.2.2 "x") == some (some "1")
#guard (runSrc "x=1; x=5 let \"x=7\"").map (fun p => Env.lookup p.2.2 "x") == some (some "1")
#guard statusOf "X=9 let \"X+1\"" == some 0
#guard statusOf "X=9 return 5" == some 2
#guard (runSrc "X=9 return 5").map (fun p => Env.lookup p.2.2 "X") == some none
-- Without a command word, the assignments come before the redirections.
#guard statusOf "X=2 < nofile" == some 1
#guard statusOf "X=2 < nofile; [[ $X == 2 ]]" == some 0
#guard statusOf "X=f; X=g > \"$X\"; : < g" == some 0
#guard statusOf "X=f; X=g : > \"$X\"; : < f" == some 0
#guard statusOf "X=f; > \"$X\" X=g; : < g" == some 0
#guard statusOf "X=old; < nofile X=new; [[ $X == new ]]" == some 0
#guard statusOf "X=first < nofile X=last; [[ $X == last ]]" == some 0
#guard statusOf "X=old; X=new < nofile || [[ $X == new ]]" == some 0
#guard statusOf "X=1 > f < nofile; : < f" == some 0
-- The expanded fields decide whether there is a command word.
#guard statusOf "X=old; X=new $UNSET; [[ $X == new ]]" == some 0
#guard statusOf "X=old; X=new \"$UNSET\"; [[ $X == new ]]" == some 1
#guard statusOf "X=old; X=new $UNSET < nofile; [[ $X == new ]]" == some 0
#guard statusOf "\"$UNSET\"" == some 127
#guard statusOf "false; $UNSET" == some 0
#guard statusOf "$UNSET false" == some 1
#guard statusOf "$UNSET exit 3" == some 3
#guard statusOf "${U:-} exit 7" == some 7
#guard statusOf "${U:-$V} exit 7" == some 7
#guard statusOf "\"${U:-}\" exit 7" == some 127
#guard statusOf "${U:-\"a\"}" == some 127
-- An operand can give a quoted empty field: Bash has 127 for the first
-- script and 7 for the second. The model rejects both.
#guard parsedButUnsupported "X=; ${X+\"\"} exit 7"
#guard parsedButUnsupported "${U:-\"\"} exit 7"
#guard parsedButUnsupported "${U:+\"\"} exit 7"
#guard parsedButUnsupported "${U:-${V:-''}} exit 7"
#guard statusOf "X=old; X=new ${U:-\"\"}; [[ $X == old ]]" == none
-- The words expand before the prefix assignments.
#guard statusOf "X=true; X=false $X" == some 0
#guard statusOf "X=3; X=4 exit $X" == some 3
-- The quoted forms: the argument still expands against the caller's
-- value, so `exit` reports 7 and the command word still names `true`.
#guard statusOf "X=7; X=9 exit \"$X\"" == some 7
#guard statusOf "X=true; X=false \"$X\"" == some 0
-- A prefix assignment to an external command does not leak back.
#guard (runSrc "X=old; X=new true").map (fun p => Env.lookup p.2.2 "X") == some (some "old")
-- Assignment-only commands keep the new value.
#guard (runSrc "X=1; X=2").map (fun p => Env.lookup p.2.2 "X") == some (some "2")

/-- Build a world through `OS.run` with an executable `tool` only
under `/bin`, so the caller `PATH` (which lacks `/bin`) cannot find
it, but a prefix `PATH=/bin` can. -/
def toolWorld : World :=
  let (a, _, w1) := OS.run {} (.syscall (.mkdir "/bin"))
  let (b, _, w2) := OS.run w1 (.syscall (.open "/bin/tool" { access := .rdwr, creat := true }))
  let (c, _, w3) := OS.run w2 (.syscall (.chmod "/bin/tool" 0o755))
  match a, b, c with
  | .ok _, .ok _, .ok _ => w3
  | _, _, _ => {}

-- The argument expands against the caller's `X=old` while the
-- command runs with the temporary environment: the loaded image
-- sees argv `["tool", "old"]` and `X=new`, and the shell keeps
-- `X=old`. The image is checked at `runExternal`, before
-- `restoreShellWorld` puts the caller's image back.
#guard ((runExternal toolWorld [("X", "new"), ("PATH", "/bin")] "tool" ["old"]).map
    fun p => (p.2.argv, Env.lookup p.2.environ "X")) == some (["tool", "old"], some "new")
#guard toolWorld.pathLookup [("X", "old")] "tool" == none
#guard ((runSrcIn toolWorld "X=old; PATH=/bin X=new tool \"$X\"").map
    fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (0, some "old")

-- A quoted builtin name, and a name from an expansion, reject too.
#guard statusOf "\"echo\" a" == some 1
#guard statusOf "C=echo; $C a" == some 1
#guard (runSrc "X=1 true").map (fun p => p.2.2) == some []
#guard (runSrc "X=1; (X=2)").map (fun p => p.2.2) == some [("X", "1")]
#guard (runSrc "while false; do false; done").map (fun p => p.2.2) == some []

-- `[[ ]]` pattern comparisons: the right operand is a glob pattern.
-- Unquoted `*` / `?` / `[...]` are operators, quoted parts are
-- literal, and unquoted parameter expansions are re-read as glob
-- syntax. An unquoted arithmetic expansion is expanded first and
-- its bytes re-read as glob syntax too.
#guard statusOf "X=hello; [[ $X = h* ]]" == some 0
#guard statusOf "X=hello; [[ $X == h* ]]" == some 0
#guard statusOf "X=hello; [[ $X != h* ]]" == some 1
#guard statusOf "X=hello; [[ $X = \"h*\" ]]" == some 1
#guard statusOf "X=hello; [[ $X = 'h*' ]]" == some 1
#guard statusOf "X=hello; [[ $X = h\\* ]]" == some 1
#guard statusOf "X=hello; [[ $X = \\h* ]]" == some 0
#guard statusOf "X='h*'; [[ $X = h* ]]" == some 0
#guard statusOf "X='h*'; [[ $X = \"h*\" ]]" == some 0
#guard statusOf "X='h*'; [[ $X != h* ]]" == some 1
#guard statusOf "X=hello; PAT=\"h*\"; [[ $X = $PAT ]]" == some 0
#guard statusOf "X=hello; PAT=\"h*\"; [[ $X = \"$PAT\" ]]" == some 1
#guard statusOf "X=hello; PAT=\"h*\"; [[ $X != $PAT ]]" == some 1
#guard statusOf "X=hello; [[ $X = h${UNSET}* ]]" == some 0
#guard statusOf "X=hello; [[ $X = $UNSET ]]" == some 1
#guard statusOf "X=hello; [[ $X = $((1))h* ]]" == some 1
#guard statusOf "X=hello; [[ $X = h* && $X = *o ]]" == some 0
#guard statusOf "X=hello; [[ ! $X = h* ]]" == some 1
#guard statusOf "X=hello; [[ $X = h?llo ]]" == some 0
#guard statusOf "X=hello; [[ $X = [h]ello ]]" == some 0
#guard statusOf "X=hello; [[ $X = [!h]ello ]]" == some 1
#guard statusOf "X=hello; [[ $X = [a-z]ello ]]" == some 0
#guard statusOf "X=hello; [[ $X = h* || $X = zz ]]" == some 0

-- Separated POSIX classes `[[:alpha:]][[:digit:]]` are two
-- one-character tokens: they consume two characters. A union
-- `[[:alpha:][:digit:]]` inside one bracket is a single token.
-- A quoted pattern is a literal, not a class.
#guard statusOf "[[ a == [[:alpha:]][[:digit:]] ]]" == some 1
#guard statusOf "[[ a7 == [[:alpha:]][[:digit:]] ]]" == some 0
#guard statusOf "[[ 7 == [[:alpha:]][[:digit:]] ]]" == some 1
#guard statusOf "[[ a == [[:alpha:][:digit:]] ]]" == some 0
#guard statusOf "[[ 7 == [[:alpha:][:digit:]] ]]" == some 0
#guard statusOf "[[ a7 == [[:alpha:][:digit:]] ]]" == some 1
#guard statusOf "[[ a == '[[:alpha:]]' ]]" == some 1
#guard statusOf "case a7 in [[:alpha:]][[:digit:]]) (exit 7) ;; *) (exit 9) ;; esac" == some 7
#guard statusOf "case a in [[:alpha:]][[:digit:]]) (exit 7) ;; *) (exit 9) ;; esac" == some 9
#guard statusOf "case 7 in [[:alpha:]][[:digit:]]) (exit 7) ;; *) (exit 9) ;; esac" == some 9
#guard statusOf "case a7 in [[:alpha:][:digit:]]) (exit 7) ;; *) (exit 9) ;; esac" == some 9
#guard statusOf "case a in [[:alpha:][:digit:]]) (exit 7) ;; *) (exit 9) ;; esac" == some 7
#guard statusOf "X=hello; [[ $X =~ ^h ]]" == none

-- `[[ ]]` numeric comparisons evaluate operands as arithmetic:
-- hex, octal, base#digits, expressions, and non-numeric or unset
-- operands read as 0. String ordering stays for `<` / `>`.
#guard statusOf "[[ 5 -eq 5 ]]" == some 0
#guard statusOf "[[ 5 -eq 06 ]]" == some 1
#guard statusOf "[[ 0x5 -eq 5 ]]" == some 0
#guard statusOf "[[ 010 -eq 8 ]]" == some 0
#guard statusOf "[[ 2#10 -eq 2 ]]" == some 0
#guard statusOf "[[ -5 -lt 0 ]]" == some 0
#guard statusOf "[[ 1+1 -eq 2 ]]" == some 0
#guard statusOf "X=hello; [[ $X -eq 1 ]]" == some 1
#guard statusOf "X=hello; [[ $X -ne 1 ]]" == some 0
#guard statusOf "X=hello; [[ $X -lt 6 ]]" == some 0
#guard statusOf "X=hello; [[ $X -gt 6 ]]" == some 1
#guard statusOf "[[ \"\" -eq 0 ]]" == some 0
#guard statusOf "[[ $UNSET -eq 0 ]]" == some 0
#guard statusOf "X=05; [[ $X -eq 5 ]]" == some 0
#guard statusOf "[[ 9223372036854775807 -eq 9223372036854775807 ]]" == some 0
#guard statusOf "[[ 9223372036854775808 -eq 9223372036854775808 ]]" == some 0
#guard statusOf "X=5; [[ $X -eq 5 ]]" == some 0
#guard statusOf "X=5; [[ $X -ne 6 ]]" == some 0
#guard statusOf "X=5; [[ $X -le 5 ]]" == some 0
#guard statusOf "X=5; [[ $X -ge 6 ]]" == some 1
#guard statusOf "X=hello; [[ $X < \"i\" ]]" == some 0

-- Quoted vs unquoted empty expansions have different field counts:
-- unquoted $X yields no argument, quoted "$X" yields one empty one.
#guard statusOf "false; exit $X" == some 1
#guard statusOf "false; exit \"$X\"" == some 2
#guard statusOf "X=; false; exit $X" == some 1
#guard statusOf "X=; false; exit \"$X\"" == some 2
#guard statusOf "false; exit pre${X}" == some 2
#guard statusOf "false; for i in $X; do exit 5; done" == some 0
#guard statusOf "false; for i in \"$X\"; do exit 5; done" == some 5
#guard statusOf "X=hello; [[ $X > \"i\" ]]" == some 1

-- Extended patterns (`?(…)`, `*(…)`, `+(…)`, `@(…)` and `!(…)`)
-- in `case` and `[[ … ]]`, parsed with extglob enabled. Values
-- below were probed against GNU Bash 5.3.0; they match Bash 5.2.
def runExtSrc (src : String) : Option FlowResult :=
  match parseScript { extglob := true } src.toByteArray with
  | .parsed script _ => evalScript 64 ({}, []) script
  | .failed _ => none

def extStatusOf (src : String) : Option UInt8 :=
  (runExtSrc src).map (fun p => flowStatus p.1)

-- `@(…)` matches exactly one alternative.
#guard extStatusOf "case abc in @(a|b)*) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case xyz in @(a|b)*) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case a in @(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case b in @(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case c in @(a|b)) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case ac in @(a|b)@(c|d)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case a in @(a|b)@(c|d)) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case ab in @([a-z][a-z])) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case ab in @([a-z]*)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case '' in @()) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case abc in *(@(a|b)*)c) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case ac in *(@(a|b)*)c) false ;; *) true ;; esac" == some 1

-- `?(…)` matches zero or one alternative, from any arm.
#guard extStatusOf "case '' in ?(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case a in ?(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case b in ?(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case c in ?(a|b)) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case ab in ?(a|b)) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case '' in ?()) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case a in ?()) false ;; *) true ;; esac" == some 0

-- `*(…)` matches zero or more repetitions; `+(…)` one or more.
#guard extStatusOf "case '' in *(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case aaa in *(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case b in *(a)) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case aa in *(a)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case ba in +(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case aa in +(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case '' in +(a|b)) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case a in +(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case '' in +()) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case a in +()) false ;; *) true ;; esac" == some 0

-- `!(…)` matches any string no alternative matches in full.
#guard extStatusOf "case aXb in !(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case a in !(a|b)) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case '' in !(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case ab in !(a|b)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case ab in !([a-z][a-z])) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case a in !(a)) false ;; *) true ;; esac" == some 0
#guard extStatusOf "case '' in !(a)) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case a in !()) false ;; *) true ;; esac" == some 1
#guard extStatusOf "case '' in !()) false ;; *) true ;; esac" == some 0

-- The same patterns as `[[ … ]]` right operands.
#guard extStatusOf "[[ hello = h@(e|l)* ]]" == some 0
#guard extStatusOf "[[ hello = h@(x|y)* ]]" == some 1
#guard extStatusOf "[[ hello = h@(e|l)llo ]]" == some 0
#guard extStatusOf "[[ hello != h@(e|l)* ]]" == some 1
#guard extStatusOf "[[ aa = +(a|b) ]]" == some 0
#guard extStatusOf "[[ aa = +(a) ]]" == some 0
#guard extStatusOf "[[ aXb = !(a|b) ]]" == some 0
#guard extStatusOf "[[ a = !(a|b) ]]" == some 1
#guard extStatusOf "[[ '' = ?(a|b) ]]" == some 0
#guard extStatusOf "[[ b = ?(a|b) ]]" == some 0
#guard extStatusOf "[[ c = ?(a|b) ]]" == some 1
#guard extStatusOf "[[ ab = ?(a|b) ]]" == some 1
#guard extStatusOf "[[ '' = *(a|b) ]]" == some 0
#guard extStatusOf "[[ hello = h?(e|l)* ]]" == some 0
#guard extStatusOf "[[ hello = @(h*|x) ]]" == some 0
#guard extStatusOf "[[ hello = @('h*'|x) ]]" == some 1

-- `*(a))` is a valid zero-or-more pattern: it matches the empty
-- prefix and no `a` in `abc`, so the arm misses and the case
-- succeeds with status zero.
#guard extStatusOf "case abc in *(a)) false ;; esac" == some 0
#guard extStatusOf "case aaa in *(a)) false ;; esac" == some 1

-- Redirection effects survive descriptor restoration. A created
-- file stays visible to the next command, a later failing
-- redirection keeps the earlier create, and a subshell keeps its
-- filesystem writes while its environment does not leak back.
#guard statusOf ": > ./out; : < ./out" == some 0
#guard statusOf ": > ./out; : > ./nope/missing" == some 1
#guard statusOf ": > ./out; : < ./out" == some 0
#guard statusOf ": > ./out; false" == some 1
#guard statusOf "(X=2; : > ./subout); : < ./subout" == some 0
#guard (runSrc "(X=2; : > ./subout); : < ./subout").map (fun p => Env.lookup p.2.2 "X") == some none
#guard (runSrc ": > ./out").map (fun p => p.2.1.fs.procs.get 1) ==
  some (some (⟨0, 0, 0x0012, 0, [], []⟩ : ProcState))
#guard (runSrc ": > ./out").map (fun p => p.2.1.fs.inodes.length) == some 2
#guard (runSrc ": > ./out").map (fun p => p.2.1.fs.nextIno) == some 2
#guard (runSrc ": > ./out; : > ./out").map (fun p => p.2.1.fs.inodes.length) == some 2
#guard (runSrc "(X=2; : > ./subout)").map (fun p => p.2.1.fs.procs.length) == some 1
#guard (runSrc "(X=2; : > ./subout)").map (fun p => p.2.1.fs.inodes.length) == some 2
#guard (runSrc ": > ./out; X=1").map (fun p => Env.lookup p.2.2 "X") == some (some "1")
#guard (runSrc ": > ./out; X=1").map (fun p => p.2.1.fs.inodes.length) == some 2
#guard statusOf "{ : > ./grp; }; : < ./grp" == some 0
#guard statusOf ": > ./out; : > ./out < /nonexistent" == some 1
#guard statusOf ": > ./out; : > ./out < /nonexistent; : < ./out" == some 0

-- Numeric comparisons: an arithmetic error in either operand is
-- false (status 1), not numeric zero, and the environment reached
-- at the error persists; a successful increment persists for the
-- next condition and command, and a short-circuited operand never
-- runs. Unset and non-numeric operands still read as `0`.
#guard statusOf "[[ 1/0 -eq 0 ]]" == some 1
#guard statusOf "[[ 0 -eq 1/0 ]]" == some 1
#guard statusOf "[[ 08 -eq 0 ]]" == some 1
#guard statusOf "[[ 0 -eq 08 ]]" == some 1
#guard statusOf "[[ unsetname -eq 0 ]]" == some 0
#guard statusOf "[[ hello -eq 0 ]]" == some 0
#guard statusOf "[[ 1 -eq 1 ]]" == some 0
#guard (runSrc "X=1; [[ X++ -eq 08 ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (1, some "2")
#guard (runSrc "X=1; [[ 08 -eq X++ ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (1, some "1")
#guard (runSrc "X=1; [[ 1/0 -eq X++ ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (1, some "1")
#guard (runSrc "X=1; [[ X++ -eq 1/0 ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (1, some "2")
#guard (runSrc "X=0; [[ ++X -eq 1 ]] && [[ $X -eq 1 ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (0, some "1")
#guard (runSrc "X=0; [[ X++ -eq 0 ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (0, some "1")
#guard (runSrc "X=1; [[ 1 -eq 1 || X++ -eq 9 ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (0, some "1")
#guard (runSrc "X=1; [[ 1 -eq 2 && X++ -eq 9 ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (1, some "1")
#guard (runSrc "X=0; [[ X++ -eq 0 && X -eq 1 ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (0, some "1")
#guard (runSrc "X=5; [[ ! X++ -eq 5 ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (1, some "6")
#guard (runSrc "X=5; [[ (X++ -eq 5) ]]").map (fun p => (flowStatus p.1, Env.lookup p.2.2 "X")) == some (0, some "6")
#guard (runSrc "[[ $'1\r+2' -eq 0 ]]").map (fun p => flowStatus p.1) == some 1
#guard (runSrc "[[ 0 -eq $'1\r+2' ]]").map (fun p => flowStatus p.1) == some 1

-- Brace syntax stays literal in `[[ ... ]]` value operands (GNU Bash 5.2):
-- no alternative or sequence expansion on either side of a comparison,
-- including unary operands and numeric comparisons, where the literal
-- text fails arithmetic as Bash reports.
#guard statusOf "[[ {a,b} = \"{a,b}\" ]]" == some 0
#guard statusOf "[[ {a,b} == \"{a,b}\" ]]" == some 0
#guard statusOf "[[ {a,b} != \"{a,b}\" ]]" == some 1
#guard statusOf "[[ \"{a,b}\" = {a,b} ]]" == some 0
#guard statusOf "[[ a = {a,b} ]]" == some 1
#guard statusOf "[[ {a,b} = {a,b} ]]" == some 0
#guard statusOf "[[ {1..1} = \"{1..1}\" ]]" == some 0
#guard statusOf "[[ {1..1} = 1 ]]" == some 1
#guard statusOf "[[ {1..1} -eq 1 ]]" == some 1
#guard statusOf "[[ -n {a,b} ]]" == some 0
#guard statusOf "[[ -z {a,b} ]]" == some 1
#guard statusOf "[[ {a,b} ]]" == some 0
#guard statusOf "[[ {a,b} > a ]]" == some 0
#guard statusOf "[[ {a,b} < a ]]" == some 1
-- Glob punctuation is literal in value operands too, and the pattern
-- side keeps its meaning: `*` as a pattern matches the literal `*`.
#guard statusOf "[[ a*b = \"a*b\" ]]" == some 0
#guard statusOf "[[ * = \"*\" ]]" == some 0
#guard statusOf "[[ ? = \"?\" ]]" == some 0
#guard statusOf "[[ [a] = \"[a]\" ]]" == some 0
#guard statusOf "[[ x = * ]]" == some 0
-- A brace-free conditional operand still evaluates normally.
#guard statusOf "[[ p1 = p1 ]]" == some 0
-- Bash stops at the first arithmetic error: each effect before it stays, and
-- no later effect occurs.
#guard statusOf "A=5; (( A++ + )); [[ $A == 6 ]]" == some 0
#guard statusOf "A=5; (( A++ A )); [[ $A == 6 ]]" == some 0
#guard statusOf "A=5; (( 3 < A++ * ^ 0 )); [[ $A == 6 ]]" == some 0
#guard statusOf "A=5; (( A++ 1a )); [[ $A == 6 ]]" == some 0
#guard statusOf "B=5; (( 3 & & (B=7) )); [[ $B == 5 ]]" == some 0
#guard statusOf "B=5; (( 1 <= & (B *= B) )); [[ $B == 5 ]]" == some 0
#guard statusOf "B=5; (( 0 && (B=7) * )); [[ $B == 5 ]]" == some 0
-- A complete assignment stays, also in an open group.
#guard statusOf "B=5; (( B=3 x )); [[ $B == 3 ]]" == some 0
#guard statusOf "B=5; (( 1 + (B=3 x) )); [[ $B == 3 ]]" == some 0
#guard statusOf "B=5; (( B=3 + )); [[ $B == 5 ]]" == some 0
-- An assignment operator after a value fails before the outer assignment.
#guard statusOf "A=5; C=1; (( C = A++ = 2 )); [[ $A == 6 && $C == 1 ]]" == some 0
-- Bash reads one token ahead, so an invalid token fails before the assignment.
#guard statusOf "B=5; (( B=3 08 )); [[ $B == 5 ]]" == some 0
#guard statusOf "B=5; (( B=3, 08 )); [[ $B == 3 ]]" == some 0
#guard statusOf "B=5; (( B=3 @ )); [[ $B == 5 ]]" == some 0
#guard statusOf "B=5; (( B=3, @ )); [[ $B == 3 ]]" == some 0
#guard statusOf "B=5; (( B=3 A 08 )); [[ $B == 5 ]]" == some 0
#guard statusOf "A=5; (( ++A 08 )); [[ $A == 5 ]]" == some 0
#guard statusOf "A=5; (( ++A * )); [[ $A == 6 ]]" == some 0
-- Bash reads the value of a name after it reads the next token, before it knows
-- whether the name is valid there.
#guard statusOf "B=5; C=1; X='B++'; (( X 08 )) && S=0 || S=1; [[ $S == 1 && $B == 5 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( 1 X )) && S=0 || S=1; [[ $S == 1 && $B == 6 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( X X )) && S=0 || S=1; [[ $S == 1 && $B == 7 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( 0 && 1 X )) && S=0 || S=1; [[ $S == 1 && $B == 5 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( C = 3 X = 2 )) && S=0 || S=1; [[ $S == 1 && $B == 5 && $C == 3 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( C = B X )) && S=0 || S=1; [[ $S == 1 && $B == 6 && $C == 5 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( C = X Y 08 )) && S=0 || S=1; [[ $S == 1 && $B == 5 && $C == 1 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( X[0] 08 )) && S=0 || S=1; [[ $S == 1 && $B == 5 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( 1 X[B++] )) && S=0 || S=1; [[ $S == 1 && $B == 6 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( C = 3 [ )) && S=0 || S=1; [[ $S == 1 && $C == 1 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( 1 + X = 2 )) && S=0 || S=1; [[ $S == 1 && $B == 5 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( X[B++ )) && S=0 || S=1; [[ $S == 1 && $B == 5 ]]" == some 0
-- Bash does not evaluate a subscript that has no end. `X[]` has the value 0.
#guard statusOf "B=5; C=1; X='B++'; (( C=3, X[B++ @ )) && S=0 || S=1; [[ $S == 1 && $B == 5 && $C == 3 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( C=3, X[B++ + 1 )) && S=0 || S=1; [[ $S == 1 && $B == 5 && $C == 3 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( 1 X[] )) && S=0 || S=1; [[ $S == 1 && $B == 5 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( C = 2 X[] )) && S=0 || S=1; [[ $S == 1 && $B == 5 && $C == 2 ]]" == some 0
#guard statusOf "B=5; C=1; X='B++'; (( C = B X[] 08 )) && S=0 || S=1; [[ $S == 1 && $B == 5 && $C == 1 ]]" == some 0
-- `[` starts a subscript only directly after a name.
#guard statusOf "B=5; X='B++'; (( 1 X[B++] )) && S=0 || S=1; [[ $S == 1 && $B == 6 ]]" == some 0
#guard statusOf "B=5; X='B++'; (( 1 X [B++] )) && S=0 || S=1; [[ $S == 1 && $B == 5 ]]" == some 0
#guard statusOf "B=5; X=1; (( B++ + X [0] )) && S=0 || S=1; [[ $S == 1 && $B == 6 ]]" == some 0
-- A syntax error inside the value of a name also keeps the effects before it.
#guard statusOf "B=5; X='B++, 1 +'; (( 1 X )) && S=0 || S=1; [[ $S == 1 && $B == 6 ]]" == some 0
#guard statusOf "B=5; X='B++, 1 +'; (( X + 2 )) && S=0 || S=1; [[ $S == 1 && $B == 6 ]]" == some 0
#guard statusOf "B=5; X='B++, Y'; Y='B++ +'; (( X )) && S=0 || S=1; [[ $S == 1 && $B == 7 ]]" == some 0
#guard statusOf "A=5; C=1; X='C=8'; (( ++A X = 2 )); [[ $A == 6 && $C == 8 ]]" == some 0
#guard statusOf "A=5; C=1; (( C = (7) ++A )); [[ $A == 5 && $C == 7 ]]" == some 0
#guard statusOf "A=5; C=1; (( C = ++A ++A )); [[ $A == 6 && $C == 1 ]]" == some 0
-- The first branch of a conditional runs before Bash reads the second branch.
#guard statusOf "B=5; (( 1 ? (B=2) : 2 ** -1 )); [[ $B == 2 ]]" == some 0
#guard statusOf "B=5; (( 1 ? B=2 : )); [[ $B == 2 ]]" == some 0
#guard statusOf "B=5; (( 1 ? B=2 )); [[ $B == 2 ]]" == some 0

