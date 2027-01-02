import BashLean.Semantics.ControlFlow
import BashLean.Semantics.FieldSplit

/-! Behavioural checks for `IFS` field splitting, driven through the
same `parseScript` + `evalScript` pipeline that `bashlean-eval`
uses, plus direct checks of `expandWordFields` on parsed words. -/

open BashLean.Semantics BashLean.Parser BashLean.OS BashLean.PosixFS BashLean.Syntax

/-- Run a source string from the default shell state with the
entry point's default fuel, exactly as `bashlean-eval` does. -/
def runEval (src : String) : Option FlowResult :=
  match parseScript {} src.toByteArray with
  | .parsed script _ => evalScript 1024 ({}, []) script
  | .failed _ => none

def evalStatus (src : String) : Option UInt8 := (runEval src).map (fun p => flowStatus p.1)

def wordFieldsOfCommand (env : Env) (cmd : Command) : Option (List String) :=
  match cmd with
  | .simple parts =>
    match parts.toList with
    | .word w :: _ => expandWordFields env w
    | _ => none
  | _ => none

def wordFieldsOfAndOr (env : Env) (andOr : AndOr) : Option (List String) :=
  match AndOrF.first andOr with
  | .commands _ first _ => wordFieldsOfCommand env first.value
  | .prefixOnly _ => none

/-- The fields `expandWordFields` gives for the first word of `src`
under `env`, or `none` when the source does not parse. -/
def wordFields (env : Env) (src : String) : Option (List String) :=
  match parseScript {} src.toByteArray with
  | .parsed script _ =>
    match script.body.final with
    | some andOr => wordFieldsOfAndOr env andOr
    | none => none
  | .failed _ => none

-- The issue case: an unquoted value with two commands runs both,
-- in order, instead of one unknown command named by the whole
-- value.
#guard evalStatus "X='true false'; $X" == some 0
#guard evalStatus "X='false true'; $X" == some 1
#guard evalStatus "X='true'; $X" == some 0
#guard evalStatus "X='false'; $X" == some 1

-- Splitting is on `IFS` (default space/tab/newline).
#guard wordFields [] "$X" == some []
#guard wordFields [("X", "a b")] "$X" == some ["a", "b"]
#guard wordFields [("X", " a  b ")] "$X" == some ["a", "b"]
#guard wordFields [("X", "a:b"), ("IFS", ":")] "$X" == some ["a", "b"]
#guard wordFields [("X", "a::b"), ("IFS", ":")] "$X" == some ["a", "", "b"]
#guard wordFields [("X", ":a"), ("IFS", ":")] "$X" == some ["", "a"]
#guard wordFields [("X", "a:"), ("IFS", ":")] "$X" == some ["a"]
#guard wordFields [("X", "::"), ("IFS", ":")] "$X" == some ["", ""]
#guard wordFields [("X", "a: b"), ("IFS", ": ")] "$X" == some ["a", "b"]
#guard wordFields [("X", " :a"), ("IFS", ": ")] "$X" == some ["", "a"]
#guard wordFields [("X", "a: "), ("IFS", ": ")] "$X" == some ["a"]
#guard wordFields [("X", "a:b"), ("IFS", "")] "$X" == some ["a:b"]
#guard wordFields [("X", "a b"), ("IFS", "")] "$X" == some ["a b"]
#guard wordFields [("X", "")] "$X" == some []
#guard wordFields [("X", " ")] "$X" == some []
#guard wordFields [("X", " ")] "\"$X\"" == some [" "]
#guard wordFields [("X", "a b")] "pre$X" == some ["prea", "b"]
#guard wordFields [("X", "a b")] "$X\"x\"" == some ["a", "bx"]
#guard wordFields [("X", "a b")] "\"$X\"" == some ["a b"]
#guard wordFields [("X", "a b")] "'$X'" == some ["$X"]
#guard wordFields [("X", "a b")] "$X y" == some ["a", "b"]

-- Brace alternatives split on their own before gluing.
#guard wordFields [] "{a,b}" == some ["a", "b"]
#guard wordFields [("X", "a b")] "{$X,y}" == some ["a", "b", "y"]
#guard wordFields [("X", "a b")] "pre{$X,post}" == some ["prea", "b", "prepost"]

-- A dynamic expansion still fails closed.
#guard wordFields [] "$(true)" == none
