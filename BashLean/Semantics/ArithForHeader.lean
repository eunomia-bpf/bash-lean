import BashLean.Semantics.ArithReplay
import BashLean.Semantics.StaticWord
import BashLean.Syntax.Ast

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS

/-- The outcome of evaluating an init or step field of a
`for (( … ))` header. `ok` carries the environment reached, `err`
carries the environment reached at the failure, and `rejected`
marks a field outside the modelled fragment, where the whole loop
fails closed. -/
inductive ArithForHeader where
  | ok : Env → ArithForHeader
  | err : Env → ArithForHeader
  | rejected : ArithForHeader
  deriving Repr, DecidableEq

/-- The environment a header field leaves behind, when it is not
rejected. -/
def ArithForHeader.env? : ArithForHeader → Option Env
  | .ok env => some env
  | .err env => some env
  | .rejected => none

/-- Evaluate an init or step field of a `for (( … ))` header. An
absent field is a no-op; a present field must expand statically
and evaluate. An arithmetic error keeps the environment reached at
the failure, while a field outside the static fragment rejects the
loop. -/
def evalArithForField (env : Env) (field : Option Word) : ArithForHeader :=
  match field with
  | none => .ok env
  | some w =>
    match staticString? env w with
    | none => .rejected
    | some src =>
      match evalArithText env src with
      | .err env' => .err env'
      | .ok _ env' => .ok env'

/-- The outcome of evaluating the test field of a
`for (( … ))` header. `go` and `stop` carry the environment
reached by a successful evaluation, `err` carries the environment
reached at the failure, and `rejected` marks a test outside the
modelled fragment, where the whole loop fails closed. -/
inductive ArithForTest where
  | go : Env → ArithForTest
  | stop : Env → ArithForTest
  | err : Env → ArithForTest
  | rejected : ArithForTest
  deriving Repr, DecidableEq

/-- Evaluate the test field of a `for (( … ))` header. An absent
test always passes. A test that evaluates to zero stops the loop,
one that evaluates to a nonzero value continues it, and an
arithmetic error keeps the environment reached at the failure. -/
def evalArithForTest (env : Env) (field : Option Word) : ArithForTest :=
  match field with
  | none => .go env
  | some w =>
    match staticString? env w with
    | none => .rejected
    | some src =>
      match evalArithText env src with
      | .err env' => .err env'
      | .ok v env' => if v != 0 then .go env' else .stop env'

end BashLean.Semantics
