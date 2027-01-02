import BashLean.Semantics.ArithParse
import BashLean.OS.Env

namespace BashLean.Semantics

open BashLean.OS

/-- The outcome of evaluating an arithmetic expression. `ok` carries
the value and the environment reached. `err` carries the
environment reached at the failure: assignments and increments
completed before a division by zero, a negative exponent or a
recursive variable failure stay in effect, as in Bash, while the
failing write itself never commits. Fuel exhaustion and a
variable whose text does not parse are also `err`, with the
environment reached so far. -/
inductive ArithResult where
  | ok : Int → Env → ArithResult
  | err : Env → ArithResult
  deriving Repr, DecidableEq

mutual
/-- Gate a branch that evaluation would skip: a statically negative
`2 ** <constant>` exponent inside it still errors, with the
environment as it stands, but the branch's other effects never
run. The gate only descends through the skipped branch's own
operators and assignment right-hand sides; a subscript index is
opaque, since the index is checked only when it is evaluated. -/
def gateNegExp (env : Env) (e : Arith) : ArithResult :=
  if staticallyNegExp e then .err env else .ok 0 env

/-- The scalar element of `name` at an already-evaluated index, in
the environment produced by evaluating the index: index `0` reads
the scalar variable, every other index reads as `0` (the `Env`
holds no distinct array elements). -/
def scalarRead (fuel : Nat) (env : Env) (name : String) (idx : Int) :
    ArithResult :=
  if idx = 0 then lookupArith fuel env name else .ok 0 env

/-- Write `v` into the scalar element of `name` at an
already-evaluated index, in the environment produced by evaluating
the index and the value. Index `0` updates the scalar variable;
every other index names a distinct array element that the scalar
`Env` cannot hold, so the environment is left unchanged. -/
def scalarWrite (env : Env) (name : String) (idx v : Int) : Int × Env :=
  if idx = 0 then (v, Env.set env name (toString v)) else (v, env)
/-- Evaluate an arithmetic expression, threading the `Env` so
assignments persist. A division by zero, a negative exponent, a
recursive variable failure or fuel exhaustion yields `err` with
the environment reached at the failure. Fuel bounds both
expression depth and the recursion through variable values. -/
def evalArith : Nat → Env → Arith → ArithResult
  | _, env, .lit n => .ok (wrap64 n) env
  | 0, env, _ => .err env
  | fuel + 1, env, .var name => lookupArith fuel env name
  | fuel + 1, env, .neg e =>
    match evalArith fuel env e with
    | .ok v env2 => .ok (wrap64 (-v)) env2
    | .err e2 => .err e2
  | fuel + 1, env, .pos e => evalArith fuel env e
  | fuel + 1, env, .not e =>
    match evalArith fuel env e with
    | .ok v env2 => .ok (if v = 0 then 1 else 0) env2
    | .err e2 => .err e2
  | fuel + 1, env, .bitNot e =>
    match evalArith fuel env e with
    | .ok v env2 => .ok (bitNot v) env2
    | .err e2 => .err e2
  | fuel + 1, env, .add l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (wrap64 (a + b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .sub l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (wrap64 (a - b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .mul l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (wrap64 (a * b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .div l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => if b = 0 then .err env3 else .ok (wrap64 (tdiv a b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .mod l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => if b = 0 then .err env3 else .ok (wrap64 (tmod a b)) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .pow l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 =>
        match powOpt a b with
        | some v => .ok v env3
        | none => .err env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shl l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (shl a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shr l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (shr a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .lt l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a < b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .le l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a ≤ b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .gt l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a > b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .ge l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a ≥ b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .eq l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a = b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .ne l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (if a ≠ b then 1 else 0) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitAnd l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (bitAnd a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitXor l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (bitXor a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitOr l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      match evalArith fuel env2 r with
      | .ok b env3 => .ok (bitOr a b) env3
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .land l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      if a = 0 then
        match gateNegExp env2 r with
        | .err e => .err e
        | .ok _ _ => .ok 0 env2
      else
        match evalArith fuel env2 r with
        | .ok b env3 => .ok (if b ≠ 0 then 1 else 0) env3
        | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .lor l r =>
    match evalArith fuel env l with
    | .ok a env2 =>
      if a ≠ 0 then
        match gateNegExp env2 r with
        | .err e => .err e
        | .ok _ _ => .ok 1 env2
      else
        match evalArith fuel env2 r with
        | .ok b env3 => .ok (if b ≠ 0 then 1 else 0) env3
        | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .preInc name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v + 1)
      .ok v2 (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .preDec name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v - 1)
      .ok v2 (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .postInc name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v + 1)
      .ok v (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .postDec name =>
    match lookupArith fuel env name with
    | .ok v env2 =>
      let v2 := wrap64 (v - 1)
      .ok v (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .subscript name idx =>
    match evalArith fuel env idx with
    | .ok i env2 => scalarRead fuel env2 name i
    | .err e2 => .err e2
  | fuel + 1, env, .preIncSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 => .ok (wrap64 (v + 1)) (scalarWrite env3 name i (wrap64 (v + 1))).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .preDecSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 => .ok (wrap64 (v - 1)) (scalarWrite env3 name i (wrap64 (v - 1))).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .postIncSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 => .ok v (scalarWrite env3 name i (wrap64 (v + 1))).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .postDecSub name idx =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok v env3 => .ok v (scalarWrite env3 name i (wrap64 (v - 1))).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .assign name e =>
    match evalArith fuel env e with
    | .ok v env2 =>
      let v2 := wrap64 v
      .ok v2 (Env.set env2 name (toString v2))
    | .err e2 => .err e2
  | fuel + 1, env, .addAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := wrap64 (a + b)
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .subAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := wrap64 (a - b)
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .mulAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := wrap64 (a * b)
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .divAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        if b = 0 then .err env3
        else
          let v := wrap64 (tdiv a b)
          .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .modAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        if b = 0 then .err env3
        else
          let v := wrap64 (tmod a b)
          .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shlAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := shl a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shrAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := shr a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitAndAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := bitAnd a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitXorAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := bitXor a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitOrAssign name e =>
    match lookupArith fuel env name with
    | .ok a env2 =>
      match evalArith fuel env2 e with
      | .ok b env3 =>
        let v := bitOr a b
        .ok v (Env.set env3 name (toString v))
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .assignSub name idx e =>
    -- The right-hand side is evaluated before the index.
    match evalArith fuel env e with
    | .ok v env2 =>
      match evalArith fuel env2 idx with
      | .ok i env3 => .ok (scalarWrite env3 name i (wrap64 v)).1 (scalarWrite env3 name i (wrap64 v)).2
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .addAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (wrap64 (a + b))).1 (scalarWrite env4 name i (wrap64 (a + b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .subAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (wrap64 (a - b))).1 (scalarWrite env4 name i (wrap64 (a - b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .mulAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (wrap64 (a * b))).1 (scalarWrite env4 name i (wrap64 (a * b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .divAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 =>
          if b = 0 then .err env4
          else .ok (scalarWrite env4 name i (wrap64 (tdiv a b))).1 (scalarWrite env4 name i (wrap64 (tdiv a b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .modAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 =>
          if b = 0 then .err env4
          else .ok (scalarWrite env4 name i (wrap64 (tmod a b))).1 (scalarWrite env4 name i (wrap64 (tmod a b))).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shlAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (shl a b)).1 (scalarWrite env4 name i (shl a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .shrAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (shr a b)).1 (scalarWrite env4 name i (shr a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitAndAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (bitAnd a b)).1 (scalarWrite env4 name i (bitAnd a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitXorAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (bitXor a b)).1 (scalarWrite env4 name i (bitXor a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .bitOrAssignSub name idx e =>
    match evalArith fuel env idx with
    | .ok i env2 =>
      match scalarRead fuel env2 name i with
      | .ok a env3 =>
        match evalArith fuel env3 e with
        | .ok b env4 => .ok (scalarWrite env4 name i (bitOr a b)).1 (scalarWrite env4 name i (bitOr a b)).2
        | .err e4 => .err e4
      | .err e3 => .err e3
    | .err e2 => .err e2
  | fuel + 1, env, .ternary cond thenE elseE =>
    match evalArith fuel env cond with
    | .ok c env2 =>
      if c ≠ 0 then
        match gateNegExp env2 elseE with
        | .err e => .err e
        | .ok _ _ => evalArith fuel env2 thenE
      else
        match gateNegExp env2 thenE with
        | .err e => .err e
        | .ok _ _ => evalArith fuel env2 elseE
    | .err e2 => .err e2
  | fuel + 1, env, .comma l r =>
    match evalArith fuel env l with
    | .ok _ env2 => evalArith fuel env2 r
    | .err e2 => .err e2
/-- Evaluate a variable's text recursively, bounded by fuel. Unset,
empty and unparseable values evaluate to `0`, as in Bash. Running out
of fuel rejects with `none`, so a self-referential variable errors
instead of reading as `0`. -/
def evalVarText : Nat → Env → String → ArithResult
  | 0, env, _ => .err env
  | fuel + 1, env, text =>
    match parseArith text with
    | none => .err env
    | some e => evalArith fuel env e

/-- The current value of a variable, as an integer, by recursive
evaluation of its text. -/
def lookupArith : Nat → Env → String → ArithResult
  | fuel, env, name =>
    match Env.lookup env name with
    | none => .ok 0 env
    | some text => evalVarText fuel env text

end

/-- Default expansion fuel: deep enough for the variable chains in
the H2-2026 traces, shallow enough to reject self-referential
variables instead of looping. -/
def defaultFuel : Nat := 1000

/-- Evaluate a parsed arithmetic expression with `defaultFuel`. -/
def evalArithDefault (env : Env) (e : Arith) : ArithResult :=
  evalArith defaultFuel env e

/-- Parse and evaluate an arithmetic expansion body in one step.
Unparseable source is `err` with the input environment; other
failures carry the environment reached at the failure. -/
def evalArithText (env : Env) (src : String) : ArithResult :=
  match parseArith src with
  | some e => evalArithDefault env e
  | none => .err env

/-- Whether a token can mutate the environment if Bash evaluates it
before a later syntax error: an assignment operator or a prefix or
postfix `++`/`--`. A number, a name, and the other operators never
write on their own. -/
def mayMutateTok : Tok → Bool
  | .op s => s == "=" || s == "++" || s == "--" ||
      s == "+=" || s == "-=" || s == "*=" || s == "/=" || s == "%=" ||
      s == "<<=" || s == ">>=" || s == "&=" || s == "^=" || s == "|="
  | _ => false

/-- Whether a character list holds a `++` or `--` pair. Only a
pair, not a lone sign, can write, so this is the mutating part of
the untokenizable-text scan. -/
def hasSignPair : List Char → Bool
  | [] => false
  | [_] => false
  | c :: d :: rest => ((c == '+' || c == '-') && c == d) || hasSignPair (d :: rest)

/-- Whether unparseable arithmetic text can mutate the environment
before its syntax error. Bash evaluates an arithmetic expression
while it reads it, so `B=5,`, `(B=5) +` and `B=5, 1 + $A` all
leave `B` set even though the whole expression is a syntax error;
the text is scanned rather than parsed, so a mutating operator
counts wherever it appears, including inside a parenthesized group
or a variable value the text would expand. Text that does not even
tokenize is scanned for an `=` or a `++`/`--` pair instead: a lone
sign never writes, so `1\r+ 2` stays pure while `B=5\r` rejects. -/
def mayMutateArithText (src : String) : Bool :=
  match tokenizeChars src.toList with
  | none => src.toList.any (· == '=') || hasSignPair src.toList
  | some toks => toks.any mayMutateTok

/-- Parse and evaluate an arithmetic expression for a stateful
entry point. A parse failure in text that may mutate is rejected
(`none`): Bash would have run the assignment or increment before
the error, and the parse-first model has no reached environment to
report, so keeping the old environment would be wrong. A parse
failure in text with no mutating token reports `err` with the
input environment, exactly as `evalArithText` does, since nothing
in such text could have written. -/
def evalArithTextChecked (env : Env) (src : String) : Option ArithResult :=
  match parseArith src with
  | some e => some (evalArithDefault env e)
  | none => if mayMutateArithText src then none else some (.err env)

theorem evalArithTextChecked_parse_some {env : Env} {src : String} {e : Arith}
    (hp : parseArith src = some e) :
    evalArithTextChecked env src = some (evalArithDefault env e) := by
  simp [evalArithTextChecked, hp]

theorem evalArithTextChecked_parse_none_pure {env : Env} {src : String}
    (hp : parseArith src = none) (h : mayMutateArithText src = false) :
    evalArithTextChecked env src = some (.err env) := by
  simp [evalArithTextChecked, hp, h]

theorem evalArithTextChecked_parse_none_mutating {env : Env} {src : String}
    (hp : parseArith src = none) (h : mayMutateArithText src = true) :
    evalArithTextChecked env src = none := by
  simp [evalArithTextChecked, hp, h]

/-- The success case of `evalArithText` as a pair, or `none` on
any failure. The stateful entry points use `evalArithText` itself
when the reached environment matters after an error. -/
def evalArithTextOk (env : Env) (src : String) : Option (Int × Env) :=
  match evalArithText env src with
  | .ok v env2 => some (v, env2)
  | .err _ => none

/-- The result of an expansion as decimal text, with the updated
environment. This is what `$(( ... ))` splices into the word. -/
def evalArithTextString (env : Env) (src : String) : Option (String × Env) :=
  (evalArithTextOk env src).map fun (v, env2) => (toString v, env2)

theorem evalArith_lit (fuel : Nat) (env : Env) (n : Int) :
    evalArith fuel env (.lit n) = .ok (wrap64 n) env := by simp [evalArith]

theorem evalArith_var_unset (fuel : Nat) (env : Env) (name : String)
    (h : Env.lookup env name = none) :
    evalArith (fuel + 1) env (.var name) = .ok 0 env := by
  simp [evalArith, lookupArith, h]

theorem evalArith_add {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.add l r) = .ok (wrap64 (a + b)) env3 := by
  simp [evalArith, hl, hr]

theorem evalArith_mul {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.mul l r) = .ok (wrap64 (a * b)) env3 := by
  simp [evalArith, hl, hr]

theorem evalArith_div_zero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok 0 env3) :
    evalArith (fuel + 1) env (.div l r) = .err env3 := by
  simp [evalArith, hl, hr]

theorem evalArith_mod_zero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok 0 env3) :
    evalArith (fuel + 1) env (.mod l r) = .err env3 := by
  simp [evalArith, hl, hr]

theorem evalArith_div {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hb : b ≠ 0)
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.div l r) = .ok (wrap64 (tdiv a b)) env3 := by
  simp [evalArith, hl, hr]
  simp [hb]

theorem evalArith_neg {fuel : Nat} {env env2 : Env} {e : Arith} {v : Int}
    (h : evalArith fuel env e = .ok v env2) :
    evalArith (fuel + 1) env (.neg e) = .ok (wrap64 (-v)) env2 := by
  simp [evalArith, h]

theorem evalArith_land_nonzero {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hl : evalArith fuel env l = .ok a env2) (h0 : a ≠ 0)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.land l r) = .ok (if b ≠ 0 then 1 else 0) env3 := by
  simp [evalArith, hl, hr]
  simp [h0]

theorem evalArith_land_zero {fuel : Nat} {env env2 : Env} {l r : Arith}
    (hl : evalArith fuel env l = .ok 0 env2) (hr : staticallyNegExp r = false) :
    evalArith (fuel + 1) env (.land l r) = .ok 0 env2 := by
  simp [evalArith, hl, gateNegExp, hr]

/-- A skipped `&&` right operand is never evaluated, so a failing
index or exponent inside it cannot error. -/
theorem evalArith_land_zero_err {fuel : Nat} {env env2 : Env} {l r : Arith}
    (hl : evalArith fuel env l = .ok 0 env2) (hr : staticallyNegExp r = false) :
    evalArith (fuel + 1) env (.land l r) = .ok 0 env2 := by
  simp [evalArith, hl, gateNegExp, hr]

theorem evalArith_lor_nonzero {fuel : Nat} {env env2 : Env} {l r : Arith} {a : Int}
    (hl : evalArith fuel env l = .ok a env2) (h0 : a ≠ 0) (hr : staticallyNegExp r = false) :
    evalArith (fuel + 1) env (.lor l r) = .ok 1 env2 := by
  simp [evalArith, hl, h0, gateNegExp, hr]

theorem evalArith_assign {fuel : Nat} {env env2 : Env} {name : String} {e : Arith} {v : Int}
    (h : evalArith fuel env e = .ok v env2) :
    evalArith (fuel + 1) env (.assign name e) =
      .ok (wrap64 v) (Env.set env2 name (toString (wrap64 v))) := by
  simp [evalArith, h]

/-- A failed right-hand side leaves the target unwritten and
forwards the environment reached by the right-hand side. -/
theorem evalArith_assign_err {fuel : Nat} {env env2 : Env} {name : String} {e : Arith}
    (h : evalArith fuel env e = .err env2) :
    evalArith (fuel + 1) env (.assign name e) = .err env2 := by
  simp [evalArith, h]

theorem evalArith_pow_neg_exp {fuel : Nat} {env env2 env3 : Env} {l r : Arith} {a b : Int}
    (hb : b < 0)
    (hl : evalArith fuel env l = .ok a env2)
    (hr : evalArith fuel env2 r = .ok b env3) :
    evalArith (fuel + 1) env (.pow l r) = .err env3 := by
  simp [evalArith, hl, hr]
  simp [powOpt, hb]

/-- An error in the left operand of a comma stops the right
operand and forwards the environment reached by the left. -/
theorem evalArith_comma_err {fuel : Nat} {env env2 : Env} {l r : Arith}
    (hl : evalArith fuel env l = .err env2) :
    evalArith (fuel + 1) env (.comma l r) = .err env2 := by
  simp [evalArith, hl]

/-- An error in a compound assignment's right-hand side leaves
the target unwritten and forwards the reached environment. -/
theorem evalArith_divAssign_err {fuel : Nat} {env env2 env3 : Env} {name : String}
    {e : Arith} {a : Int}
    (hl : lookupArith fuel env name = .ok a env2)
    (hr : evalArith fuel env2 e = .err env3) :
    evalArith (fuel + 1) env (.divAssign name e) = .err env3 := by
  simp [evalArith, hl, hr]

/-- A division by zero in a compound assignment leaves the
target unwritten and forwards the environment reached by the
right-hand side. -/
theorem evalArith_divAssign_zero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {e : Arith} {a : Int}
    (hl : lookupArith fuel env name = .ok a env2)
    (hr : evalArith fuel env2 e = .ok 0 env3) :
    evalArith (fuel + 1) env (.divAssign name e) = .err env3 := by
  simp [evalArith, hl, hr]

/-- A subscript at index `0` reads the scalar variable. -/
theorem evalArith_subscript_zero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {a : Int}
    (hi : evalArith fuel env idx = .ok 0 env2)
    (hv : lookupArith fuel env2 name = .ok a env2) :
    evalArith (fuel + 1) env (.subscript name idx) = .ok a env2 := by
  simp [evalArith, hi, scalarRead, hv]

/-- A subscript at any other index reads as `0`, leaving the
environment produced by the index untouched. -/
theorem evalArith_subscript_nonzero {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith} {i : Int} (hi : i ≠ 0)
    (hidx : evalArith fuel env idx = .ok i env2) :
    evalArith (fuel + 1) env (.subscript name idx) = .ok 0 env2 := by
  simp [evalArith, hidx, scalarRead, hi]

/-- A failing index errors before the scalar is read. -/
theorem evalArith_subscript_err {fuel : Nat} {env env2 : Env} {name : String}
    {idx : Arith}
    (hi : evalArith fuel env idx = .err env2) :
    evalArith (fuel + 1) env (.subscript name idx) = .err env2 := by
  simp [evalArith, hi]

/-- A subscripted assignment at index `0` writes the scalar
variable, evaluating the right-hand side before the index. -/
theorem evalArith_assignSub_zero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v : Int}
    (he : evalArith fuel env e = .ok v env2)
    (hi : evalArith fuel env2 idx = .ok 0 env3) :
    evalArith (fuel + 1) env (.assignSub name idx e) =
      .ok (wrap64 v) (Env.set env3 name (toString (wrap64 v))) := by
  simp [evalArith, he, hi, scalarWrite]

/-- A subscripted assignment at any other index yields the value
but leaves the environment unchanged. -/
theorem evalArith_assignSub_nonzero {fuel : Nat} {env env2 env3 : Env} {name : String}
    {idx e : Arith} {v i : Int} (hi : i ≠ 0)
    (he : evalArith fuel env e = .ok v env2)
    (hidx : evalArith fuel env2 idx = .ok i env3) :
    evalArith (fuel + 1) env (.assignSub name idx e) = .ok (wrap64 v) env3 := by
  simp [evalArith, he, hidx, scalarWrite, hi]

end BashLean.Semantics
