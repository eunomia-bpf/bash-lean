import BashLean.Semantics.ArithParse
import BashLean.Semantics.Arithmetic
import BashLean.OS.Env

/-!
# Partial arithmetic evaluation on a syntax error

Bash reads an arithmetic expression while it evaluates it, so
when the text is malformed the assignments and increments
completed before the bad token stay in effect and the command
reports status `1`. The whole-text path (`parseArith` then
`evalArith`) cannot recover that environment: a parse failure
discards it.

This module evaluates a token stream left to right, interleaving
parsing and evaluation. It is used only when `parseArith`
rejects the text. The descent mirrors `parseArith`'s grammar and
precedence, but each operator node evaluates its operands as
soon as they are parsed, threading the environment, and a
failure anywhere returns the environment reached at that
point. A well-formed prefix of an otherwise malformed text
therefore keeps its effects, exactly as Bash does.

A failure always carries the environment reached: a bad number,
a division by zero, a negative exponent, a missing operand or
fuel exhaustion returns `.err` with the environment as it
stood, never the input. Skipped `&&` / `||` / `?:` branches
are parsed for well-formedness only, with the ordinary
parser, so their effects never run; a syntax error or a bad
number inside one is still an error, as in Bash, while a
division by zero inside one is not. A well-formed skipped
branch is gated by re-parsing its span with `negExpInEnv`,
which catches a `**` exponent that evaluates negative with
every variable reading as unset, as Bash checks skipped
exponents without evaluating the branch.

Assignments evaluate their right-hand side (and, for a
subscript, the index) before committing, so a malformed
right-hand side never writes. `evalArithText` only falls back
to this descent when `parseArith` rejects the whole text; a
well-formed expression still takes the `evalArith` path, whose
proofs are unchanged.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- An interleaved parse-and-evaluate state: the token stream,
the position, and the environment reached so far. -/
structure PartState where
  toks : List Tok
  pos : Nat
  env : Env
  deriving Repr, DecidableEq

/-- The current token, if any. -/
def partPeek (st : PartState) : Option Tok :=
  match st.toks.drop st.pos with
  | [] => none
  | t :: _ => some t

/-- The token `k` positions ahead, if any. -/
def partPeekAt (st : PartState) (k : Nat) : Option Tok :=
  match (st.toks.drop st.pos).drop k with
  | [] => none
  | t :: _ => some t

/-- Advance one token, keeping the environment. -/
def partAdvance (st : PartState) : PartState := { st with pos := st.pos + 1 }

/-- A parse-and-evaluate result: success with a value and the
state reached, or failure with the state at the failure. The
failure state carries the environment reached, so a caller
never has to guess it from the input. -/
inductive PartRes where
  | ok : Int → PartState → PartRes
  | err : PartState → PartRes
  deriving Repr, DecidableEq

mutual

/-- Parse and evaluate a primary: a number, a name (with a
possible postfix `++`/`--`), a subscripted name, or a
parenthesized comma expression. -/
def partPrimary : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partPeek st with
    | some (.num text) =>
      match parseNumber text with
      | some n => .ok (wrap64 n) (partAdvance st)
      | none => .err st
    | some (.name n) =>
      match partPeekAt st 1 with
      | some (.op "++") =>
        match lookupArith fuel st.env n with
        | .ok v env2 =>
          let v2 := wrap64 (v + 1)
          .ok v { (partAdvance (partAdvance st)) with env := Env.set env2 n (toString v2) }
        | .err e2 => .err { st with env := e2 }
      | some (.op "--") =>
        match lookupArith fuel st.env n with
        | .ok v env2 =>
          let v2 := wrap64 (v - 1)
          .ok v { (partAdvance (partAdvance st)) with env := Env.set env2 n (toString v2) }
        | .err e2 => .err { st with env := e2 }
      | some (.op "[") =>
        if partPeekAt st 2 == some (.op "]") then
          let st3 := partAdvance (partAdvance (partAdvance st))
          match partPeek st3 with
          | some (.op "++") =>
            match scalarRead fuel st3.env n 0 with
            | .ok v env2 =>
              let v2 := wrap64 (v + 1)
              .ok v { (partAdvance st3) with env := (scalarWrite env2 n 0 v2).2 }
            | .err e2 => .err { st3 with env := e2 }
          | some (.op "--") =>
            match scalarRead fuel st3.env n 0 with
            | .ok v env2 =>
              let v2 := wrap64 (v - 1)
              .ok v { (partAdvance st3) with env := (scalarWrite env2 n 0 v2).2 }
            | .err e2 => .err { st3 with env := e2 }
          | _ =>
            match scalarRead fuel st3.env n 0 with
            | .ok v env2 => .ok v { st3 with env := env2 }
            | .err e2 => .err { st3 with env := e2 }
        else
          match partComma fuel (partAdvance (partAdvance st)) with
          | .ok i st2 =>
            match partPeek st2 with
            | some (.op "]") =>
              let st3 := partAdvance st2
              match partPeek st3 with
              | some (.op "++") =>
                match scalarRead fuel st3.env n i with
                | .ok v env2 =>
                  let v2 := wrap64 (v + 1)
                  .ok v { (partAdvance st3) with env := (scalarWrite env2 n i v2).2 }
                | .err e2 => .err { st3 with env := e2 }
              | some (.op "--") =>
                match scalarRead fuel st3.env n i with
                | .ok v env2 =>
                  let v2 := wrap64 (v - 1)
                  .ok v { (partAdvance st3) with env := (scalarWrite env2 n i v2).2 }
                | .err e2 => .err { st3 with env := e2 }
              | _ =>
                match scalarRead fuel st3.env n i with
                | .ok v env2 => .ok v { st3 with env := env2 }
                | .err e2 => .err { st3 with env := e2 }
            | _ => .err st2
          | .err e2 => .err e2
      | _ =>
        match lookupArith fuel st.env n with
        | .ok v env2 => .ok v { (partAdvance st) with env := env2 }
        | .err e2 => .err { st with env := e2 }
    | some (.op "(") =>
      match partComma fuel (partAdvance st) with
      | .ok v st2 =>
        match partPeek st2 with
        | some (.op ")") => .ok v (partAdvance st2)
        | _ => .err st2
      | .err e2 => .err e2
    | _ => .err st

/-- Parse and evaluate a unary expression: prefix `+`, `-`, `!`,
`~`, and prefix `++`/`--` on a name. `++`/`--` on anything else
is a double unary `+`/`-`, as in Bash. -/
def partUnary : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partPeek st with
    | some (.op "+") =>
      match partUnary fuel (partAdvance st) with
      | .ok v st2 => .ok (wrap64 v) st2
      | .err e2 => .err e2
    | some (.op "-") =>
      match partUnary fuel (partAdvance st) with
      | .ok v st2 => .ok (wrap64 (-v)) st2
      | .err e2 => .err e2
    | some (.op "!") =>
      match partUnary fuel (partAdvance st) with
      | .ok v st2 => .ok (if v = 0 then 1 else 0) st2
      | .err e2 => .err e2
    | some (.op "~") =>
      match partUnary fuel (partAdvance st) with
      | .ok v st2 => .ok (bitNot v) st2
      | .err e2 => .err e2
    | some (.op "++") =>
      match partPeekAt st 1, partPeekAt st 2 with
      | some (.name n), some (.op "[") =>
        if partPeekAt st 3 == some (.op "]") then
          let st4 := partAdvance (partAdvance (partAdvance (partAdvance st)))
          match scalarRead fuel st4.env n 0 with
          | .ok v env2 =>
            let v2 := wrap64 (v + 1)
            .ok v2 { st4 with env := (scalarWrite env2 n 0 v2).2 }
          | .err e2 => .err { st4 with env := e2 }
        else
          match partComma fuel (partAdvance (partAdvance (partAdvance st))) with
          | .ok i st2 =>
            match partPeek st2 with
            | some (.op "]") =>
              let st3 := partAdvance st2
              match scalarRead fuel st3.env n i with
              | .ok v env2 =>
                let v2 := wrap64 (v + 1)
                .ok v2 { st3 with env := (scalarWrite env2 n i v2).2 }
              | .err e2 => .err { st3 with env := e2 }
            | _ => .err st2
          | .err e2 => .err e2
      | some (.name n), _ =>
        match lookupArith fuel st.env n with
        | .ok v env2 =>
          let v2 := wrap64 (v + 1)
          .ok v2 { (partAdvance (partAdvance st)) with env := Env.set env2 n (toString v2) }
        | .err e2 => .err { st with env := e2 }
      | _, _ =>
        match partUnary fuel (partAdvance st) with
        | .ok v st2 => .ok (wrap64 v) st2
        | .err e2 => .err e2
    | some (.op "--") =>
      match partPeekAt st 1, partPeekAt st 2 with
      | some (.name n), some (.op "[") =>
        if partPeekAt st 3 == some (.op "]") then
          let st4 := partAdvance (partAdvance (partAdvance (partAdvance st)))
          match scalarRead fuel st4.env n 0 with
          | .ok v env2 =>
            let v2 := wrap64 (v - 1)
            .ok v2 { st4 with env := (scalarWrite env2 n 0 v2).2 }
          | .err e2 => .err { st4 with env := e2 }
        else
          match partComma fuel (partAdvance (partAdvance (partAdvance st))) with
          | .ok i st2 =>
            match partPeek st2 with
            | some (.op "]") =>
              let st3 := partAdvance st2
              match scalarRead fuel st3.env n i with
              | .ok v env2 =>
                let v2 := wrap64 (v - 1)
                .ok v2 { st3 with env := (scalarWrite env2 n i v2).2 }
              | .err e2 => .err { st3 with env := e2 }
            | _ => .err st2
          | .err e2 => .err e2
      | some (.name n), _ =>
        match lookupArith fuel st.env n with
        | .ok v env2 =>
          let v2 := wrap64 (v - 1)
          .ok v2 { (partAdvance (partAdvance st)) with env := Env.set env2 n (toString v2) }
        | .err e2 => .err { st with env := e2 }
      | _, _ =>
        match partUnary fuel (partAdvance st) with
        | .ok v st2 => .ok (wrap64 (-(-v))) st2
        | .err e2 => .err e2
    | _ => partPrimary fuel st

/-- Parse and evaluate an exponentiation: right-associative `**`
over unary. -/
def partPow : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partUnary fuel st with
    | .err e2 => .err e2
    | .ok a st2 =>
      match partPeek st2 with
      | some (.op "**") =>
        match partPow fuel (partAdvance st2) with
        | .ok b st3 =>
          match powOpt a b with
          | some v => .ok v st3
          | none => .err st3
        | .err e2 => .err e2
      | _ => .ok a st2

/-- Parse and evaluate a `*`/`/`/`%` chain. -/
def partMul : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partPow fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partMulGo fuel lhs st2
where
  partMulGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op o) =>
        if o = "*" || o = "/" || o = "%" then
          match partPow fuel (partAdvance st) with
          | .ok rhs st2 =>
            if o = "*" then partMulGo fuel (wrap64 (lhs * rhs)) st2
            else if o = "/" then
              if rhs = 0 then .err st2 else partMulGo fuel (wrap64 (tdiv lhs rhs)) st2
            else if rhs = 0 then .err st2 else partMulGo fuel (wrap64 (tmod lhs rhs)) st2
          | .err e2 => .err e2
        else .ok lhs st
      | _ => .ok lhs st

/-- Parse and evaluate a `+`/`-` chain. A `++`/`--` token here is
not an operator (Bash splits it into two signs, so a `++` token
here is a lexing artifact), so the descent fails. -/
def partAdd : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partMul fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partAddGo fuel lhs st2
where
  partAddGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op o) =>
        if o = "+" || o = "-" then
          match partMul fuel (partAdvance st) with
          | .ok rhs st2 =>
            partAddGo fuel (if o = "+" then wrap64 (lhs + rhs) else wrap64 (lhs - rhs)) st2
          | .err e2 => .err e2
        else if o = "++" || o = "--" then .err st
        else .ok lhs st
      | _ => .ok lhs st

/-- Parse and evaluate a `<<`/`>>` chain. -/
def partShift : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partAdd fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partShiftGo fuel lhs st2
where
  partShiftGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op o) =>
        if o = "<<" || o = ">>" then
          match partAdd fuel (partAdvance st) with
          | .ok rhs st2 =>
            partShiftGo fuel (if o = "<<" then shl lhs rhs else shr lhs rhs) st2
          | .err e2 => .err e2
        else .ok lhs st
      | _ => .ok lhs st

/-- Parse and evaluate a `<`/`<=`/`>`/`>=` chain. -/
def partRel : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partShift fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partRelGo fuel lhs st2
where
  partRelGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op o) =>
        if o = "<" || o = "<=" || o = ">" || o = ">=" then
          match partShift fuel (partAdvance st) with
          | .ok rhs st2 =>
            let v := if o = "<" then (if lhs < rhs then 1 else 0)
              else if o = "<=" then (if lhs ≤ rhs then 1 else 0)
              else if o = ">" then (if lhs > rhs then 1 else 0)
              else (if lhs ≥ rhs then 1 else 0)
            partRelGo fuel v st2
          | .err e2 => .err e2
        else .ok lhs st
      | _ => .ok lhs st

/-- Parse and evaluate an `==`/`!=` chain. -/
def partEq : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partRel fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partEqGo fuel lhs st2
where
  partEqGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op o) =>
        if o = "==" || o = "!=" then
          match partRel fuel (partAdvance st) with
          | .ok rhs st2 =>
            partEqGo fuel (if o = "==" then (if lhs = rhs then 1 else 0)
              else (if lhs ≠ rhs then 1 else 0)) st2
          | .err e2 => .err e2
        else .ok lhs st
      | _ => .ok lhs st

/-- Parse and evaluate a `&` chain. -/
def partBitAnd : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partEq fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partBitAndGo fuel lhs st2
where
  partBitAndGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op "&") =>
        match partEq fuel (partAdvance st) with
        | .ok rhs st2 => partBitAndGo fuel (bitAnd lhs rhs) st2
        | .err e2 => .err e2
      | _ => .ok lhs st

/-- Parse and evaluate a `^` chain. -/
def partBitXor : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partBitAnd fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partBitXorGo fuel lhs st2
where
  partBitXorGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op "^") =>
        match partBitAnd fuel (partAdvance st) with
        | .ok rhs st2 => partBitXorGo fuel (bitXor lhs rhs) st2
        | .err e2 => .err e2
      | _ => .ok lhs st

/-- Parse and evaluate a `|` chain. -/
def partBitOr : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partBitXor fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partBitOrGo fuel lhs st2
where
  partBitOrGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op "|") =>
        match partBitXor fuel (partAdvance st) with
        | .ok rhs st2 => partBitOrGo fuel (bitOr lhs rhs) st2
        | .err e2 => .err e2
      | _ => .ok lhs st

/-- Parse a skipped `&&` / `||` / `?:` branch for well-formedness
only: its effects never run and a division by zero or a
negative exponent inside it is not checked here (the caller
gates the parsed span with `negExpInEnv`), but a bad number or
a syntax error is an error with the environment as it stood.
The branch is parsed at `parseBitOr` level (the grammar level
of a `&&`/`||` operand), so a following `&&`/`||`/`?:`/`,` is
left for the caller. The ternary then-branch, whose grammar
level is `parseComma`, is handled by `partSkipComma`. The
parse runs on the token slice with the ordinary parser, so
`st.env` is never touched. -/
def partSkip : PartState → PartRes :=
  fun st =>
    match parseBitOr (32 * st.toks.length + 32) { toks := st.toks, pos := st.pos } with
    | some (_, st2) => .ok 0 { st with pos := st2.pos }
    | none => .err st

/-- Parse a skipped ternary then-branch, whose grammar level
is `parseComma`, for well-formedness only, as `partSkip` does
for a `&&`/`||` operand. -/
def partSkipComma : PartState → PartRes :=
  fun st =>
    match parseComma (32 * st.toks.length + 32) { toks := st.toks, pos := st.pos } with
    | some (_, st2) => .ok 0 { st with pos := st2.pos }
    | none => .err st

/-- Gate a parsed skipped branch: report whether any `**` in
its span has an exponent evaluating to a negative value with
every variable reading as unset, as Bash checks skipped
exponents without evaluating the branch. `fin` is the state
after the branch; `start` is the first token of the span. A
span that no longer parses (it parsed once, in the skip, so
this cannot happen on the same tokens) reports no gate. -/
def partGateSpan (fin : PartState) (start : Nat) : Bool :=
  match parseComma (32 * fin.toks.length + 32) { toks := fin.toks, pos := start } with
  | some (e, st2) => st2.pos = fin.pos && negExpInEnv 1000 e
  | none => false

/-- Parse and evaluate an `&&` chain. A short-circuited right
operand parses for well-formedness only; a statically negative
exponent inside it still errors. -/
def partLand : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partBitOr fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partLandGo fuel lhs st2
where
  partLandGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op "&&") =>
        if lhs = 0 then
          let start := (partAdvance st).pos
          match partSkip (partAdvance st) with
          | .ok _ st3 =>
            if partGateSpan st3 start then .err st3 else partLandGo fuel 0 st3
          | .err e2 => .err e2
        else
          match partBitOr fuel (partAdvance st) with
          | .ok rhs st3 => partLandGo fuel (if rhs ≠ 0 then 1 else 0) st3
          | .err e2 => .err e2
      | _ => .ok lhs st

/-- Parse and evaluate an `||` chain. -/
def partLor : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partLand fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partLorGo fuel lhs st2
where
  partLorGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op "||") =>
        if lhs ≠ 0 then
          let start := (partAdvance st).pos
          match partSkip (partAdvance st) with
          | .ok _ st3 =>
            if partGateSpan st3 start then .err st3 else partLorGo fuel 1 st3
          | .err e2 => .err e2
        else
          match partLand fuel (partAdvance st) with
          | .ok rhs st3 => partLorGo fuel (if rhs ≠ 0 then 1 else 0) st3
          | .err e2 => .err e2
      | _ => .ok lhs st

/-- Parse and evaluate a ternary `cond ? then : else`. Only the
selected branch evaluates; the unselected branch parses for
well-formedness only, gated for a statically negative
exponent. -/
def partTernary : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partLor fuel st with
    | .err e2 => .err e2
    | .ok c st2 =>
      match partPeek st2 with
      | some (.op "?") =>
        if c ≠ 0 then
          -- Then-branch selected: evaluate it as a comma
          -- expression, then parse the else-branch for
          -- well-formedness only.
          match partComma fuel (partAdvance st2) with
          | .err e2 => .err e2
          | .ok v st4 =>
            match partPeek st4 with
            | some (.op ":") =>
              let start := (partAdvance st4).pos
              match partSkip (partAdvance st4) with
              | .ok _ st6 =>
                if partGateSpan st6 start then .err st6 else .ok v st6
              | .err e2 => .err e2
            | _ => .err st4
        else
          -- Else-branch selected: parse the then-branch for
          -- well-formedness only, then evaluate the else-branch.
          let start := (partAdvance st2).pos
          match partSkipComma (partAdvance st2) with
          | .err e2 => .err e2
          | .ok _ st4 =>
            match partPeek st4 with
            | some (.op ":") =>
              match partLor fuel (partAdvance st4) with
              | .ok v st6 =>
                if partGateSpan st4 start then .err st6 else .ok v st6
              | .err e2 => .err e2
            | _ => .err st4
      | _ => .ok c st2

/-- Parse and evaluate a comma expression: left-associative, the
value is the right operand. -/
def partComma : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partAssign fuel st with
    | .err e2 => .err e2
    | .ok lhs st2 => partCommaGo fuel lhs st2
where
  partCommaGo : Nat → Int → PartState → PartRes
    | 0, _, st => .err st
    | fuel + 1, lhs, st =>
      match partPeek st with
      | some (.op ",") =>
        match partAssign fuel (partAdvance st) with
        | .ok v st3 => partCommaGo fuel v st3
        | .err e2 => .err e2
      | _ => .ok lhs st

/-- The compound-assignment operators. -/
def partAssignOps : List String :=
  ["=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "^=", "|="]

/-- Write `v` into the scalar variable `n`, as `evalArith` does
for a plain assignment. -/
def partWriteScalar (env : Env) (n : String) (v : Int) : Env :=
  Env.set env n (toString (wrap64 v))

/-- Apply a compound-assignment operator to the current value
`a` and the right-hand side value `b`. -/
def partCompound (op : String) (a b : Int) : Option Int :=
  match op with
  | "+=" => some (wrap64 (a + b))
  | "-=" => some (wrap64 (a - b))
  | "*=" => some (wrap64 (a * b))
  | "/=" => if b = 0 then none else some (wrap64 (tdiv a b))
  | "%=" => if b = 0 then none else some (wrap64 (tmod a b))
  | "<<=" => some (shl a b)
  | ">>=" => some (shr a b)
  | "&=" => some (bitAnd a b)
  | "^=" => some (bitXor a b)
  | "|=" => some (bitOr a b)
  | _ => none

/-- Parse and evaluate an assignment. A bare name or a
subscripted name followed by an assignment operator takes the
assignment path; anything else falls through to the ternary
descent. The right-hand side evaluates before the write, so a
malformed right-hand side never commits. For a subscript the
right-hand side evaluates before the index, as in `evalArith`. -/
def partAssign : Nat → PartState → PartRes
  | 0, st => .err st
  | fuel + 1, st =>
    match partPeek st, partPeekAt st 1 with
    | some (.name n), some (.op "[") =>
      if partPeekAt st 2 == some (.op "]") then
        match partPeek (partAdvance (partAdvance (partAdvance st))) with
        | some (.op op) =>
          if partAssignOps.contains op then
            partAssignSub fuel n 0 op (partAdvance (partAdvance (partAdvance (partAdvance st))))
          else partTernary fuel st
        | _ => partTernary fuel st
      else
        match partComma fuel (partAdvance (partAdvance st)) with
        | .ok i st2 =>
          match partPeek st2 with
          | some (.op "]") =>
            let st3 := partAdvance st2
            match partPeek st3 with
            | some (.op op) =>
              if partAssignOps.contains op then
                partAssignSub fuel n i op (partAdvance st3)
              else partTernary fuel st
            | _ => partTernary fuel st
          | _ => .err st2
        | .err e2 => .err e2
    | some (.name n), some (.op op) =>
      if partAssignOps.contains op then
        partAssignScalar fuel n op (partAdvance (partAdvance st))
      else partTernary fuel st
    | _, _ => partTernary fuel st

/-- Evaluate and commit a plain `name op rhs` assignment. The
right-hand side evaluates first; a compound operator reads
the current value before the right-hand side, as in
`evalArith`. -/
def partAssignScalar : Nat → String → String → PartState → PartRes
  | 0, _, _, st => .err st
  | fuel + 1, n, op, st =>
    if op = "=" then
      match partAssign fuel st with
      | .err e2 => .err e2
      | .ok v st2 => .ok (wrap64 v) { st2 with env := partWriteScalar st2.env n v }
    else
      match lookupArith fuel st.env n with
      | .err e2 => .err { st with env := e2 }
      | .ok a env2 =>
        match partAssign fuel { st with env := env2 } with
        | .err e2 => .err e2
        | .ok b st2 =>
          match partCompound op a b with
          | none => .err st2
          | some v => .ok v { st2 with env := partWriteScalar st2.env n v }

/-- Evaluate and commit a subscripted `name[idx] op rhs`
assignment. The right-hand side evaluates before the write,
as in `evalArith` for `assignSub`; a compound operator then
reads the current scalar element. The index value `i` was
already computed by the caller, and for the blank-subscript
form it is `0`. -/
def partAssignSub : Nat → String → Int → String → PartState → PartRes
  | 0, _, _, _, st => .err st
  | fuel + 1, n, i, op, st =>
    if op = "=" then
      match partAssign fuel st with
      | .err e2 => .err e2
      | .ok v st2 => .ok (scalarWrite st2.env n i (wrap64 v)).1 { st2 with env := (scalarWrite st2.env n i (wrap64 v)).2 }
    else
      match partAssign fuel st with
      | .err e2 => .err e2
      | .ok b st2 =>
        match scalarRead fuel st2.env n i with
        | .err e2 => .err { st2 with env := e2 }
        | .ok a env2 =>
          match partCompound op a b with
          | none => .err { st2 with env := env2 }
          | some v => .ok (scalarWrite env2 n i v).1 { st2 with env := (scalarWrite env2 n i v).2 }

end

/-- Evaluate a token stream with the partial descent, returning
the `ArithResult` Bash would report for a malformed text: `err`
with the environment reached at the first failure. A complete
descent that consumes every token is a success. -/
def evalArithTextPartial (env : Env) (src : String) : ArithResult :=
  match tokenizeChars src.toList with
  | none => .err env
  | some [] => .err env
  | some toks =>
    match partComma (32 * toks.length + 32) { toks := toks, pos := 0, env := env } with
    | .ok v st => if st.pos = toks.length then .ok v st.env else .err st.env
    | .err e2 => .err e2.env

/-- Parse and evaluate an arithmetic expansion body in one step.
A well-formed expression takes the whole-text `evalArith` path;
a syntax error falls back to the partial descent, which
recovers the environment reached before the bad token, as Bash
evaluates while it reads. -/
def evalArithText (env : Env) (src : String) : ArithResult :=
  match parseArith src with
  | some e => evalArithDefault env e
  | none => evalArithTextPartial env src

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

end BashLean.Semantics
