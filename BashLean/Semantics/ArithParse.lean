import BashLean.Semantics.ArithParser

namespace BashLean.Semantics

mutual
/-- Parse a parenthesized expression, a number, or a name (with a
possible postfix `++`/`--`). -/
def parsePrimary : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match peek st with
    | some (.num text) =>
      match parseNumber text with
      | some n => some (.lit n, advance st)
      | none => none
    | some (.name n) =>
      match peekAt st 1 with
      | some (.op "++") => some (.postInc n, advance (advance st))
      | some (.op "--") => some (.postDec n, advance (advance st))
      | some (.op "[") =>
        -- A blank subscript (`x[ ]`) is index `0`, as an empty
        -- expansion body is; `x[]` lexes as a single `.op "[]"`
        -- token in `scanName` and never reaches here.
        if peekAt st 2 == some (.op "]") then
          let st3 := advance (advance (advance st))
          match peek st3 with
          | some (.op "++") => some (.postIncSub n (.lit 0), advance st3)
          | some (.op "--") => some (.postDecSub n (.lit 0), advance st3)
          | _ => some (.subscript n (.lit 0), st3)
        else
          match parseComma fuel (advance (advance st)) with
          | some (idx, st2) =>
            match eatOp st2 "]" with
            | some st3 =>
              match peek st3 with
              | some (.op "++") => some (.postIncSub n idx, advance st3)
              | some (.op "--") => some (.postDecSub n idx, advance st3)
              | _ => some (.subscript n idx, st3)
            | none => none
          | none => none
      | _ => some (.var n, advance st)
    | some (.op "(") =>
      match parseComma fuel (advance st) with
      | some (e, st2) =>
        match eatOp st2 ")" with
        | some st3 => some (e, st3)
        | none => none
      | none => none
    | _ => none

/-- Parse a unary expression: prefix `+`, `-`, `!`, `~`, and prefix
`++`/`--` on a name. `++`/`--` on anything else is a double
unary `+`/`-`, as in Bash. -/
def parseUnary : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match peek st with
    | some (.op "+") =>
      match parseUnary fuel (advance st) with
      | some (e, st2) => some (.pos e, st2)
      | none => none
    | some (.op "-") =>
      match parseUnary fuel (advance st) with
      | some (e, st2) => some (.neg e, st2)
      | none => none
    | some (.op "!") =>
      match parseUnary fuel (advance st) with
      | some (e, st2) => some (.not e, st2)
      | none => none
    | some (.op "~") =>
      match parseUnary fuel (advance st) with
      | some (e, st2) => some (.bitNot e, st2)
      | none => none
    | some (.op "++") =>
      match peekAt st 1, peekAt st 2 with
      | some (.name n), some (.op "[") =>
        if peekAt st 3 == some (.op "]") then
          some (.preIncSub n (.lit 0), advance (advance (advance (advance st))))
        else
          match parseComma fuel (advance (advance (advance st))) with
          | some (idx, st2) =>
            match eatOp st2 "]" with
            | some st3 => some (.preIncSub n idx, st3)
            | none => none
          | none => none
      | some (.name n), _ => some (.preInc n, advance (advance st))
      | _, _ =>
        match parseUnary fuel (advance st) with
        | some (e, st2) => some (.pos e, st2)
        | none => none
    | some (.op "--") =>
      match peekAt st 1, peekAt st 2 with
      | some (.name n), some (.op "[") =>
        if peekAt st 3 == some (.op "]") then
          some (.preDecSub n (.lit 0), advance (advance (advance (advance st))))
        else
          match parseComma fuel (advance (advance (advance st))) with
          | some (idx, st2) =>
            match eatOp st2 "]" with
            | some st3 => some (.preDecSub n idx, st3)
            | none => none
          | none => none
      | some (.name n), _ => some (.preDec n, advance (advance st))
      | _, _ =>
        match parseUnary fuel (advance st) with
        | some (e, st2) => some (.neg (.neg e), st2)
        | none => none
    | _ => parsePrimary fuel st

/-- Parse an exponentiation: right-associative `**` over unary. -/
def parsePow : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseUnary fuel st with
    | none => none
    | some (base, st2) =>
      match eatOp st2 "**" with
      | some st3 =>
        match parsePow fuel st3 with
        | some (exp, st4) => some (.pow base exp, st4)
        | none => none
      | none => some (base, st2)

def parseMul : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parsePow fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "*" || o = "/" || o = "%" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "*" => some Arith.mul
            | "/" => some Arith.div
            | "%" => some Arith.mod
            | _ => none
          match mk with
          | some mk => match parsePow fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else some (lhs, st)
      | _ => some (lhs, st)

def parseAdd : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseMul fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "+" || o = "-" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "+" => some Arith.add
            | "-" => some Arith.sub
            | _ => none
          match mk with
          | some mk => match parseMul fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else if o = "++" || o = "--" then
          -- A `++`/`--` directly after an operand is not an operator:
          -- Bash splits it into two signs (`x++ ++ 1` is `x++ + +1`),
          -- so a `++` token here is a lexing artifact, not a postfix.
          none
        else some (lhs, st)
      | _ => some (lhs, st)

def parseShift : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseAdd fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "<<" || o = ">>" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "<<" => some Arith.shl
            | ">>" => some Arith.shr
            | _ => none
          match mk with
          | some mk => match parseAdd fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else some (lhs, st)
      | _ => some (lhs, st)

def parseRel : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseShift fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "<" || o = "<=" || o = ">" || o = ">=" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "<" => some Arith.lt
            | "<=" => some Arith.le
            | ">" => some Arith.gt
            | ">=" => some Arith.ge
            | _ => none
          match mk with
          | some mk => match parseShift fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else some (lhs, st)
      | _ => some (lhs, st)

def parseEq : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseRel fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "==" || o = "!=" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "==" => some Arith.eq
            | "!=" => some Arith.ne
            | _ => none
          match mk with
          | some mk => match parseRel fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else some (lhs, st)
      | _ => some (lhs, st)

def parseBitAnd : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseEq fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "&" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "&" => some Arith.bitAnd
            | _ => none
          match mk with
          | some mk => match parseEq fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else some (lhs, st)
      | _ => some (lhs, st)

def parseBitXor : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseBitAnd fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "^" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "^" => some Arith.bitXor
            | _ => none
          match mk with
          | some mk => match parseBitAnd fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else some (lhs, st)
      | _ => some (lhs, st)

def parseBitOr : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseBitXor fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "|" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "|" => some Arith.bitOr
            | _ => none
          match mk with
          | some mk => match parseBitXor fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else some (lhs, st)
      | _ => some (lhs, st)

def parseLand : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseBitOr fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "&&" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "&&" => some Arith.land
            | _ => none
          match mk with
          | some mk => match parseBitOr fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else some (lhs, st)
      | _ => some (lhs, st)

def parseLor : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseLand fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match peek st with
      | some (.op o) =>
        if o = "||" then
          let mk : Option (Arith → Arith → Arith) := match o with
            | "||" => some Arith.lor
            | _ => none
          match mk with
          | some mk => match parseLand fuel (advance st) with
              | some (rhs, st2) => go fuel (mk lhs rhs) st2
              | none => none
          | none => some (lhs, st)
        else some (lhs, st)
      | _ => some (lhs, st)

/-- Assignment operators on a subscripted name: `name[index] op expr`. -/
def assignSubCtor (op : String) : Option (String → Arith → Arith → Arith) :=
  match op with
  | "=" => some Arith.assignSub
  | "+=" => some Arith.addAssignSub
  | "-=" => some Arith.subAssignSub
  | "*=" => some Arith.mulAssignSub
  | "/=" => some Arith.divAssignSub
  | "%=" => some Arith.modAssignSub
  | "<<=" => some Arith.shlAssignSub
  | ">>=" => some Arith.shrAssignSub
  | "&=" => some Arith.bitAndAssignSub
  | "^=" => some Arith.bitXorAssignSub
  | "|=" => some Arith.bitOrAssignSub
  | _ => none

/-- Assignment: `name op expr` or `name[index] op expr`, right-associative,
only when the left side is a bare name or a subscripted name followed by an
assignment operator. -/
def parseAssign : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match peek st, peekAt st 1 with
    | some (.name n), some (.op "[") =>
      if peekAt st 2 == some (.op "]") then
        -- Blank subscript: `x[ ] op expr` assigns at index `0`.
        match peek (advance (advance (advance st))) with
        | some (.op op) =>
          match assignSubCtor op with
          | some f =>
            match parseAssign fuel (advance (advance (advance (advance st)))) with
            | some (rhs, st4) => some (f n (.lit 0) rhs, st4)
            | none => none
          | none => parseTernary fuel st
        | _ => parseTernary fuel st
      else
        match parseComma fuel (advance (advance st)) with
        | some (idx, st2) =>
          match eatOp st2 "]" with
          | some st3 =>
            match peek st3 with
            | some (.op op) =>
              match assignSubCtor op with
              | some f =>
                match parseAssign fuel (advance st3) with
                | some (rhs, st4) => some (f n idx rhs, st4)
                | none => none
              | none => parseTernary fuel st
            | _ => parseTernary fuel st
          | none => none
        | none => none
    | some (.name n), some (.op op) =>
      let mk : String → Option (String → Arith → Arith) := fun op => match op with
        | "=" => some Arith.assign
        | "+=" => some Arith.addAssign
        | "-=" => some Arith.subAssign
        | "*=" => some Arith.mulAssign
        | "/=" => some Arith.divAssign
        | "%=" => some Arith.modAssign
        | "<<=" => some Arith.shlAssign
        | ">>=" => some Arith.shrAssign
        | "&=" => some Arith.bitAndAssign
        | "^=" => some Arith.bitXorAssign
        | "|=" => some Arith.bitOrAssign
        | _ => none
      match mk op with
      | some f =>
        match parseAssign fuel (advance (advance st)) with
        | some (rhs, st2) => some (f n rhs, st2)
        | none => none
      | none => parseTernary fuel st
    | _, _ => parseTernary fuel st

/-- Ternary `cond ? then : else`, right-associative. -/
def parseTernary : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseLor fuel st with
    | none => none
    | some (cond, st2) =>
      match eatOp st2 "?" with
      | none => some (cond, st2)
      | some st3 =>
        match parseComma fuel st3 with
        | none => none
        | some (thenE, st4) =>
          match eatOp st4 ":" with
          | none => none
          | some st5 =>
            match parseTernary fuel st5 with
            | some (elseE, st6) => some (.ternary cond thenE elseE, st6)
            | none => none

/-- Comma operator: lowest precedence, left-associative. -/
def parseComma : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match parseAssign fuel st with
    | none => none
    | some (lhs, st2) => go fuel lhs st2
where
  go : Nat → Arith → PState → Option (Arith × PState)
    | 0, _, _ => none
    | fuel + 1, lhs, st =>
      match eatOp st "," with
      | none => some (lhs, st)
      | some st2 =>
        match parseAssign fuel st2 with
        | some (rhs, st3) => go fuel (.comma lhs rhs) st3
        | none => none

end

/-- Parse a whole arithmetic expression string. Empty input is `0`,
as in Bash. Trailing tokens are rejected. A statically negative
exponent (`2 ** -1`) parses: Bash reports it when evaluation
reaches the `**` node, so the environment reached by operands
evaluated before it stays in effect, and a skipped branch is
gated by `gateNegExp` in `evalArith` without running. -/
def parseArith (src : String) : Option Arith :=
  match tokenizeChars src.toList with
  | none => none
  | some [] => some (.lit 0)
  | some toks =>
    match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
    | some (e, st) => if st.pos = toks.length then some e else none
    | none => none

-- A character that continues a number or name token (`08`, `x1`,
-- `16#ff`): a candidate ending in one and followed by one has cut
-- a token, so it is not a complete expression.
def isTokenCont (c : Char) : Bool :=
  isDigitC c || isAlphaC c || c == '#' || c == '@'

-- A character that may start a binary or assignment operator,
-- which binds into the expression to its left.
def isBinaryStart (c : Char) : Bool :=
  c == '+' || c == '-' || c == '*' || c == '/' || c == '%' ||
  c == '<' || c == '>' || c == '=' || c == '&' || c == '^' ||
  c == '|' || c == '?' || c == ':'

-- Whether the expression ending at `cand` is complete before
-- the next significant character `nxt` of the dropped suffix.
-- A dropped operator binds into the expression, so only a
-- prefix closed by `)`, `]`, `++` or `--` counts (`(B=5) + 08`
-- keeps `B=5`, `B=5 + 08` keeps nothing); a prefix ending in an
-- operator (`B=5 +`) or in the middle of a token (`B=5, 0` from
-- `08`) is not complete.
def prefixClosed (cand : List Char) (nxt : Char) : Bool :=
  match cand.getLast? with
  | none => false
  | some last =>
    if isBinaryStart nxt then
      if isTokenCont last then false
      else match tokenizeChars cand with
        | some ts => match ts.reverse.head? with
          | some (.op o) => o = ")" || o = "]" || o = "++" || o = "--"
          | _ => false
        | none => false
    else if isTokenCont last && isTokenCont nxt then false
    else !isBinaryStart last

/-- The longest character prefix of `cs` of length at most `k`
that parses wholly and is closed before the next significant
character of the dropped suffix, or `none`. -/
def recoverByDrop : List Char → Nat → Option Arith
  | _, 0 => none
  | cs, k + 1 =>
    let cand := cs.take k
    match parseArith (String.ofList cand) with
    | some e =>
      match (cs.drop k).dropWhile isSpaceC with
      | [] => some e
      | nxt :: _ =>
        if prefixClosed cand nxt then some e
        else recoverByDrop cs k
    | none => recoverByDrop cs k

/-- Recover the effects Bash reached before a syntax error in an
arithmetic source. The whole source does not parse, but the
longest closed character prefix does: `B=5, 08` and
`(B=5) + 08` keep `B=5`, while `B=5 + 08` keeps nothing, because
the assignment's right-hand side was still open. A `none`
means no effect may be claimed. -/
def parseArithPrefix (src : String) : Option Arith :=
  recoverByDrop src.toList src.toList.length

end BashLean.Semantics
