import BashLean.Semantics.ArithNumbers

namespace BashLean.Semantics

/-- Arithmetic expression AST. -/
inductive Arith where
  | lit (n : Int)
  | var (name : String)
  | neg (e : Arith)
  | pos (e : Arith)
  | not (e : Arith)
  | bitNot (e : Arith)
  | add (l r : Arith)
  | sub (l r : Arith)
  | mul (l r : Arith)
  | div (l r : Arith)
  | mod (l r : Arith)
  | pow (l r : Arith)
  | shl (l r : Arith)
  | shr (l r : Arith)
  | lt (l r : Arith)
  | le (l r : Arith)
  | gt (l r : Arith)
  | ge (l r : Arith)
  | eq (l r : Arith)
  | ne (l r : Arith)
  | bitAnd (l r : Arith)
  | bitXor (l r : Arith)
  | bitOr (l r : Arith)
  | land (l r : Arith)
  | lor (l r : Arith)
  | preInc (name : String)
  | preDec (name : String)
  | postInc (name : String)
  | postDec (name : String)
  | assign (name : String) (e : Arith)
  | addAssign (name : String) (e : Arith)
  | subAssign (name : String) (e : Arith)
  | mulAssign (name : String) (e : Arith)
  | divAssign (name : String) (e : Arith)
  | modAssign (name : String) (e : Arith)
  | shlAssign (name : String) (e : Arith)
  | shrAssign (name : String) (e : Arith)
  | bitAndAssign (name : String) (e : Arith)
  | bitXorAssign (name : String) (e : Arith)
  | bitOrAssign (name : String) (e : Arith)
  | ternary (cond thenE elseE : Arith)
  | comma (l r : Arith)
  deriving Repr, DecidableEq

/-- Lexical tokens of an arithmetic expression. -/
inductive Tok where
  | num (text : String)
  | name (s : String)
  | op (s : String)
  deriving Repr, DecidableEq

def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAlphaC (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'
def isAlnumC (c : Char) : Bool := isDigitC c || isAlphaC c
def isSpaceC (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def twoOps : List String :=
  ["**", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||",
   "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "^=", "|="]

def oneOps : List String :=
  ["+", "-", "*", "/", "%", "<", ">", "=", "&", "^", "|", "!", "~", "?", ":", "(", ")", ","]

mutual
/-- Lex a list of characters into tokens. Numbers run over digits
and letters (`0xFF`, `16#ff`, `2#1010`); names over letters, digits
and `_`. Any other character must start a known operator. -/
def tokenizeChars : List Char → Option (List Tok)
  | [] => some []
  | c :: rest =>
    if isSpaceC c then
      tokenizeChars rest
    else if isDigitC c then
      scanNum [c] rest
    else if isAlphaC c then
      scanName [c] rest
    else match rest with
      | d :: e :: rest' =>
        if ["<<=", ">>="].contains (String.ofList [c, d, e]) then
          (tokenizeChars rest').map fun ts => .op (String.ofList [c, d, e]) :: ts
        else if twoOps.contains (String.ofList [c, d]) then
          (tokenizeChars (e :: rest')).map fun ts => .op (String.ofList [c, d]) :: ts
        else if oneOps.contains (c.toString) then
          (tokenizeChars (d :: e :: rest')).map fun ts => .op (c.toString) :: ts
        else none
      | d :: rest' =>
        if twoOps.contains (String.ofList [c, d]) then
          (tokenizeChars rest').map fun ts => .op (String.ofList [c, d]) :: ts
        else if oneOps.contains (c.toString) then
          (tokenizeChars (d :: rest')).map fun ts => .op (c.toString) :: ts
        else none
      | [] =>
        if oneOps.contains (c.toString) then some [.op (c.toString)] else none

/-- Accumulate a number token, then continue lexing. -/
def scanNum : List Char → List Char → Option (List Tok)
  | acc, [] => some [.num (String.ofList acc)]
  | acc, c :: rest =>
    if isAlnumC c || c == '#' then scanNum (acc ++ [c]) rest
    else (tokenizeChars (c :: rest)).map fun ts => .num (String.ofList acc) :: ts

/-- Accumulate a name token, then continue lexing. -/
def scanName : List Char → List Char → Option (List Tok)
  | acc, [] => some [.name (String.ofList acc)]
  | acc, c :: rest =>
    if isAlnumC c then scanName (acc ++ [c]) rest
    else (tokenizeChars (c :: rest)).map fun ts => .name (String.ofList acc) :: ts

end

/-- Value of one base-`base` digit, or `none` for a non-digit. -/
def digitValue (c : Char) : Option Int :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 55)
  else none

/-- Accumulate a digit string left to right in `base`, rejecting
digits at or above the base. -/
def digitValueList : Nat → Int → List Char → Option Int
  | _, acc, [] => some acc
  | base, acc, c :: rest =>
    match digitValue c with
    | some d => if d < base then digitValueList base (acc * base + d) rest else none
    | none => none

/-- Numeric value of a number token: `base#digits`, `0x`/`0X` hex,
leading-`0` octal, otherwise decimal. Returns `none` for a base
outside `2..64`, a digit too large for the base, or a `base#` with
no digits. The value is wrapped into the 64-bit range. -/
def parseNumber (text : String) : Option Int :=
  match text.splitOn "#" with
  | [digits] =>
    if digits.startsWith "0x" || digits.startsWith "0X" then
      let ds := digits.drop 2
      if ds.isEmpty then some 0
      else (digitValueList 16 0 ds.toString.toList).map wrap64
    else if digits.length ≥ 2 && digits.startsWith "0" then
      (digitValueList 8 0 digits.toList).map wrap64
    else
      (digitValueList 10 0 digits.toList).map wrap64
  | [baseText, digits] =>
    if digits.isEmpty then none
    else
      match baseText.toNat? with
      | some base => if 2 ≤ base && base ≤ 64 && !(baseText.length ≥ 2 && baseText.startsWith "0") then
          (digitValueList base 0 digits.toList).map wrap64
        else none
      | none => none
  | _ => none

/-- Parser state: the token list and the current position. -/
structure PState where
  toks : List Tok
  pos : Nat
  deriving Repr, DecidableEq

def peek (st : PState) : Option Tok :=
  match st.toks.drop st.pos with
  | [] => none
  | t :: _ => some t

def peekAt (st : PState) (k : Nat) : Option Tok :=
  match (st.toks.drop st.pos).drop k with
  | [] => none
  | t :: _ => some t

def advance (st : PState) : PState := { st with pos := st.pos + 1 }

def eatOp (st : PState) (op : String) : Option PState :=
  match peek st with
  | some (.op o) => if o = op then some (advance st) else none
  | _ => none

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
      match peekAt st 1 with
      | some (.name n) => some (.preInc n, advance (advance st))
      | _ =>
        match parseUnary fuel (advance st) with
        | some (e, st2) => some (.pos e, st2)
        | none => none
    | some (.op "--") =>
      match peekAt st 1 with
      | some (.name n) => some (.preDec n, advance (advance st))
      | _ =>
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

/-- Assignment: `name op expr`, right-associative, only when the
left side is a bare name followed by an assignment operator. -/
def parseAssign : Nat → PState → Option (Arith × PState)
  | 0, _ => none
  | fuel + 1, st =>
    match peek st, peekAt st 1 with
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
as in Bash. Trailing tokens are rejected. -/
def parseArith (src : String) : Option Arith :=
  match tokenizeChars src.toList with
  | none => none
  | some [] => some (.lit 0)
  | some toks =>
    match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
    | some (e, st) => if st.pos = toks.length then some e else none
    | none => none

end BashLean.Semantics
