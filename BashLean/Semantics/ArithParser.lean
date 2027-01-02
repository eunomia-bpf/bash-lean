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
  | subscript (name : String) (index : Arith)
  | preIncSub (name : String) (index : Arith)
  | preDecSub (name : String) (index : Arith)
  | postIncSub (name : String) (index : Arith)
  | postDecSub (name : String) (index : Arith)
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
  | assignSub (name : String) (index : Arith) (e : Arith)
  | addAssignSub (name : String) (index : Arith) (e : Arith)
  | subAssignSub (name : String) (index : Arith) (e : Arith)
  | mulAssignSub (name : String) (index : Arith) (e : Arith)
  | divAssignSub (name : String) (index : Arith) (e : Arith)
  | modAssignSub (name : String) (index : Arith) (e : Arith)
  | shlAssignSub (name : String) (index : Arith) (e : Arith)
  | shrAssignSub (name : String) (index : Arith) (e : Arith)
  | bitAndAssignSub (name : String) (index : Arith) (e : Arith)
  | bitXorAssignSub (name : String) (index : Arith) (e : Arith)
  | bitOrAssignSub (name : String) (index : Arith) (e : Arith)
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
  ["+", "-", "*", "/", "%", "<", ">", "=", "&", "^", "|", "!", "~", "?", ":", "(", ")", ",", "[", "]"]

/-- Skip spaces; `true` when the first non-space character is a digit. -/
def startsWithDigit : List Char → Bool
  | [] => false
  | c :: rest => if isSpaceC c then startsWithDigit rest else isDigitC c

/-- Skip spaces; `true` when the first non-space characters are a
run of `+`/`-` signs followed by a digit (`x++ ++1` is `x++ + +1`,
`x+++++1` is `x++ + + + 1`). -/
def pairThenDigit : List Char → Bool
  | c :: rest =>
    if isSpaceC c then pairThenDigit rest
    else if c == '+' || c == '-' then pairThenDigit rest || startsWithDigit rest
    else false
  | _ => false

/-- Skip spaces; `true` when the first non-space character is a name
start (`1++B`, `1++ B`, `1++(B)` — the last is false, as Bash reads
only the first `+` when no name follows). -/
def nextIsName : List Char → Bool
  | [] => false
  | c :: rest => if isSpaceC c then nextIsName rest else isAlphaC c

mutual

/-- Lex a list of characters into tokens. Numbers run over digits
and letters (`0xFF`, `16#ff`, `2#1010`); names over letters, digits
and `_`. Any other character must start a known operator. After an
operand, a run of `+`/`-` characters splits into single signs: Bash
lexes `++`/`--` only where a unary operator can follow, so `1--1` is
`1 - -1` and `1---x` is `1 - --x`, while `++x` after a binary
operator still binds to the name. -/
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
        else if (c == '+' && d == '+' && e == '+') || (c == '-' && d == '-' && e == '-') then
          -- A run of three or more identical signs groups its pairs
          -- from the right: `---y` is `- --y` and `----y` is
          -- `- - --y`, so emit one single sign and re-lex the rest.
          (tokenizeChars (d :: e :: rest')).map fun ts => .op (c.toString) :: ts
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

/-- Accumulate a number token, then continue lexing. A `++`/`--`
pair directly after a number is never a postfix: Bash looks at the
first non-space character after the pair — a name start makes it a
syntax error (`1++B`, `1++ B`, `1--B`), a digit or anything else
means only the first sign is an operator and the remaining run is
re-lexed, so `++`/`--` may still bind as a prefix to a name
(`1+++B` is `1 + ++B`, `1++1` is `1 + +1`, `1--1` is `1 - -1`). -/
def scanNum : List Char → List Char → Option (List Tok)
  | acc, [] => some [.num (String.ofList acc)]
  | acc, c :: rest =>
    if isAlnumC c || c == '#' || c == '@' || c == '_' then scanNum (acc ++ [c]) rest
    else if c == '+' || c == '-' then
      (tokenizeAfterNumber (c :: rest)).map fun ts => .num (String.ofList acc) :: ts
    else (tokenizeChars (c :: rest)).map fun ts => .num (String.ofList acc) :: ts

/-- Lex a sign run directly after a number. The first sign is
always an operator; a `++`/`--` pair followed by a name start is
a syntax error. Any remaining run is handed to `tokenizeChars`,
which lexes a further `++`/`--` as a prefix on a name. -/
def tokenizeAfterNumber : List Char → Option (List Tok)
  | [] => some []
  | c :: rest =>
    if isSpaceC c then tokenizeAfterNumber rest
    else if c == '+' || c == '-' then
      match rest with
      | d :: rest' =>
        if d == c && nextIsName rest' then none
        else (tokenizeChars (d :: rest')).map fun ts => .op (c.toString) :: ts
      | [] => some [.op (c.toString)]
    else (tokenizeChars (c :: rest)).map fun ts => .op (c.toString) :: ts

/-- Lex a run of `+`/`-` characters (and the space between them) as
single-sign tokens, then hand the rest to `tokenizeChars`. Bash splits
the run greedily into binary and unary signs; a `++`/`--` token is
never produced here, so a following name is not incremented. -/
def tokenizeSigns : List Char → Option (List Tok)
  | [] => some []
  | c :: rest =>
    if isSpaceC c then
      tokenizeSigns rest
    else if c == '+' || c == '-' then
      (tokenizeSigns rest).map fun ts => .op (c.toString) :: ts
    else
      tokenizeChars (c :: rest)

/-- Accumulate a name token, then continue lexing. A following `++`
or `--` stays a single operator token for the postfix forms, and a
following `+=`/`-=`/`*=`/`/=`/`%=`/`&=`/`^=`/`|=` stays a compound
assignment token. Any other `+`/`-` run is lexed as single signs, so
`x++1` is `x++` followed by `1`, `x++ +1` is `x++ + 1`, and `x+=2`
is `x` `+=` `2`. -/
def scanName : List Char → List Char → Option (List Tok)
  | acc, [] => some [.name (String.ofList acc)]
  | acc, c :: d :: e :: f :: tail =>
    if isAlnumC c then scanName (acc ++ [c]) (d :: e :: f :: tail)
    else if (c == '+' && d == '+') || (c == '-' && d == '-') then
      -- The first pair is the postfix. A further run of signs is
      -- lexed as single signs when a number follows it
      -- (`x+++++1` is `x++ + + + 1`, `x++ ++1` is `x++ + + 1`).
      -- Before a name, exactly one further pair is an error
      -- (`x++++x`), while three or more further signs are a single
      -- sign followed by a prefix pair (`x+++++x` is `x++ + ++x`).
      if pairThenDigit (e :: f :: tail) then
        (tokenizeSigns (e :: f :: tail)).map
          fun ts => .name (String.ofList acc) :: .op (String.ofList [c, d]) :: ts
      else if (e == '+' || e == '-') && !(f == '+' || f == '-') then
        (tokenizeChars (f :: tail)).map
          fun ts => .name (String.ofList acc) :: .op (String.ofList [c, d]) :: .op (e.toString) :: ts
      else if (e == '+' || e == '-') && (f == '+' || f == '-') &&
          match tail with
          | [] => true
          | h :: _ => isAlphaC h || isSpaceC h then
        none
      else if (e == '+' || e == '-') && (f == '+' || f == '-') then
        -- Three or more further signs: one single sign, then the
        -- rest (`x+++++x` is `x++ + ++x`).
        (tokenizeChars (f :: tail)).map
          fun ts => .name (String.ofList acc) :: .op (String.ofList [c, d]) :: .op (e.toString) :: ts
      else (tokenizeChars (c :: d :: e :: f :: tail)).map fun ts => .name (String.ofList acc) :: ts
    else if ((c == '+' || c == '-' || c == '*' || c == '/' || c == '%' ||
        c == '&' || c == '^' || c == '|') && d == '=') then
      (tokenizeChars (c :: d :: e :: f :: tail)).map fun ts => .name (String.ofList acc) :: ts
    else if c == '+' || c == '-' then
      (tokenizeSigns (c :: d :: e :: f :: tail)).map fun ts => .name (String.ofList acc) :: ts
    else (tokenizeChars (c :: d :: e :: f :: tail)).map fun ts => .name (String.ofList acc) :: ts
  | acc, c :: d :: e :: tail =>
    if isAlnumC c then scanName (acc ++ [c]) (d :: e :: tail)
    else if (c == '+' && d == '+') || (c == '-' && d == '-') then
      (tokenizeChars (c :: d :: e :: tail)).map fun ts => .name (String.ofList acc) :: ts
    else if ((c == '+' || c == '-' || c == '*' || c == '/' || c == '%' ||
        c == '&' || c == '^' || c == '|') && d == '=') then
      (tokenizeChars (c :: d :: e :: tail)).map fun ts => .name (String.ofList acc) :: ts
    else if c == '+' || c == '-' then
      (tokenizeSigns (c :: d :: e :: tail)).map fun ts => .name (String.ofList acc) :: ts
    else (tokenizeChars (c :: d :: e :: tail)).map fun ts => .name (String.ofList acc) :: ts
  | acc, c :: d :: tail =>
    if isAlnumC c then scanName (acc ++ [c]) (d :: tail)
    else if (c == '+' && d == '+') || (c == '-' && d == '-') then
      -- A pair directly before a number splits into two signs:
      -- `x++ ++1` is `x++ + +1`, and so is `x++ ++ 1` (spaces do
      -- not change which token the pair is).
      if pairThenDigit tail then
        (tokenizeSigns tail).map
          fun ts => .name (String.ofList acc) :: .op (String.ofList [c, d]) :: ts
      else (tokenizeChars (c :: d :: tail)).map fun ts => .name (String.ofList acc) :: ts
    else if ((c == '+' || c == '-' || c == '*' || c == '/' || c == '%' ||
        c == '&' || c == '^' || c == '|') && d == '=') then
      (tokenizeChars (c :: d :: tail)).map fun ts => .name (String.ofList acc) :: ts
    else if c == '+' || c == '-' then
      (tokenizeSigns (c :: d :: tail)).map fun ts => .name (String.ofList acc) :: ts
    else (tokenizeChars (c :: d :: tail)).map fun ts => .name (String.ofList acc) :: ts
  | acc, [c] =>
    if isAlnumC c then some [.name (String.ofList (acc ++ [c]))]
    else if c == '+' || c == '-' then
      (tokenizeSigns [c]).map fun ts => .name (String.ofList acc) :: ts
    else (tokenizeChars [c]).map fun ts => .name (String.ofList acc) :: ts

end

/-- Value of one base-`base` digit, or `none` for a non-digit.
Decimal digits are 0-9, lowercase letters 10-35, and uppercase
letters 10-35 in bases up to 36 but 36-61 above base 36, as in Bash.
`@` and `_` are the digits 62 and 63. Digits at or above the base are
rejected by `digitValueList`. -/
def digitValue (base : Nat) (c : Char) : Option Int :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'Z' then
    some (if base ≤ 36 then c.toNat - 55 else c.toNat - 29)
  else if c == '@' then some 62
  else if c == '_' then some 63
  else none

/-- Accumulate a digit string left to right in `base`, rejecting
digits at or above the base. -/
def digitValueList : Nat → Int → List Char → Option Int
  | _, acc, [] => some acc
  | base, acc, c :: rest =>
    match digitValue base c with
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
        match parseUnary fuel (advance st) with
        | some (e, st2) => some (.pos e, st2)
        | none => none
    | some (.op "--") =>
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

/-- The value of an expression that is a literal under a chain of
unary `+`, `-`, `!` and `~` (`-1`, `-+1`, `~0`), or `none` when
the sign chain reaches anything else. `!` and `~` are handled
exactly: `!n` is `1` for `n = 0` and `0` otherwise, `~n` is
`-n - 1`. -/
def literalVal? : Arith → Option Int
  | .lit n => some n
  | .neg e => literalVal? e |>.map (· * -1)
  | .pos e => literalVal? e
  | .not e => literalVal? e |>.map fun n => if n = 0 then 1 else 0
  | .bitNot e => literalVal? e |>.map fun n => -n - 1
  | _ => none

/-- `some true` when the expression is statically negative, `some
false` when it is statically non-negative, `none` when its sign is
not known without evaluating (`2 ** -X`, `2 ** (-1 ** 2)`). A
power is negative only for a negative literal base to an odd
literal exponent; otherwise the sign chain is decided by
`literalVal?` (`-0` is not negative, `~0` is). -/
def staticallyNeg? : Arith → Option Bool
  | .pow l r =>
      match literalVal? l, literalVal? r with
      | some a, some b => some (a < 0 && b % 2 ≠ 0)
      | _, _ => none
  | e => (literalVal? e).map fun n => n < 0

/-- `true` when the expression contains a `**` whose exponent is
statically negative (`2 ** -1`, `2 ** -+1`, `2 ** - 1`, even
inside a branch `&&`, `||` or `?:` never evaluates). Bash reports
these at parse time, before any short-circuiting. A named exponent
is not flagged: its value is only known when evaluated. -/
def staticallyNegExp : Arith → Bool
  | .neg e | .pos e | .not e | .bitNot e => staticallyNegExp e
  | .pow l r => staticallyNegExp l || staticallyNegExp r || (staticallyNeg? r = some true)
  | .add l r | .sub l r | .mul l r | .div l r | .mod l r | .shl l r | .shr l r
  | .lt l r | .le l r | .gt l r | .ge l r | .eq l r | .ne l r
  | .bitAnd l r | .bitXor l r | .bitOr l r | .land l r | .lor l r
  | .comma l r => staticallyNegExp l || staticallyNegExp r
  | .ternary c t e => staticallyNegExp c || staticallyNegExp t || staticallyNegExp e
  | .assign _ e | .addAssign _ e | .subAssign _ e | .mulAssign _ e | .divAssign _ e
  | .modAssign _ e | .shlAssign _ e | .shrAssign _ e | .bitAndAssign _ e
  | .bitXorAssign _ e | .bitOrAssign _ e => staticallyNegExp e
  | .assignSub _ idx e | .addAssignSub _ idx e | .subAssignSub _ idx e
  | .mulAssignSub _ idx e | .divAssignSub _ idx e | .modAssignSub _ idx e
  | .shlAssignSub _ idx e | .shrAssignSub _ idx e | .bitAndAssignSub _ idx e
  | .bitXorAssignSub _ idx e | .bitOrAssignSub _ idx e =>
    staticallyNegExp idx || staticallyNegExp e
  | .subscript _ idx | .preIncSub _ idx | .preDecSub _ idx
  | .postIncSub _ idx | .postDecSub _ idx => staticallyNegExp idx
  | _ => false

/-- Parse a whole arithmetic expression string. Empty input is `0`,
as in Bash. Trailing tokens are rejected. A statically negative
exponent (`2 ** -1`) is rejected even inside a branch `&&`, `||`
or `?:` never evaluates, as Bash reports it at parse time. -/
def parseArith (src : String) : Option Arith :=
  match tokenizeChars src.toList with
  | none => none
  | some [] => some (.lit 0)
  | some toks =>
    match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
    | some (e, st) => if st.pos = toks.length && !staticallyNegExp e then some e else none
    | none => none

end BashLean.Semantics
