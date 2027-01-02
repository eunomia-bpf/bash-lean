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
/-- Arithmetic whitespace is exactly space, tab and newline. A
carriage return, vertical tab or form feed is not whitespace in
Bash arithmetic: it is an invalid operator wherever it appears, so
the tokenizer rejects it instead of skipping it. -/
def isSpaceC (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n'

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
    else if c == ')' then
      -- After a parenthesized operand, a `++`/`--` pair is not a
      -- postfix: Bash applies the same rule as after a number, so
      -- `(1)++1` is `1 + +1` and `(1)++B` is a syntax error.
      (tokenizeAfterNumber rest).map fun ts => .op ")" :: ts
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
termination_by xs => (xs.length, 0)
decreasing_by
  all_goals
    first
      | decreasing_tactic
      | apply Prod.Lex.left
        simp only [List.length_cons]
        omega
      | apply Prod.Lex.right
        decide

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
termination_by _acc xs => (xs.length, 2)
decreasing_by
  all_goals
    first
      | decreasing_tactic
      | apply Prod.Lex.left
        simp only [List.length_cons]
        omega
      | apply Prod.Lex.right
        decide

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
    else tokenizeChars (c :: rest)
termination_by xs => (xs.length, 1)
decreasing_by
  all_goals
    first
      | decreasing_tactic
      | apply Prod.Lex.left
        simp only [List.length_cons]
        omega
      | apply Prod.Lex.right
        decide

/-- Skip spaces; `true` when the first non-space character is a name
start. A `++`/`--` pair in a sign run binds as a prefix increment
only when a name follows it (`N+ ++N` is `N + ++N`, `N+ ++ N` too),
as Bash lexes the pair once a unary operator can follow. -/
def pairThenName : List Char → Bool
  | [] => false
  | c :: rest => if isSpaceC c then pairThenName rest else isAlphaC c

/-- Lex a run of `+`/`-` characters (and the space between them) as
single-sign tokens, then hand the rest to `tokenizeChars`. A `++`/`--`
pair followed (after spaces) by a name stays one token, so it binds
as a prefix increment (`N+ ++N`, `N+ + ++N`); any other pair splits
into single signs (`N+ ++1` is `N + +1`, `N+ ++` is an error). -/
def tokenizeSigns : List Char → Option (List Tok)
  | [] => some []
  | c :: rest =>
    if isSpaceC c then
      tokenizeSigns rest
    else if c == '+' || c == '-' then
      match rest with
      | d :: rest' =>
        if d == c && pairThenName rest' then
          (tokenizeChars rest').map fun ts => .op (String.ofList [c, d]) :: ts
        else
          (tokenizeSigns (d :: rest')).map fun ts => .op (c.toString) :: ts
      | [] =>
        some [.op (c.toString)]
    else
      tokenizeChars (c :: rest)
termination_by xs => (xs.length, 1)
decreasing_by
  all_goals
    first
      | decreasing_tactic
      | apply Prod.Lex.left
        simp only [List.length_cons]
        omega
      | apply Prod.Lex.right
        decide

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
    else if c == '[' && d == ']' then
      (tokenizeChars (e :: f :: tail)).map fun ts => .name (String.ofList acc) :: .op "[]" :: ts
    else if c == '[' then
      (tokenizeChars (d :: e :: f :: tail)).map fun ts => .name (String.ofList acc) :: .op "[" :: ts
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
    else if c == '[' && d == ']' then
      (tokenizeChars (e :: tail)).map fun ts => .name (String.ofList acc) :: .op "[]" :: ts
    else if c == '[' then
      (tokenizeChars (d :: e :: tail)).map fun ts => .name (String.ofList acc) :: .op "[" :: ts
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
    else if c == '[' && d == ']' then
      (tokenizeChars tail).map fun ts => .name (String.ofList acc) :: .op "[]" :: ts
    else if c == '[' then
      (tokenizeChars (d :: tail)).map fun ts => .name (String.ofList acc) :: .op "[" :: ts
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
    else if c == '[' then some [.name (String.ofList acc), .op "["]
    else if c == '+' || c == '-' then
      (tokenizeSigns [c]).map fun ts => .name (String.ofList acc) :: ts
    else (tokenizeChars [c]).map fun ts => .name (String.ofList acc) :: ts
termination_by _acc xs => (xs.length, 2)
decreasing_by
  all_goals
    first
      | apply Prod.Lex.left
        simp only [List.length_cons]
        omega
      | apply Prod.Lex.right
        omega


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


/-- The value of a closed expression built only from literals and
pure operators (`+ - * / % ** << >> < <= > >= == != & ^ | && || ! ~`
and unary `+`/`-`), or `none` when it reads a variable, mutates
state, or would itself error (division by zero, a negative
exponent). Every step mirrors `evalArith`'s wrapping and
truncation, so a folded value is exactly the value `evalArith`
would produce. `&&` and `||` short-circuit as in `evalArith`, so
their unselected side need not be constant. -/
def constVal? : Arith → Option Int
  | .lit n => some (wrap64 n)
  | .neg e => constVal? e |>.map fun v => wrap64 (-v)
  | .pos e => constVal? e
  | .not e => constVal? e |>.map fun v => if v = 0 then 1 else 0
  | .bitNot e => constVal? e |>.map bitNot
  | .add l r => constVal? l >>= fun a => (constVal? r).map fun b => wrap64 (a + b)
  | .sub l r => constVal? l >>= fun a => (constVal? r).map fun b => wrap64 (a - b)
  | .mul l r => constVal? l >>= fun a => (constVal? r).map fun b => wrap64 (a * b)
  | .div l r =>
      constVal? l >>= fun a => constVal? r >>= fun b =>
        if b = 0 then none else some (wrap64 (tdiv a b))
  | .mod l r =>
      constVal? l >>= fun a => constVal? r >>= fun b =>
        if b = 0 then none else some (wrap64 (tmod a b))
  | .pow l r => constVal? l >>= fun a => constVal? r >>= fun b => powOpt a b
  | .shl l r => constVal? l >>= fun a => (constVal? r).map fun b => shl a b
  | .shr l r => constVal? l >>= fun a => (constVal? r).map fun b => shr a b
  | .lt l r => constVal? l >>= fun a => (constVal? r).map fun b => if a < b then 1 else 0
  | .le l r => constVal? l >>= fun a => (constVal? r).map fun b => if a ≤ b then 1 else 0
  | .gt l r => constVal? l >>= fun a => (constVal? r).map fun b => if a > b then 1 else 0
  | .ge l r => constVal? l >>= fun a => (constVal? r).map fun b => if a ≥ b then 1 else 0
  | .eq l r => constVal? l >>= fun a => (constVal? r).map fun b => if a = b then 1 else 0
  | .ne l r => constVal? l >>= fun a => (constVal? r).map fun b => if a ≠ b then 1 else 0
  | .bitAnd l r => constVal? l >>= fun a => (constVal? r).map fun b => bitAnd a b
  | .bitXor l r => constVal? l >>= fun a => (constVal? r).map fun b => bitXor a b
  | .bitOr l r => constVal? l >>= fun a => (constVal? r).map fun b => bitOr a b
  | .land l r =>
      constVal? l >>= fun a =>
        if a = 0 then some 0 else (constVal? r).map fun b => if b ≠ 0 then 1 else 0
  | .lor l r =>
      constVal? l >>= fun a =>
        if a ≠ 0 then some 1 else (constVal? r).map fun b => if b ≠ 0 then 1 else 0
  | .comma _ r => constVal? r
  | _ => none

/-- `some true` when the expression is constant and negative, `some
false` when it is constant and non-negative, `none` when its value
is not constant (`2 ** -X`) or its evaluation would error. -/
def staticallyNeg? (e : Arith) : Option Bool :=
  (constVal? e).map fun n => n < 0

/-- `true` when the expression contains any `**` with a constant
negative exponent, at any depth: used only for positions Bash
rejects before evaluation, where the exponent is never reached. -/
def containsNegExp : Arith → Bool
  | .neg e | .pos e | .not e | .bitNot e => containsNegExp e
  | .pow l r => containsNegExp l || containsNegExp r || (staticallyNeg? r = some true)
  | .add l r | .sub l r | .mul l r | .div l r | .mod l r | .shl l r | .shr l r
  | .lt l r | .le l r | .gt l r | .ge l r | .eq l r | .ne l r
  | .bitAnd l r | .bitXor l r | .bitOr l r | .land l r | .lor l r
  | .comma l r => containsNegExp l || containsNegExp r
  | .ternary c t e => containsNegExp c || containsNegExp t || containsNegExp e
  | .assign _ e | .addAssign _ e | .subAssign _ e | .mulAssign _ e | .divAssign _ e
  | .modAssign _ e | .shlAssign _ e | .shrAssign _ e | .bitAndAssign _ e
  | .bitXorAssign _ e | .bitOrAssign _ e => containsNegExp e
  | .assignSub _ idx e | .addAssignSub _ idx e | .subAssignSub _ idx e
  | .mulAssignSub _ idx e | .divAssignSub _ idx e | .modAssignSub _ idx e
  | .shlAssignSub _ idx e | .shrAssignSub _ idx e | .bitAndAssignSub _ idx e
  | .bitXorAssignSub _ idx e | .bitOrAssignSub _ idx e =>
    containsNegExp idx || containsNegExp e
  | .subscript _ idx | .preIncSub _ idx | .preDecSub _ idx
  | .postIncSub _ idx | .postDecSub _ idx => containsNegExp idx
  | _ => false

/-- `true` when the expression contains a `**` with a constant
negative exponent in a position Bash rejects before any
evaluation: inside a branch of `?:`, or anywhere inside the
right operand of `&&` or `||` when the left operand is a
constant that decides the operator (`0 && …`, `1 || …`). Bash
reports these at parse time, so an assignment inside the
rejected branch never runs, while an assignment before the
operator still persists (it is evaluated first). A `**` in a
sequential position is left to the evaluator, so `B=2, 2 ** -1`
still records `B=2` when it fails, and `1 && (B=2, 2 ** -1)`
records `B=2` before failing. A named exponent is not flagged:
its value is only known when evaluated. -/
def staticallyNegExp : Arith → Bool
  | .neg e | .pos e | .not e | .bitNot e => staticallyNegExp e
  | .pow l r => staticallyNegExp l || staticallyNegExp r
  | .add l r | .sub l r | .mul l r | .div l r | .mod l r | .shl l r | .shr l r
  | .lt l r | .le l r | .gt l r | .ge l r | .eq l r | .ne l r
  | .bitAnd l r | .bitXor l r | .bitOr l r
  | .comma l r => staticallyNegExp l || staticallyNegExp r
  | .land l r => staticallyNegExp l || (constVal? l = some 0 && containsNegExp r)
  | .lor l r => staticallyNegExp l || (constVal? l = some 1 && containsNegExp r)
  | .ternary c t e => staticallyNegExp c || containsNegExp t || containsNegExp e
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

end BashLean.Semantics
