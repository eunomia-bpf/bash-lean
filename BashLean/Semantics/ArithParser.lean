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


/-- Parse-time fold of an arithmetic expression, as Bash evaluates
a `**` exponent when deciding whether it is negative: every name
is `0` (its text is never read and assignments do not persist —
`2 ** (B = 2, B - 1)` is rejected as `0 - 1`), division by zero
yields its dividend (so `2 ** (-1 / 0)` is rejected while
`2 ** (1 / 0 - 1)` is not), remainder by zero yields `0`, and
`&&`, `||` and `?:` fold only the side they select. A `**` whose
own exponent folds to a negative value folds to `0` (its error
is reported by `foldNegExp`). -/
def foldArith : Arith → Int
  | .lit n => wrap64 n
  | .var _ => 0
  | .neg e => wrap64 (-foldArith e)
  | .pos e => foldArith e
  | .not e => if foldArith e = 0 then 1 else 0
  | .bitNot e => bitNot (foldArith e)
  | .add l r => wrap64 (foldArith l + foldArith r)
  | .sub l r => wrap64 (foldArith l - foldArith r)
  | .mul l r => wrap64 (foldArith l * foldArith r)
  | .div l r => if foldArith r = 0 then foldArith l else wrap64 (tdiv (foldArith l) (foldArith r))
  | .mod l r => if foldArith r = 0 then 0 else wrap64 (tmod (foldArith l) (foldArith r))
  | .pow l r => if foldArith r < 0 then 0 else powNat (foldArith l) (foldArith r).toNat
  | .shl l r => shl (foldArith l) (foldArith r)
  | .shr l r => shr (foldArith l) (foldArith r)
  | .lt l r => if foldArith l < foldArith r then 1 else 0
  | .le l r => if foldArith l ≤ foldArith r then 1 else 0
  | .gt l r => if foldArith l > foldArith r then 1 else 0
  | .ge l r => if foldArith l ≥ foldArith r then 1 else 0
  | .eq l r => if foldArith l = foldArith r then 1 else 0
  | .ne l r => if foldArith l ≠ foldArith r then 1 else 0
  | .bitAnd l r => bitAnd (foldArith l) (foldArith r)
  | .bitXor l r => bitXor (foldArith l) (foldArith r)
  | .bitOr l r => bitOr (foldArith l) (foldArith r)
  | .land l r => if foldArith l = 0 then 0 else (if foldArith r ≠ 0 then 1 else 0)
  | .lor l r => if foldArith l ≠ 0 then 1 else (if foldArith r ≠ 0 then 1 else 0)
  | .preInc _ => 1
  | .preDec _ => -1
  | .postInc _ => 0
  | .postDec _ => 0
  | .subscript _ _ => 0
  | .preIncSub _ _ => 1
  | .preDecSub _ _ => -1
  | .postIncSub _ _ => 0
  | .postDecSub _ _ => 0
  | .assign _ e => wrap64 (foldArith e)
  | .addAssign _ e => wrap64 (0 + foldArith e)
  | .subAssign _ e => wrap64 (0 - foldArith e)
  | .mulAssign _ e => wrap64 (0 * foldArith e)
  | .divAssign _ e => if foldArith e = 0 then 0 else wrap64 (tdiv 0 (foldArith e))
  | .modAssign _ e => if foldArith e = 0 then 0 else wrap64 (tmod 0 (foldArith e))
  | .shlAssign _ e => shl 0 (foldArith e)
  | .shrAssign _ e => shr 0 (foldArith e)
  | .bitAndAssign _ e => bitAnd 0 (foldArith e)
  | .bitXorAssign _ e => bitXor 0 (foldArith e)
  | .bitOrAssign _ e => bitOr 0 (foldArith e)
  | .assignSub _ _ e => wrap64 (foldArith e)
  | .addAssignSub _ _ e => wrap64 (0 + foldArith e)
  | .subAssignSub _ _ e => wrap64 (0 - foldArith e)
  | .mulAssignSub _ _ e => wrap64 (0 * foldArith e)
  | .divAssignSub _ _ e => if foldArith e = 0 then 0 else wrap64 (tdiv 0 (foldArith e))
  | .modAssignSub _ _ e => if foldArith e = 0 then 0 else wrap64 (tmod 0 (foldArith e))
  | .shlAssignSub _ _ e => shl 0 (foldArith e)
  | .shrAssignSub _ _ e => shr 0 (foldArith e)
  | .bitAndAssignSub _ _ e => bitAnd 0 (foldArith e)
  | .bitXorAssignSub _ _ e => bitXor 0 (foldArith e)
  | .bitOrAssignSub _ _ e => bitOr 0 (foldArith e)
  | .ternary cond thenE elseE => if foldArith cond ≠ 0 then foldArith thenE else foldArith elseE
  | .comma _ r => foldArith r

/-- `true` when any `**` in `e` has an exponent whose parse-time
fold is negative. Each `**` folds its exponent independently:
a nested exponent is checked on its own, and the fold of an
enclosing exponent does not feed into it. -/
def foldNegExp (e : Arith) : Bool :=
  match e with
  | .pow l r =>
      foldNegExp l || foldNegExp r || (foldArith r < 0)
  | .neg e | .pos e | .not e | .bitNot e => foldNegExp e
  | .add l r | .sub l r | .mul l r | .div l r | .mod l r | .shl l r | .shr l r
  | .lt l r | .le l r | .gt l r | .ge l r | .eq l r | .ne l r
  | .bitAnd l r | .bitXor l r | .bitOr l r | .land l r | .lor l r
  | .comma l r => foldNegExp l || foldNegExp r
  | .ternary c t e => foldNegExp c || foldNegExp t || foldNegExp e
  | .assign _ e | .addAssign _ e | .subAssign _ e | .mulAssign _ e | .divAssign _ e
  | .modAssign _ e | .shlAssign _ e | .shrAssign _ e | .bitAndAssign _ e
  | .bitXorAssign _ e | .bitOrAssign _ e => foldNegExp e
  | .assignSub _ idx e | .addAssignSub _ idx e | .subAssignSub _ idx e
  | .mulAssignSub _ idx e | .divAssignSub _ idx e | .modAssignSub _ idx e
  | .shlAssignSub _ idx e | .shrAssignSub _ idx e | .bitAndAssignSub _ idx e
  | .bitXorAssignSub _ idx e | .bitOrAssignSub _ idx e =>
    foldNegExp idx || foldNegExp e
  | .subscript _ idx | .preIncSub _ idx | .preDecSub _ idx
  | .postIncSub _ idx | .postDecSub _ idx => foldNegExp idx
  | _ => false

/-- `true` when the expression contains a `**` whose exponent is
negative under the parse-time fold, even inside a branch `&&`,
`||` or `?:` never evaluates. Bash reports these at parse time,
before any short-circuiting. The fold treats every name as `0`,
division by zero as its dividend and remainder by zero as `0`,
so `2 ** (1 - 2)`, `2 ** (B - 1)` and `2 ** (-1 / 0)` are
rejected while `2 ** (B - 0)`, `2 ** (X)`, `2 ** (1 / 0)` and
`2 ** (1 / 0 - 1)` are not. -/
def staticallyNegExp (e : Arith) : Bool := foldNegExp e

theorem foldArith_lit (n : Int) : foldArith (.lit n) = wrap64 n := rfl

theorem foldArith_var (name : String) : foldArith (.var name) = 0 := rfl

theorem foldArith_neg {e : Arith} {v : Int} (h : foldArith e = v) :
    foldArith (.neg e) = wrap64 (-v) := by simp only [foldArith, h]

theorem foldArith_add {l r : Arith} {a b : Int}
    (hl : foldArith l = a) (hr : foldArith r = b) :
    foldArith (.add l r) = wrap64 (a + b) := by simp only [foldArith, hl, hr]

theorem foldArith_div_zero {l r : Arith} {a : Int}
    (hl : foldArith l = a) (hr : foldArith r = 0) :
    foldArith (.div l r) = a := by simp only [foldArith, hl, hr]; split <;> simp_all

theorem foldArith_mod_zero {l r : Arith} {a : Int}
    (hl : foldArith l = a) (hr : foldArith r = 0) :
    foldArith (.mod l r) = 0 := by simp only [foldArith, hl, hr]; split <;> simp_all

theorem foldArith_subscript (name : String) (idx : Arith) :
    foldArith (.subscript name idx) = 0 := rfl

theorem staticallyNegExp_pow_neg_exp {l r : Arith} (h : foldArith r < 0) :
    staticallyNegExp (.pow l r) = true := by
  simp [staticallyNegExp, foldNegExp, h]

theorem staticallyNegExp_pow_nonneg {l r : Arith} (h : 0 ≤ foldArith r) :
    staticallyNegExp (.pow l r) = (staticallyNegExp l || staticallyNegExp r) := by
  have h1 : ¬(foldArith r < 0) := by omega
  simp [staticallyNegExp, foldNegExp, h1]

end BashLean.Semantics
