import BashLean.Semantics.ArithParse

namespace BashLean.Semantics

/-!
# The environment after an arithmetic syntax error

Bash evaluates an arithmetic expression while it reads it, and stops at the
first error. So each effect before the error stays, and no later effect occurs.

`stopAt` finds the longest prefix of the tokens that can start an expression.
It puts an operand that always fails after this prefix and closes the open
groups. The evaluator then reaches exactly the effects before the error.
-/

/-- The operand `(2 ** -1)`. It fails in a skipped branch too. -/
def failingOperand : List Tok :=
  [.op "(", .num "2", .op "**", .op "-", .num "1", .op ")"]

/-- The tokens that close the groups and the conditionals that are open at the
end of `toks`. -/
def closeGroups (toks : List Tok) : List Tok :=
  (toks.foldl step []).flatMap fun o => if o = ":" then [.op ":", .num "0"] else [.op o]
where
  step (stack : List String) : Tok → List String
    | .op "(" => ")" :: stack
    | .op "[" => "]" :: stack
    | .op "?" => ":" :: stack
    | .op o => if stack.head? = some o then stack.tail else stack
    | _ => stack

/-- Parse a complete token list. -/
def parseTokens (toks : List Tok) : Option Arith :=
  match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
  | some (e, st) => if st.pos = toks.length then some e else none
  | none => none

/-- The tokens, if they parse. -/
def parsing (toks : List Tok) : Option (List Tok) :=
  (parseTokens toks).map fun _ => toks

/-- Is this an assignment operator? -/
def isAssignOp : Tok → Bool
  | .op o => o = "=" || (assignSubCtor o).isSome
  | _ => false

/-- Split the tokens after a name into its subscript `[ … ]`, if there is one,
and the rest. `depth` counts the open brackets. A subscript without an end
gives `none`. -/
def splitSubscript (depth : Nat) : List Tok → Option (List Tok × List Tok)
  | .op "[" :: rest => (splitSubscript (depth + 1) rest).map fun r => (.op "[" :: r.1, r.2)
  | toks@(t :: rest) =>
    if depth = 0 then some ([], toks)
    else if t = .op "]" && depth = 1 then some ([t], rest)
    else (splitSubscript (if t = .op "]" then depth - 1 else depth) rest).map
      fun r => (t :: r.1, r.2)
  | [] => if depth = 0 then some ([], []) else none

/-- Does Bash fail as it reads the first of these tokens? After a name, it also
reads the next token. `unreadable` tells whether a character that is not a
token follows `toks`. -/
def unreadAt (unreadable : Bool) : Nat → List Tok → Bool
  | _, [] => unreadable
  | _, .num text :: _ => (parseNumber text).isNone
  | fuel + 1, .name _ :: rest =>
    match splitSubscript 0 rest with
    | some (_, rest) => unreadAt unreadable fuel rest
    | none => true
  | _, .op o :: _ => o = "[" || o = "]"
  | 0, .name _ :: _ => false

/-- The tokens before the name, with its subscript, at the end of `toks`. -/
def beforeLastName (toks : List Tok) : Option (List Tok) :=
  (List.range toks.length).findSome? fun i =>
    match toks.drop i with
    | .name _ :: rest =>
      match splitSubscript 0 rest with
      | some (_, []) => some (toks.take i)
      | _ => none
    | _ => none

/-- Is the last token `++` or `--`? -/
def endsInStep (toks : List Tok) : Bool :=
  toks.getLast? = some (.op "++") || toks.getLast? = some (.op "--")

/-- Tokens that read the value of an unexpected name at the start of `toks`.
They go after a complete operand `e` and give `e ** (name, 1)`, which has the
value of `e`. Before `=`, Bash does not read the value, except if `e` is a step
such as `++A` (`afterStep`). -/
def readName (afterStep : Bool) (toks : List Tok) : List Tok :=
  match toks with
  | .name n :: rest =>
    match splitSubscript 0 rest with
    | some (sub, next) =>
      if next.head? = some (.op "=") && !afterStep then []
      else .op "**" :: .op "(" :: .name n :: sub ++ [.op ",", .num "1", .op ")"]
    | none => []
  | _ => []

/-- Does each name in the first `k` tokens have a complete subscript or none?
Bash reads a subscript as one unit, so it does not evaluate one that has no
end. -/
def subscriptsEnd (toks : List Tok) (k : Nat) : Bool :=
  (List.range k).all fun i =>
    match toks.drop i with
    | .name _ :: rest => (splitSubscript 0 rest).isSome
    | _ => true

/-- The expression that fails where Bash stops, if it stops after the first `k`
tokens. `unreadable` tells whether a character that is not a token follows
`toks`, and `brackets` has the brackets of the text after that character.

If an operand is missing, the failing operand takes its place. If not, the
error is the token after an operand:

* Usually Bash has finished the expression, so `,` keeps its assignment
  (`B=3 x`). If the token is a name, Bash has also read its value, before that
  assignment (`readName`).
* An assignment operator fails before an outer assignment (`B=A++ =`). `**` has
  the highest precedence, so only its left operand runs.
* A `++` or `--` after `++A` fails in the same way.
* A token that Bash cannot read (`unreadAt`) also fails before an outer
  assignment. A name in front of it has no value yet, and a `++` or `--`
  before that name has not run. Bash also does not read the value of a name before `=`,
  except after `++` or `--`. -/
def stopAfter (toks : List Tok) (unreadable : Bool) (brackets : List Tok) (k : Nat) :
    Option (List Tok) :=
  let pre := toks.take k
  let rest := toks.drop k
  let groups := closeGroups pre
  let close := failingOperand ++ groups
  let inSubscript := groups.contains (.op "]") && rest.head? = some (.op "]")
  if !subscriptsEnd (toks ++ brackets) k then none else
  (parsing (pre ++ close)).or <|
    let afterStep := ((beforeLastName pre).map endsInStep).getD false
    let afterOperand := parsing (pre ++ .op "**" :: close)
    if unreadAt unreadable rest.length rest && !inSubscript then
      match beforeLastName pre with
      | some before =>
        parsing ((if endsInStep before then before.dropLast else before) ++ close)
      | none => afterOperand
    else if (rest.head?.map isAssignOp).getD false || (endsInStep (rest.take 1) &&
        afterStep) then
      match beforeLastName pre with
      | some before =>
        if rest.head? = some (.op "=") && !endsInStep before then parsing (before ++ close)
        else afterOperand
      | none => afterOperand
    else (parsing (pre ++ readName afterStep rest ++ .op "," :: close)).or
      (parsing (pre ++ .op "," :: close))

/-- Bash does not stop inside a subscript that has no end. So no expression
with such a subscript gives the environment after the error. -/
theorem stopAfter_unfinished {toks brackets : List Tok} {unreadable : Bool} {k : Nat}
    (h : subscriptsEnd (toks ++ brackets) k = false) :
    stopAfter toks unreadable brackets k = none := by
  simp [stopAfter, h]

/-- The expression for the longest prefix of `toks` that can start an
expression (`stopAfter`). -/
def stopAt (toks : List Tok) (unreadable : Bool) (brackets : List Tok) :
    Option (List Tok) :=
  (List.range (toks.length + 1)).reverse.findSome? (stopAfter toks unreadable brackets)

/-- Does the text start with `++` or `--` before a name? Bash reads this as one
token also after an operand, where it is not valid. -/
def startsWithStep : List Char → Bool
  | c :: d :: rest =>
    (c = '+' || c = '-') && d = c &&
      (((rest.dropWhile isSpaceC).head?.map isAlphaC).getD false)
  | _ => false

/-- The tokens before the first character that is not a token, whether Bash fails
as it reads that character, and the brackets after it. -/
def readableTokens (src : List Char) : List Tok × Bool × List Tok :=
  let split := (List.range src.length).reverse.findSome? fun k =>
    -- A prefix must not end inside or directly after such a token. One that ends
    -- in a space has the same tokens as a shorter one.
    if (src[k - 1]?.map isSpaceC).getD false || (k > 0 && startsWithStep (src.drop (k - 1))) ||
        (k > 1 && startsWithStep (src.drop (k - 2))) then none
    else (tokenizeChars (src.take k)).map fun toks =>
      (toks, !startsWithStep ((src.drop k).dropWhile isSpaceC),
        (src.drop k).filterMap fun c =>
          if c = '[' then some (.op "[") else if c = ']' then some (.op "]") else none)
  split.getD ([], true, [])

/-- The expression that has the effects of a text that does not parse, up to the
error (`stopAt`). -/
def stoppedTokens (chars : List Char) : Option (List Tok) :=
  match tokenizeChars chars with
  | some toks => stopAt toks false []
  | none =>
    let (toks, unreadable, brackets) := readableTokens chars
    stopAt toks unreadable brackets

/-- The text of a token. A `[` must directly follow the name, and each other
token has a space before it. -/
def Tok.chars : Tok → List Char
  | .op "[" => ['[']
  | .num t | .name t | .op t => ' ' :: t.toList

/-- Split the text after `[` at the matching `]`. `depth` counts the brackets
that are open inside. A bracket in quotes or after a backslash does not count.
The result has no double quotes. It keeps single quotes and backslashes, which
are errors in an index. Without a matching `]` or quote, it is `none`. -/
def closeSubscript (depth : Nat) (quote : Option Char) (escaped : Bool) :
    List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if escaped then (closeSubscript depth quote false rest).map fun r => (c :: r.1, r.2)
    else if c = '\\' && quote != some '\'' then
      (closeSubscript depth quote true rest).map fun r => (c :: r.1, r.2)
    else if quote = some c then
      (closeSubscript depth none false rest).map fun r => (if c = '"' then r else (c :: r.1, r.2))
    else if quote.isSome then
      (closeSubscript depth quote false rest).map fun r => (c :: r.1, r.2)
    else if c = '"' then closeSubscript depth (some c) false rest
    else if c = ']' && depth = 0 then some ([], rest)
    else
      let quote := if c = '\'' then some c else none
      let depth := if c = '[' then depth + 1 else if c = ']' then depth - 1 else depth
      (closeSubscript depth quote false rest).map fun r => (c :: r.1, r.2)

/-- Bash reads a subscript as text and parses it only if it needs the index. So
an error in an index that is not needed has no effect. This replaces:

* an index that does not parse, by the expression that has its effects up to the
  error and then fails (`stoppedTokens`);
* the subscripts `[]`, `[@]` and `[*]`, by `[1]`. For each of them, a read gives
  0 and a write has no effect. -/
def repairSubscripts : Nat → List Char → List Char
  | fuel + 1, c :: text =>
    if isAlnumC c then
      let word := c :: text.takeWhile isAlnumC
      let after := text.dropWhile isAlnumC
      match isAlphaC c, after with
      | true, '[' :: tail =>
        match closeSubscript 0 none false tail with
        | some (index, rest) =>
          let index := repairSubscripts fuel index
          let index :=
            if [[']'], ['@', ']'], ['*', ']']].any (·.isPrefixOf tail) then ['1']
            -- `X[""]` is `X[0]`.
            else if index = [] then ['0']
            else if (parseArith (String.ofList index)).isSome then index
            else ((stoppedTokens index).getD failingOperand).flatMap Tok.chars
          word ++ '[' :: index ++ ']' :: repairSubscripts fuel rest
        -- Bash evaluates nothing in a subscript that has no end.
        | none => word ++ ['[']
      | _, _ => word ++ repairSubscripts fuel after
    else c :: repairSubscripts fuel text
  | _, text => text

/-- The text with each subscript as a unit that parses (`repairSubscripts`). -/
def repairedText (src : String) : String :=
  String.ofList (repairSubscripts (src.length + 1) src.toList)

/-- Parse a text that `parseArith` rejects only because of its subscripts. -/
def repairedArith (src : String) : Option Arith :=
  parseArith (repairedText src)

/-- Parse the part of a text that Bash evaluates before the error, with an
operand that fails at its end (`stoppedTokens`). -/
def stoppedArith (src : String) : Option Arith :=
  (stoppedTokens (repairedText src).toList).bind parseTokens

end BashLean.Semantics
