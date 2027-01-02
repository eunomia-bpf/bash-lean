import BashLean.Semantics.Arithmetic

namespace BashLean.Semantics

open BashLean.OS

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
    | .openBracket => "]" :: stack
    | .detachedBracket => stack
    | .op "?" => ":" :: stack
    | .op o => if stack.head? = some o then stack.tail else stack
    | _ => stack

/-- Bash reports an error for `name[]`, but uses the value 0 and continues. It
does not read the scalar variable, and a `++` or `--` after it has no effect. -/
def emptySubscripts : List Tok → List Tok
  | .name _ :: .op "[]" :: .op "++" :: rest => .num "0" :: emptySubscripts rest
  | .name _ :: .op "[]" :: .op "--" :: rest => .num "0" :: emptySubscripts rest
  | .name _ :: .op "[]" :: rest => .num "0" :: emptySubscripts rest
  | t :: rest => t :: emptySubscripts rest
  | [] => []

/-- Parse a complete token list. -/
def parseTokens (source : List Tok) : Option Arith :=
  let toks := emptySubscripts source
  match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
  | some (e, st) => if st.pos = toks.length then some e else none
  | none => none

/-- Is this an assignment operator? -/
def isAssignOp : Tok → Bool
  | .op o => o = "=" || (assignSubCtor o).isSome
  | _ => false

/-- Split the tokens after a name into its subscript `[ … ]` or `[]`, if there is one,
and the rest. `depth` counts the open brackets. A subscript without an end
gives `none`. -/
def splitSubscript (depth : Nat) : List Tok → Option (List Tok × List Tok)
  | .openBracket :: rest => (splitSubscript (depth + 1) rest).map fun r => (.openBracket :: r.1, r.2)
  | .detachedBracket :: rest => (splitSubscript depth rest).map fun r => (.detachedBracket :: r.1, r.2)
  | toks@(t :: rest) =>
    if depth = 0 then if t = .op "[]" then some ([t], rest) else some ([], toks)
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
  | _, .op o :: _ => o = "]" || o = "[]"
  | _, .detachedBracket :: _ => true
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
    Option Arith :=
  let pre := toks.take k
  let rest := toks.drop k
  let groups := closeGroups pre
  let close := failingOperand ++ groups
  let inSubscript := groups.contains (.op "]") && rest.head? = some (.op "]")
  if !subscriptsEnd (toks ++ brackets) k then none else
  (parseTokens (pre ++ close)).or <|
    let afterStep := ((beforeLastName pre).map endsInStep).getD false
    let afterOperand := parseTokens (pre ++ .op "**" :: close)
    if unreadAt unreadable rest.length rest && !inSubscript then
      match beforeLastName pre with
      | some before =>
        parseTokens ((if endsInStep before then before.dropLast else before) ++ close)
      | none => afterOperand
    else if (rest.head?.map isAssignOp).getD false || (endsInStep (rest.take 1) &&
        afterStep) then
      match beforeLastName pre with
      | some before =>
        if rest.head? = some (.op "=") && !endsInStep before then parseTokens (before ++ close)
        else afterOperand
      | none => afterOperand
    else (parseTokens (pre ++ readName afterStep rest ++ .op "," :: close)).or
      (parseTokens (pre ++ .op "," :: close))

/-- Bash does not stop inside a subscript that has no end. So no expression
with such a subscript gives the environment after the error. -/
theorem stopAfter_unfinished {toks brackets : List Tok} {unreadable : Bool} {k : Nat}
    (h : subscriptsEnd (toks ++ brackets) k = false) :
    stopAfter toks unreadable brackets k = none := by
  simp [stopAfter, h]

/-- The expression for the longest prefix of `toks` that can start an
expression (`stopAfter`). -/
def stopAt (toks : List Tok) (unreadable : Bool) (brackets : List Tok) : Option Arith :=
  (List.range (toks.length + 1)).reverse.findSome? (stopAfter toks unreadable brackets)

/-- Does the text start with `++` or `--` before a name? Bash reads this as one
token also after an operand, where it is not valid. -/
def startsWithStep : List Char → Bool
  | c :: d :: rest =>
    (c = '+' || c = '-') && d = c &&
      (((rest.dropWhile Char.isWhitespace).head?.map fun x => x.isAlpha || x = '_').getD false)
  | _ => false

/-- The tokens before the first character that is not a token, whether Bash fails
as it reads that character, and the brackets after it. -/
def readableTokens (src : List Char) : List Tok × Bool × List Tok :=
  let split := (List.range src.length).reverse.findSome? fun k =>
    -- A prefix must not end inside or directly after such a token.
    if (k > 0 && startsWithStep (src.drop (k - 1))) ||
        (k > 1 && startsWithStep (src.drop (k - 2))) then none
    else (tokenizeChars (src.take k)).map fun toks =>
      (toks, !startsWithStep ((src.drop k).dropWhile Char.isWhitespace),
        (src.drop k).filterMap fun c =>
          if c = '[' then some .openBracket else if c = ']' then some (.op "]") else none)
  split.getD ([], true, [])

/-- Parse and evaluate an arithmetic expansion body in one step. After a
failure, the environment has the effects before the error, also if the error
is in the syntax (`stopAt`). -/
def evalArithText (env : Env) (src : String) : ArithResult :=
  match parseArith src with
  | some e => evalArithDefault env e
  | none =>
    let stopped := match tokenizeChars src.toList with
      | some toks => stopAt toks false []
      | none =>
        let (toks, unreadable, brackets) := readableTokens src.toList
        stopAt toks unreadable brackets
    match stopped.map (evalArithDefault env) with
    | some (.ok _ env2) | some (.err env2) => .err env2
    | none => .err env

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
