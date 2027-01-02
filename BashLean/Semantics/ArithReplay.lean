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
    | .op "[" => "]" :: stack
    | .op "?" => ":" :: stack
    | .op o => if stack.head? = some o then stack.tail else stack
    | _ => stack

/-- Parse a complete token list. -/
def parseTokens (toks : List Tok) : Option Arith :=
  match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
  | some (e, st) => if st.pos = toks.length then some e else none
  | none => none

/-- Is this an assignment operator? -/
def isAssignOp : Tok → Bool
  | .op o => o = "=" || (assignSubCtor o).isSome
  | _ => false

/-- Does Bash fail as it reads the first of these tokens? After a name, it also
reads the next token. -/
def unreadAt (toks : List Tok) (unreadable : Bool) : Bool :=
  match toks with
  | .num text :: _ => (parseNumber text).isNone
  | [.name _] | [] => unreadable
  | .name _ :: .num text :: _ => (parseNumber text).isNone
  | _ => false

/-- A prefix `++` or `--` at the end of `toks` has not run when Bash reads the
next token, so this removes it. -/
def dropPrefixStep (toks : List Tok) : List Tok :=
  match toks.reverse with
  | .name n :: .op o :: rest =>
    if o = "++" || o = "--" then (.name n :: rest).reverse else toks
  | _ => toks

/-- The expression that fails where Bash stops in `toks`. `unreadable` tells
whether a character that is not a token follows `toks`.

If an operand is missing, the failing operand takes its place. If not, the
error is the token after an operand:

* Usually Bash has finished the expression, so `,` keeps its assignment
  (`B=3 x`).
* An assignment operator fails before an outer assignment (`B=A++ =`). `**` has
  the highest precedence, so only its left operand runs.
* Bash reads one token ahead. An invalid number fails as it is read
  (`unreadAt`), which is also before a prefix `++` (`++A 08`). -/
def stopAt (toks : List Tok) (unreadable : Bool) : Option Arith :=
  (List.range (toks.length + 1)).reverse.findSome? fun k =>
    let pre := toks.take k
    let close := failingOperand ++ closeGroups pre
    let unread := unreadAt (toks.drop k) unreadable
    (parseTokens (pre ++ close)).or <|
      if unread then parseTokens (dropPrefixStep pre ++ .op "**" :: close)
      else if (toks[k]?.map isAssignOp).getD false then parseTokens (pre ++ .op "**" :: close)
      else parseTokens (pre ++ .op "," :: close)

/-- The tokens before the first character that is not a token. -/
def readableTokens (src : List Char) : List Tok :=
  ((List.range src.length).reverse.findSome? fun k => tokenizeChars (src.take k)).getD []

/-- Parse and evaluate an arithmetic expansion body in one step. After a
failure, the environment has the effects before the error, also if the error
is in the syntax (`stopAt`). -/
def evalArithText (env : Env) (src : String) : ArithResult :=
  match parseArith src with
  | some e => evalArithDefault env e
  | none =>
    let stopped := match tokenizeChars src.toList with
      | some toks => stopAt toks false
      | none => stopAt (readableTokens src.toList) true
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
