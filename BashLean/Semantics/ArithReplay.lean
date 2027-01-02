import BashLean.Semantics.Arithmetic

namespace BashLean.Semantics

open BashLean.OS

/-!
# Syntax-error replay for arithmetic expressions

Bash evaluates an arithmetic expression while it reads it, so a
syntax error after a complete comma segment keeps that segment's
assignments, while the segment the error interrupts does not
run, except for effects inside complete parenthesized forms
within it. These helpers replay the committed prefix of an
unparseable token list to reach the environment Bash leaves
behind; `evalArithText` in `Arithmetic` uses them on a parse
failure.
-/

/-- Tokens after position `pos`, as an `Option`: `some` when a token
remains, `none` at end of input. -/
def nextTok (toks : List Tok) (pos : Nat) : Option Tok :=
  match toks.drop pos with
  | [] => none
  | t :: _ => some t

/-- Whether an operator token is binary at the level where it
appears after a complete segment. A binary operator after a
complete comma segment means the segment is incomplete (its right
operand is missing), so the segment's uncommitted assignment
never runs, while a comma, a closing delimiter or end of input
commits it. -/
def isBinaryOp (o : String) : Bool :=
  o ∈ ["+", "-", "*", "/", "%", "**", "<<", ">>", "<", "<=", ">", ">=",
    "==", "!=", "&", "^", "|", "&&", "||"]

/-- The first comma-level segment of `toks`, together with the
remaining tokens. The segment is committed only when it is
followed by a comma or by end of input: a binary operator,
a stray `?` or `:`, or any other leftover means the segment is
incomplete (for example `B=5 +` or `1 + (B=5) *`), so its
top-level assignment never runs, although complete
parenthesized groups inside it still do. A closing delimiter
only commits an enclosing parse, not the top level, where
it is a leftover. -/
def firstSegment (toks : List Tok) : Option (Arith × List Tok) :=
  match parseAssign (32 * toks.length + 32) { toks := toks, pos := 0 } with
  | none => none
  | some (e, st) =>
    match nextTok toks st.pos with
    | none => some (e, [])
    | some (.op ",") => some (e, toks.drop (st.pos + 1))
    | some (.op o) => if isBinaryOp o then none else none
    | _ => none

/-- Evaluate a token list as one complete expression, or `none`
when it does not consume every token or evaluation errors. -/
def evalFull (env : Env) (toks : List Tok) : Option (Int × Env) :=
  match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
  | some (e, st) =>
    if st.pos = toks.length then
      match evalArithDefault env e with
      | .ok v env2 => some (v, env2)
      | .err _ => none
    else none
  | none => none

/-- Split `toks` at the first top-level `&&`, `||` or `?` (depth
zero in parentheses and brackets), returning the operator and
the token lists before and after it. -/
def depth0Op : List Tok → Option (String × List Tok × List Tok)
  | [] => none
  | t :: rest =>
    match t with
    | .op "(" | .op "[" => depth0OpAux 1 [t] rest
    | _ => depth0OpAux 0 [t] rest
where
  depth0OpAux : Nat → List Tok → List Tok → Option (String × List Tok × List Tok)
    | _, [], _ => none
    | d, acc, [] => none
    | d, acc, t :: more =>
      match t with
      | .op "(" | .op "[" => depth0OpAux (d + 1) (acc ++ [t]) more
      | .op ")" | .op "]" => depth0OpAux (d - 1) (acc ++ [t]) more
      | .op o => if d = 0 && (o = "&&" || o = "||" || o = "?") then
          some (o, acc, more) else depth0OpAux d (acc ++ [t]) more
      | _ => depth0OpAux d (acc ++ [t]) more

/-- Split a ternary tail at the first `:` at depth zero in both
parentheses and nested `?`, returning the then- and else-parts. -/
def splitTernary : List Tok → Option (List Tok × List Tok)
  | [] => none
  | t :: rest => splitTernaryAux 0 0 [t] rest
where
  splitTernaryAux : Nat → Nat → List Tok → List Tok → Option (List Tok × List Tok)
    | _, _, [], _ => none
    | _, _, _, [] => none
    | d, q, acc, t :: more =>
      match t with
      | .op "(" | .op "[" => splitTernaryAux (d + 1) q (acc ++ [t]) more
      | .op ")" | .op "]" => splitTernaryAux (d - 1) q (acc ++ [t]) more
      | .op "?" => splitTernaryAux d (q + 1) (acc ++ [t]) more
      | .op ":" => if d = 0 && q = 0 then some (acc, more) else splitTernaryAux d (q - 1) (acc ++ [t]) more
      | _ => splitTernaryAux d q (acc ++ [t]) more


/-- The first complete parenthesized group in `toks`, skipping any
prefix tokens, together with the tokens after the group. -/
def firstGroupIn : List Tok → Option (List Tok × List Tok)
  | [] => none
  | .op "(" :: rest =>
    let rec go : Nat → List Tok → List Tok → Option (List Tok × List Tok)
      | _, [], _ => none
      | 0, _ :: _, _ => none
      | d, .op "(" :: more, acc => go (d + 1) more (acc ++ [.op "("])
      | d, .op ")" :: more, acc =>
        if d = 1 then some (acc ++ [.op ")"], more) else go (d - 1) more (acc ++ [.op ")"])
      | d, t :: more, acc => go d more (acc ++ [t])
    go 1 rest [.op "("]
  | _ :: rest => firstGroupIn rest

mutual

/-- Replay the complete comma segments of an unparseable source,
in source order, to reach the environment Bash leaves behind.
Bash evaluates while it reads, so a syntax error after a
complete segment keeps that segment's assignments; the segment
the error interrupts does not run, except for effects inside
complete parenthesized forms within it. Each committed segment
runs with `evalArithDefault`, stopping at the first segment
that errors. -/
def replaySegments : Nat → Env → List Tok → Env
  | 0, env, _ => env
  | fuel + 1, env, toks =>
    match gateReplay fuel env toks with
    | some env2 => env2
    | none =>
      match firstSegment toks with
      | some (e, rest) =>
        match evalArithDefault env e with
        | .ok _ env2 => replaySegments fuel env2 rest
        | .err env2 => env2
      | none =>
        -- No committed segment: replay the first complete
        -- parenthesized group in the incomplete segment, if any,
        -- then continue with what follows it. A group whose
        -- interior is itself complete runs as one expression;
        -- otherwise the interior is replayed recursively.
        match firstGroupIn toks with
        | some (grp, rest) =>
          match firstSegment (grp.drop 1 |>.dropLast) with
          | some (e, innerRest) =>
            match evalArithDefault env e with
            | .ok _ env2 =>
              if innerRest.isEmpty then replaySegments fuel env2 rest else env2
            | .err env2 => env2
          | none => replaySegments fuel (replaySegments fuel env (grp.drop 1 |>.dropLast)) rest
        | none => env

/-- Whether a ternary branch is a complete expression
(committing its effects when evaluated). -/
def branchComplete (toks : List Tok) : Bool :=
  match firstSegment toks with
  | some (_, rest) => rest.isEmpty
  | none => false

/-- Replay a ternary branch: `some` when it is a complete
expression (committing its effects), `none` when it is
incomplete, leaving the environment uncommitted. -/
def replayBranch : Nat → Env → List Tok → Option Env
  | 0, _, _ => none
  | fuel + 1, env, toks =>
    match firstSegment toks with
    | some (e, rest) =>
      if rest.isEmpty then
        match evalArithDefault env e with
        | .ok _ env2 => some env2
        | .err env2 => some env2
      else none
    | none => none

/-- Replay only the complete parenthesized groups of a token
list, leaving bare assignments uncommitted. -/
def groupOnly : Nat → Env → List Tok → Env
  | 0, env, _ => env
  | fuel + 1, env, toks =>
    match firstGroupIn toks with
    | some (grp, rest) =>
      match firstSegment (grp.drop 1 |>.dropLast) with
      | some (e, innerRest) =>
        match evalArithDefault env e with
        | .ok _ env2 =>
          if innerRest.isEmpty then groupOnly fuel env2 rest else env2
        | .err env2 => env2
      | none => groupOnly fuel (groupOnly fuel env (grp.drop 1 |>.dropLast)) rest
    | none => env

/-- A deciding short-circuit prefix of an unparseable source:
`0 && …`, `1 || …` and a ternary whose condition decides which
branch is read. When the left side evaluates to a deciding
value, Bash never reads the rest, so only the taken branch (if
any) is replayed. Returns `none` when no deciding prefix
applies, leaving the group replay below. -/
def gateReplay : Nat → Env → List Tok → Option Env
  | 0, _, _ => none
  | fuel + 1, env, toks =>
    match depth0Op toks with
    | none => none
    | some ("&&", lhs, _) =>
      match evalFull env lhs with
      | some (v, env2) => if v = 0 then some env2 else none
      | none => none
    | some ("||", lhs, _) =>
      match evalFull env lhs with
      | some (v, env2) => if v ≠ 0 then some env2 else none
      | none => none
    | some ("?", lhs, rest) =>
      match evalFull env lhs with
      | some (v, env2) =>
        match splitTernary rest with
        | some (thenT, elseT) =>
          if v ≠ 0 then
            if branchComplete thenT && branchComplete elseT then
              match replayBranch fuel env2 thenT with
              | some env3 => some env3
              | none => some (groupOnly fuel env2 thenT)
            else if branchComplete thenT then
              -- The taken branch is complete but the other is
              -- not: the taken branch commits, the condition
              -- only through its complete groups.
              match replayBranch fuel (groupOnly fuel env lhs) thenT with
              | some env3 => some env3
              | none => some (groupOnly fuel env lhs)
            else
              some (groupOnly fuel (groupOnly fuel env lhs) thenT)
          else
            if branchComplete thenT && branchComplete elseT then
              match replayBranch fuel env2 elseT with
              | some env3 => some env3
              | none => some (groupOnly fuel env2 elseT)
            else if branchComplete elseT then
              match replayBranch fuel (groupOnly fuel env lhs) elseT with
              | some env3 => some env3
              | none => some (groupOnly fuel env lhs)
            else
              some (groupOnly fuel (groupOnly fuel env lhs) elseT)
        | none => none
      | none => none
    | some _ => none

end

/-- Parse and evaluate an arithmetic expansion body in one step.
Unparseable source is `err` with the environment reached by
replaying its complete comma segments (see `replaySegments`);
other failures carry the environment reached at the failure. -/
def evalArithText (env : Env) (src : String) : ArithResult :=
  match parseArith src with
  | some e => evalArithDefault env e
  | none =>
    match tokenizeChars src.toList with
    | none => .err env
    | some toks => .err (replaySegments (32 * toks.length + 32) env toks)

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
