import BashLean.Semantics.StaticWord
import BashLean.Semantics.Arithmetic
import BashLean.OS.Env
import BashLean.Syntax.Ast
import BashLean.Parser.AnsiC

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-! # Generic `[[ … ]]` conditional patterns and numeric comparisons

The pattern and numeric comparison layer of `[[ … ]]`, shared by
the control-flow evaluator: pattern comparisons compile the right
operand through `compileCondPattern` (quoting and expansions keep
their pattern meaning, unquoted arithmetic expansions are expanded
first and re-read as glob syntax), and numeric comparisons evaluate
both operands as arithmetic with `evalArithText` (unset and
non-numeric values read as `0`). -/

/-- Fuel-bounded backtracking glob match of a compiled pattern
against the whole subject, anchored at both ends. `.all` tries
every split of the subject, shortest first: first the rest of
the pattern on the whole subject, then `.all` again on the
subject with one byte consumed. Every other token consumes
exactly one byte via `tokMatches`. Every recursive call uses
one less fuel, so the definition is structural on `fuel`; fuel
above `toks.length + subject.length` is enough (the theorems
in `ControlFlowProofs` use `subject.length + toks.length + 1`). -/
def globMatchFuel : Nat → List GlobTok → List UInt8 → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | 0, _, _ => false
  | fuel + 1, .all :: ts, [] => globMatchFuel fuel ts []
  | fuel + 1, _ :: _, [] => false
  | fuel + 1, .all :: ts, b :: bs =>
      globMatchFuel fuel ts (b :: bs) || globMatchFuel fuel (.all :: ts) bs
  | fuel + 1, t :: ts, b :: bs =>
      tokMatches t b && globMatchFuel fuel ts bs

/-- Whether a compiled pattern matches the whole subject byte
string, anchored at both ends. -/
def casePatternMatches (toks : List GlobTok) (subject : List UInt8) : Bool :=
  globMatchFuel (toks.length + subject.length + 1) toks subject

/-- Compile a `[[ … ]]` right operand as a pattern: `compilePattern`
plus unquoted arithmetic expansions. Bash expands an arithmetic
expansion first and re-reads its bytes as glob syntax, exactly as
for an unquoted parameter, so its bytes go through `compileBytes`.
Command and process substitutions stay rejected: this layer has no
executor to produce their bytes. The bracket cases mirror
`compilePattern`, since a class can span several parts. -/
def compileCondPattern (env : Env) : List WordPart → Option (List GlobTok)
  | [] => some []
  | .literal b :: ps =>
    match compileCondPattern env ps with
    | none => none
    | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .escaped b :: ps =>
    match compileCondPattern env ps with
    | none => none
    | some rest => some (.lit b :: rest)
  | .continuation :: ps => compileCondPattern env ps
  | .singleQuoted b :: ps =>
    match compileCondPattern env ps with
    | none => none
    | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .ansiCQuoted spelling :: ps =>
    match decodeAnsiC spelling with
    | .error _ => none
    | .ok b =>
      match compileCondPattern env ps with
      | none => none
      | some rest => some (b.toList.map GlobTok.lit ++ rest)
  | .doubleQuoted parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compileCondPattern env ps with
      | none => none
      | some rest => some (bs.map GlobTok.lit ++ rest)
  | .localized parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compileCondPattern env ps with
      | none => none
      | some rest => some (bs.map GlobTok.lit ++ rest)
  | .parameter (.bare p) :: ps =>
    match expandParam env p with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks =>
        match compileCondPattern env ps with
        | none => none
        | some rest => some (toks ++ rest)
  | .parameter (.braced false p op) :: ps =>
    match expandBraced env false p op with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks =>
        match compileCondPattern env ps with
        | none => none
        | some rest => some (toks ++ rest)
  | .arithmetic _ parts :: ps =>
    match expandArith env parts with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks =>
        match compileCondPattern env ps with
        | none => none
        | some rest => some (toks ++ rest)
  | .star :: ps =>
    match compileCondPattern env ps with
    | none => none
    | some rest => some (.all :: rest)
  | .question :: ps =>
    match compileCondPattern env ps with
    | none => none
    | some rest => some (.any :: rest)
  | .bracket parts :: .literal b :: .bracket inner :: .literal close :: rest =>
    if close.toList.getLast? == some 93 then
      match compileCondPattern env rest with
      | none => none
      | some restToks =>
        (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner]
          ++ bracketTailParts close)).map (· :: restToks)
    else
      match compileCondPattern env (.literal close :: rest) with
      | none => none
      | some restToks =>
        (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner])).map (· :: restToks)
  | .bracket parts :: .literal b :: .bracket inner :: rest =>
    match compileCondPattern env rest with
    | none => none
    | some restToks =>
      (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner])).map (· :: restToks)
  | .bracket parts :: .literal b :: rest =>
    if b.toList.getLast? == some 93 then
      match compileCondPattern env rest with
      | none => none
      | some restToks => (bracketTok (parts ++ bracketTailParts b)).map (· :: restToks)
    else
      match compileCondPattern env (.literal b :: rest) with
      | none => none
      | some restToks => (bracketTok parts).map (· :: restToks)
  | .bracket parts :: .bracket inner :: rest =>
    match compileCondPattern env rest with
    | none => none
    | some restToks => (bracketTok (parts ++ [.bracket inner])).map (· :: restToks)
  | .bracket parts :: ps =>
    match compileCondPattern env ps with
    | none => none
    | some rest => (bracketTok parts).map (· :: rest)
  | _ :: _ => none
termination_by ps => (sizeOf ps, 0)

/-- Match the left operand of `[[ … ]]` against the right operand as
a pattern. The left operand expands as a plain static word; the
right operand compiles through `compileCondPattern`, so quoting and
expansions keep their pattern meaning. -/
def matchPattern (env : Env) (lhs rhs : Word) : Option Bool :=
  match staticString? env lhs with
  | none => none
  | some subject =>
    match compileCondPattern env rhs.parts with
    | none => none
    | some toks => some (casePatternMatches toks subject.toUTF8.toList)
/-- The arithmetic value of one `[[ … ]]` numeric-comparison operand:
the expanded text evaluates with `evalArithText`, and an unparseable
or erroneous operand reads as `0`, as in Bash. -/
def arithOperand (env : Env) (w : Word) : Option (Int × Env) :=
  match staticString? env w with
  | none => none
  | some src =>
    match evalArithText env src with
    | none => some (0, env)
    | some v => some v

/-- The numeric comparison of two `[[ … ]]` operands, evaluated as
arithmetic. Operand evaluation threads its environment into the
right-hand operand, but only the Boolean result is returned, so a
`[[ … ]]` test never changes the environment. -/
def matchArith (env : Env) (op : BinaryTest) (lhs rhs : Word) : Option Bool :=
  match arithOperand env lhs with
  | none => none
  | some (a, env') =>
    match arithOperand env' rhs with
    | none => none
    | some (b, _) =>
      some (match op with
        | .eq => a == b
        | .ne => a != b
        | .lt => a < b
        | .le => a ≤ b
        | .gt => a > b
        | .ge => a ≥ b
        | _ => false)

end BashLean.Semantics
