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
    match decodeAnsiC .utf8 spelling with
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

/-- A compiled pattern part for matching: a flat sequence of
single-byte tokens, or an extended pattern. The token list is
exactly the `GlobTok` sequence the other matchers use; an
extended pattern keeps its operator and its alternatives as
part sequences. -/
inductive PatPart where
  | toks (toks : List GlobTok)
  | ext (op : GlobOp) (arms : OneOrMore (List PatPart))

/-- Whether the literal `b` closes the bracket class it
follows: its last byte is `]`. -/
def bracketClosedBy (b : ByteArray) : Bool := b.toList.getLast? == some 93

/-- Compile one bracket class starting at `parts`, consuming
any continuation of the class the parser split off into
following parts: a literal that closes the class, a nested
`.bracket` still inside the class, or a run of nested
brackets sharing one closing `]`. Returns the class's single
token and the exact remaining parts, so a class the parser
already closed (`[[:alpha:]][[:digit:]]`, `[a-c][b]`) stops
before the next class instead of folding it into one token
that matches a single character, while a union inside one
bracket (`[[:alpha:][:digit:]]`) still gathers into one
token. A continuation with no closing `]` is unterminated
and rejects. The cases mirror `compilePattern` in
`StaticWord`, which carries the same boundary for the
single-character case-conversion patterns. -/
def compileBracketTok (parts : List WordPart) (ps : List WordPart) :
    Option (GlobTok × List WordPart) :=
  match ps with
  | .literal b :: .bracket inner :: .literal close :: rest =>
    if bracketStillOpen parts && !bracketClosedBy b then
      if bracketClosedBy close then
        (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner]
          ++ bracketTailParts close)).map fun tok => (tok, rest)
      else
        (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner])).map fun tok =>
          (tok, .literal close :: rest)
    else if bracketClosedBy b then
      -- The literal closes this class (`[[:alpha:]][[:digit:]]`);
      -- the next `.bracket` is a separate class.
      (bracketTok (parts ++ bracketTailParts b)).map fun tok =>
        (tok, .bracket inner :: .literal close :: rest)
    else
      (bracketTok parts).map fun tok =>
        (tok, .literal b :: .bracket inner :: .literal close :: rest)
  | .literal b :: .bracket inner :: rest =>
    if bracketStillOpen parts && !bracketClosedBy b then
      (bracketTok (parts ++ bracketMidParts b ++ [.bracket inner])).map fun tok => (tok, rest)
    else if bracketClosedBy b then
      -- The literal closes this class; the next `.bracket` is a
      -- separate class.
      (bracketTok (parts ++ bracketTailParts b)).map fun tok =>
        (tok, .bracket inner :: rest)
    else
      (bracketTok parts).map fun tok => (tok, .literal b :: .bracket inner :: rest)
  | .literal b :: rest =>
    if parts.any (fun p => match p with
        | .literal c => c.toList.getLast? == some 91 | _ => false) then
      none
    else if bracketClosedBy b then
      (bracketTok (parts ++ bracketTailParts b)).map fun tok => (tok, rest)
    else
      (bracketTok parts).map fun tok => (tok, .literal b :: rest)
  | .bracket inner :: .literal close :: rest =>
    if bracketStillOpen parts then
      if bracketClosedBy close then
        (bracketTok (parts ++ [.bracket inner] ++ bracketTailParts close)).map fun tok =>
          (tok, rest)
      else
        (bracketTok (parts ++ [.bracket inner])).map fun tok => (tok, .literal close :: rest)
    else
      (bracketTok parts).map fun tok => (tok, .bracket inner :: .literal close :: rest)
  | .bracket inner :: .bracket inner2 :: rest =>
    if bracketStillOpen parts then
      match bracketRun (.bracket inner :: .bracket inner2 :: rest) with
      | (run, .literal close :: rest') =>
        if bracketClosedBy close then
          (bracketTok (parts ++ run ++ bracketTailParts close)).map fun tok => (tok, rest')
        else none
      | _ => none
    else
      (bracketTok parts).map fun tok => (tok, .bracket inner :: .bracket inner2 :: rest)
  | .bracket inner :: rest =>
    if bracketStillOpen parts then
      (bracketTok (parts ++ [.bracket inner])).map fun tok => (tok, rest)
    else
      (bracketTok parts).map fun tok => (tok, .bracket inner :: rest)
  | ps =>
    if parts.any (fun p => match p with
        | .literal b => b.toList.head? == some 91 &&
            (b.toList.getLast? == some 58 || b.toList.getLast? == some 46)
        | _ => false) then
      none
    else
      (bracketTok parts).map fun tok => (tok, ps)

/-- Compile one `*`/`?`/bracket segment into glob tokens,
stopping before the first extglob or unclosed-extglob part,
with fuel. The segment is one of the `compilePatParts`
arms: quoted parts stay literal, unquoted parameters and
arithmetic expansions are expanded first and re-read as glob
syntax. A bracket compiles through `compileBracketTok`, so
consecutive classes stay separate tokens. -/
def compilePatSegFuel (env : Env) (expand : Bool) : Nat → List WordPart →
    Option (List GlobTok × List WordPart)
  | 0, _ => none
  | fuel + 1, [] => some ([], [])
  | fuel + 1, .extglob op arms :: rest => some ([], .extglob op arms :: rest)
  | fuel + 1, .unclosedExtglob op arms :: rest => some ([], .unclosedExtglob op arms :: rest)
  | fuel + 1, .literal b :: ps =>
    match compilePatSegFuel env expand fuel ps with
    | none => none
    | some (toks, rest) => some (b.toList.map GlobTok.lit ++ toks, rest)
  | fuel + 1, .escaped b :: ps =>
    match compilePatSegFuel env expand fuel ps with
    | none => none
    | some (toks, rest) => some (.lit b :: toks, rest)
  | fuel + 1, .continuation :: ps => compilePatSegFuel env expand fuel ps
  | fuel + 1, .singleQuoted b :: ps =>
    match compilePatSegFuel env expand fuel ps with
    | none => none
    | some (toks, rest) => some (b.toList.map GlobTok.lit ++ toks, rest)
  | fuel + 1, .ansiCQuoted spelling :: ps =>
    match decodeAnsiC .utf8 spelling with
    | .error _ => none
    | .ok b =>
      match compilePatSegFuel env expand fuel ps with
      | none => none
      | some (toks, rest) => some (b.toList.map GlobTok.lit ++ toks, rest)
  | fuel + 1, .doubleQuoted parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compilePatSegFuel env expand fuel ps with
      | none => none
      | some (toks, rest) => some (bs.map GlobTok.lit ++ toks, rest)
  | fuel + 1, .localized parts :: ps =>
    match expandParts env parts with
    | none => none
    | some bs =>
      match compilePatSegFuel env expand fuel ps with
      | none => none
      | some (toks, rest) => some (bs.map GlobTok.lit ++ toks, rest)
  | fuel + 1, .parameter (.bare p) :: ps =>
    if !expand then none else
    match expandParam env p with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks' =>
        match compilePatSegFuel env expand fuel ps with
        | none => none
        | some (toks, rest) => some (toks' ++ toks, rest)
  | fuel + 1, .parameter (.braced false p op) :: ps =>
    if !expand then none else
    match expandBraced env false p op with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks' =>
        match compilePatSegFuel env expand fuel ps with
        | none => none
        | some (toks, rest) => some (toks' ++ toks, rest)
  | fuel + 1, .arithmetic _ parts :: ps =>
    if !expand then none else
    match expandArith env parts with
    | none => none
    | some bs =>
      match compileBytes bs with
      | none => none
      | some toks' =>
        match compilePatSegFuel env expand fuel ps with
        | none => none
        | some (toks, rest) => some (toks' ++ toks, rest)
  | fuel + 1, .star :: ps =>
    match compilePatSegFuel env expand fuel ps with
    | none => none
    | some (toks, rest) => some (.all :: toks, rest)
  | fuel + 1, .question :: ps =>
    match compilePatSegFuel env expand fuel ps with
    | none => none
    | some (toks, rest) => some (.any :: toks, rest)
  | fuel + 1, .bracket parts :: ps =>
    match compileBracketTok parts ps with
    | none => none
    | some (tok, rest) =>
      match compilePatSegFuel env expand fuel rest with
      | none => none
      | some (toks, tail) => some (tok :: toks, tail)
  | fuel + 1, _ :: _ => none

/-- Compile one `*`/`?`/bracket segment into glob tokens,
stopping before the first extglob or unclosed-extglob part. -/
def compilePatSeg (env : Env) (expand : Bool) (ps : List WordPart) :
    Option (List GlobTok × List WordPart) :=
  compilePatSegFuel env expand (ps.length + 1) ps


mutual
/-- Compile a pattern word's parts into `PatPart`s, with fuel.
A bare segment becomes `.toks`; an extglob becomes `.ext` with
each alternative compiled recursively. An unclosed extglob, or
any part outside the pattern fragment, rejects with `none`. -/
def compilePatPartsFuel (env : Env) (expand : Bool) : Nat → List WordPart → Option (List PatPart)
  | 0, _ => none
  | fuel + 1, [] => some []
  | fuel + 1, .extglob op arms :: rest =>
    match compilePatPartsFuel env expand fuel rest with
    | none => none
    | some restParts =>
      match compilePatArmsFuel env expand fuel arms with
      | none => none
      | some arms' => some (.ext op arms' :: restParts)
  | fuel + 1, .unclosedExtglob _ _ :: _ => none
  | fuel + 1, p :: ps =>
    match compilePatSeg env expand (p :: ps) with
    | none => none
    | some (toks, rest) =>
      match compilePatPartsFuel env expand fuel rest with
      | none => none
      | some restParts => some (.toks toks :: restParts)
termination_by fuel => fuel

/-- Compile the alternatives of one extglob, with fuel. -/
def compilePatArmsFuel (env : Env) (expand : Bool) : Nat → OneOrMore (List WordPart) →
    Option (OneOrMore (List PatPart))
  | 0, _ => none
  | fuel + 1, arms =>
    match compilePatPartsFuel env expand fuel arms.first with
    | none => none
    | some first =>
      match arms.rest.mapM (compilePatPartsFuel env expand fuel) with
      | none => none
      | some rest => some ⟨first, rest⟩
termination_by fuel => fuel

end

/-- Compile a pattern word's parts into `PatPart`s. -/
def compilePatParts (env : Env) (ps : List WordPart) : Option (List PatPart) :=
  compilePatPartsFuel env true (64 + 64 * ps.length) ps

/-- Compile a `case` pattern: extglobs and glob tokens, but no
parameter, arithmetic or other expansions (matching the previous
`compileCasePattern` boundary). -/
def compileCasePatParts (env : Env) (ps : List WordPart) : Option (List PatPart) :=
  compilePatPartsFuel env false (64 + 64 * ps.length) ps

/-- Match a token list against a prefix of the subject, returning
every possible remaining suffix. -/
def splitToks : List GlobTok → List UInt8 → List (List UInt8)
  | [], bs => [bs]
  | .all :: ts, [] => splitToks ts []
  | _ :: _, [] => []
  | .all :: ts, b :: bs => splitToks ts (b :: bs) ++ splitToks (.all :: ts) bs
  | t :: ts, b :: bs => if tokMatches t b then splitToks ts bs else []

/-- Every split of a byte list into a prefix and a remainder,
shortest prefix first. -/
def splitPrefixes : List UInt8 → List (List UInt8 × List UInt8)
  | [] => [([], [])]
  | b :: bs => ([], b :: bs) :: (splitPrefixes bs).map fun (pre, rem) => (b :: pre, rem)

mutual
/-- The fuel-bounded prefix match of an arm against a subject:
every remainder left after the arm matches a prefix. -/
def armRemsFuel : Nat → List PatPart → List UInt8 → List (List UInt8)
  | _, [], bs => [bs]
  | 0, _ :: _, _ => []
  | fuel + 1, .toks toks :: rest, bs =>
      (splitToks toks bs).flatMap fun rem => armRemsFuel fuel rest rem
  | fuel + 1, .ext op arms :: rest, bs =>
      (extRemsFuel fuel op arms bs).flatMap fun rem => armRemsFuel fuel rest rem
termination_by fuel => fuel

/-- The fuel-bounded prefix match of an extglob against a subject:
every remainder left after the extglob matches some prefix. -/
def extRemsFuel : Nat → GlobOp → OneOrMore (List PatPart) → List UInt8 → List (List UInt8)
  | 0, _, _, _ => []
  | fuel + 1, .optional, arms, bs =>
      (armRemsFuel fuel arms.first bs) ++ [bs]
  | fuel + 1, .exactlyOne, arms, bs =>
      arms.toList.flatMap fun arm => armRemsFuel fuel arm bs
  | fuel + 1, .zeroOrMore, arms, bs =>
      bs :: (arms.toList.flatMap fun arm =>
        (armRemsFuel fuel arm bs).flatMap fun rem => extRemsFuel fuel .zeroOrMore arms rem)
  | fuel + 1, .oneOrMore, arms, bs =>
      -- One or more repetitions; an empty arm matches empty, so
      -- the group also matches the empty string.
      (arms.toList.flatMap fun arm => armRemsFuel fuel arm bs) ++
        arms.toList.flatMap fun arm =>
          (armRemsFuel fuel arm bs).flatMap fun rem =>
            extRemsFuel fuel .zeroOrMore arms rem
  | fuel + 1, .except, arms, bs =>
      (splitPrefixes bs).filterMap fun (pre, rem) =>
        if arms.toList.any fun arm => matchPartsFuel fuel arm pre then none else some rem
termination_by fuel => fuel

/-- Match a pattern against a subject with backtracking fuel.
A `.toks` part consumes a prefix via `splitToks`; an `.ext`
part consumes a prefix via `extRemsFuel`. The empty pattern
matches only the empty subject. -/
def matchPartsFuel : Nat → List PatPart → List UInt8 → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | 0, _, _ => false
  | fuel + 1, .toks toks :: rest, bs =>
      (splitToks toks bs).any fun rem => matchPartsFuel fuel rest rem
  | fuel + 1, .ext op arms :: rest, bs =>
      (extRemsFuel fuel op arms bs).any fun rem => matchPartsFuel fuel rest rem
termination_by fuel => fuel
end

 /-- A structural size for a pattern part, used only for fuel. -/
def patPartSize : Nat → PatPart → Nat
  | 0, _ => 0
  | fuel + 1, .toks toks => toks.length + 1
  | fuel + 1, .ext _ arms =>
      arms.toList.foldr (fun a acc => a.foldr (fun p acc' => patPartSize fuel p + acc') acc) 0 + 1

/-- The structural size of a pattern, used only for fuel. The
fuel is the number of parts plus a margin, so every `patPartSize`
call has fuel at least one more than the nesting depth it needs. -/
def patPartsSize : List PatPart → Nat
  | [] => 0
  | .toks toks :: ps => (toks.length + 1) + patPartsSize ps
  | .ext _ arms :: ps =>
      arms.toList.foldr (fun a acc => a.foldr (fun p acc' => patPartSize 8 p + acc') acc) 0 + 1
        + patPartsSize ps

/-- Match a compiled pattern against the whole subject, anchored
at both ends. -/
def patMatches (parts : List PatPart) (subject : List UInt8) : Bool :=
  matchPartsFuel (subject.length + patPartsSize parts + 1) parts subject

/-- Whether a `case` pattern word matches the subject. -/
def casePatMatches (env : Env) (subject : List UInt8) (w : Word) : Option Bool :=
  match compileCasePatParts env w.parts with
  | none => none
  | some parts => some (patMatches parts subject)

/-- Match the left operand of `[[ … ]]` against the right operand as
a pattern. The left operand expands as a plain static word; the
right operand compiles through `compilePatParts`, so quoting and
expansions keep their pattern meaning. -/
def matchPattern (env : Env) (lhs rhs : Word) : Option Bool :=
  match staticString? env lhs with
  | none => none
  | some subject =>
    match compilePatParts env rhs.parts with
    | none => none
    | some parts => some (patMatches parts subject.toUTF8.toList)

/-- The arithmetic value of one `[[ … ]]` numeric-comparison operand:
the expanded text evaluates with `evalArithText`, and an unparseable
or erroneous operand reads as `0`, as in Bash. -/
def arithOperand (env : Env) (w : Word) : Option (Int × Env) :=
  match staticString? env w with
  | none => none
  | some src =>
    match evalArithText env src with
    | .err env2 => some (0, env2)
    | .ok v env2 => some (v, env2)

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
