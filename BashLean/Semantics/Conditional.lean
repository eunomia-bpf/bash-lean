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
string, anchored at both ends. Bytewise: every non-`*` token
consumes exactly one byte. -/
def casePatternMatches (toks : List GlobTok) (subject : List UInt8) : Bool :=
  globMatchFuel (toks.length + subject.length + 1) toks subject

/-- Split the head of a byte list into one strict UTF-8
character and the rest. The leading byte fixes the length;
continuation bytes must each be `128..191`, and the decoded
value must be at least the minimum for its length, below
`0x110000`, and not a surrogate. -/
def utf8Split (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match bs with
  | [] => none
  | b :: bs' =>
    if b.toNat < 128 then some ([b], bs')
    else if b.toNat < 194 then none
    else if b.toNat < 224 then
      match bs' with
      | c :: rest => if utf8Cont c && utf8Value2 b c ≥ 128 then some ([b, c], rest) else none
      | [] => none
    else if b.toNat < 240 then
      match bs' with
      | c :: d :: rest =>
        if utf8Cont c && utf8Cont d && utf8Value3 b c d ≥ 2048 then
          some ([b, c, d], rest) else none
      | _ => none
    else if b.toNat < 245 then
      match bs' with
      | c :: d :: e :: rest =>
        if utf8Cont c && utf8Cont d && utf8Cont e &&
            65536 ≤ utf8Value4 b c d e && utf8Value4 b c d e < 1114112 &&
            !(55296 ≤ utf8Value4 b c d e && utf8Value4 b c d e ≤ 57343) then
          some ([b, c, d, e], rest) else none
      | _ => none
    else none
where
  utf8Cont (c : UInt8) : Bool := 128 ≤ c.toNat && c.toNat ≤ 191
  utf8Value2 (b c : UInt8) : Nat := (b.toNat - 192) * 64 + (c.toNat - 128)
  utf8Value3 (b c d : UInt8) : Nat :=
    (b.toNat - 224) * 4096 + (c.toNat - 128) * 64 + (d.toNat - 128)
  utf8Value4 (b c d e : UInt8) : Nat :=
    (b.toNat - 240) * 262144 + (c.toNat - 128) * 4096 + (d.toNat - 128) * 64 + (e.toNat - 128)

/-- Decode a byte list into UTF-8 characters, with fuel: one unit
per character. `none` when any character is malformed. -/
def utf8CharsFuel : Nat → List UInt8 → Option (List (List UInt8))
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, bs =>
    match utf8Split bs with
    | none => none
    | some (char, rest) =>
      match utf8CharsFuel fuel rest with
      | none => none
      | some chars => some (char :: chars)

/-- Decode a byte list into UTF-8 characters, or `none` when any
character is malformed. -/
def utf8Chars (bs : List UInt8) : Option (List (List UInt8)) :=
  utf8CharsFuel (bs.length + 1) bs

/-- Whether every byte of a character matches some item of a
bracket class. Bracket classes are compiled bytewise, so a
multi-byte character matches a class when each of its bytes is
in the class, as in the bytewise matcher. -/
def bracketContainsChar (items : List BracketItem) (char : List UInt8) : Bool :=
  char.all (fun b => bracketContains items b)

/-- Whether a compiled pattern token matches one whole UTF-8
character, given as its byte list. `?` matches any single
character, a literal matches the identical bytes, and a bracket
class matches when every byte of the character is in the class,
with the negation applied to that whole-character decision. -/
def tokMatchesChar (tok : GlobTok) (char : List UInt8) : Bool :=
  match tok with
  | .lit b => char == [b]
  | .any => true
  | .all => true
  | .bracket negated items =>
    if items.contains BracketItem.invalid then false
    else
      let m := bracketContainsChar items char
      if negated then !m else m

/-- Fuel-bounded backtracking glob match of a compiled pattern
against a byte list, anchored at both ends, with mixed units:
literals consume one byte, `*` consumes any byte run, and `?`
and bracket classes consume one whole UTF-8 character. -/
def globMatchUTF8Fuel : Nat → List GlobTok → List UInt8 → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | 0, _, _ => false
  | fuel + 1, .all :: ts, [] => globMatchUTF8Fuel fuel ts []
  | fuel + 1, _ :: _, [] => false
  | fuel + 1, .all :: ts, b :: bs =>
      globMatchUTF8Fuel fuel ts (b :: bs) || globMatchUTF8Fuel fuel (.all :: ts) bs
  | fuel + 1, .lit b :: ts, c :: cs =>
      (b == c) && globMatchUTF8Fuel fuel ts cs
  | fuel + 1, (t : GlobTok) :: ts, bs =>
      match utf8Split bs with
      | none => false
      | some (char, rest) =>
        tokMatchesChar t char && globMatchUTF8Fuel fuel ts rest

/-- A well-formed two-byte sequence splits as one character. -/
theorem utf8Split_two_byte (b c : UInt8) (hb : 194 ≤ b.toNat ∧ b.toNat ≤ 223)
    (hc : 128 ≤ c.toNat ∧ c.toNat ≤ 191) :
    utf8Split [b, c] = some ([b, c], []) := by
  have h1 : ¬ b.toNat < 128 := by omega
  have h2 : ¬ b.toNat < 194 := by omega
  have h3 : b.toNat < 224 := by omega
  have hc' : utf8Split.utf8Cont c = true := by
    unfold utf8Split.utf8Cont
    simp [hc.1, hc.2]
  have hval : utf8Split.utf8Value2 b c ≥ 128 := by
    unfold utf8Split.utf8Value2; omega
  by_cases hA : b.toNat < 128
  · omega
  by_cases hB : b.toNat < 194
  · omega
  by_cases hC : b.toNat < 224
  · unfold utf8Split
    simp [hA, hB, hC, hc', hval]
  · omega

/-- The subject `é` (bytes `[195, 169]`) decodes as one
character. -/
theorem utf8Chars_e_acute :
    utf8Chars [195, 169] = some [[195, 169]] := rfl

/-- `*` matches every byte run, given enough fuel. -/
theorem globMatchUTF8Fuel_all {fuel : Nat} (bs : List UInt8)
    (hf : bs.length < fuel) :
    globMatchUTF8Fuel fuel [.all] bs = true := by
  induction bs generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases fuel with
          | zero => rfl
          | succ fuel' => rfl
  | cons b bs ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          show globMatchUTF8Fuel fuel [] (b :: bs) ||
              globMatchUTF8Fuel fuel [.all] bs = true
          rw [ih (by simp at hf ⊢; omega)]
          simp

theorem utf8Split_ascii (b : UInt8) (h : b.toNat < 128) (bs : List UInt8) :
    utf8Split (b :: bs) = some ([b], bs) := ite_eq_left h

/-- A truncated two-byte sequence does not decode. -/
theorem utf8Chars_truncated : utf8Chars [195] = none := by rfl

/-- An overlong two-byte sequence does not decode. -/
theorem utf8Chars_overlong : utf8Chars [192, 128] = none := by rfl

/-- `?` matches the whole two-byte character `é`. -/
theorem tokMatchesChar_any_e_acute : tokMatchesChar .any [195, 169] = true := rfl

/-- `?` matches any single character, ASCII or not. -/
theorem tokMatchesChar_any (char : List UInt8) : tokMatchesChar .any char = true := rfl

/-- Two `?` tokens do not match one two-byte character. -/
theorem globMatchUTF8Fuel_any_any_e_acute :
    globMatchUTF8Fuel 4 [.any, .any] [195, 169] = false := by
  rfl

/-- One `?` token matches one two-byte character. -/
theorem globMatchUTF8Fuel_any_e_acute :
    globMatchUTF8Fuel 4 [.any] [195, 169] = true := by
  rfl

/-- `*` matches any byte run, including a two-byte character. -/
theorem globMatchUTF8Fuel_all_e_acute :
    globMatchUTF8Fuel 4 [.all] [195, 169] = true := by
  rfl

/-- `*` followed by `?` matches a two-byte character. -/
theorem globMatchUTF8Fuel_all_any_e_acute :
    globMatchUTF8Fuel 4 [.all, .any] [195, 169] = true := by
  rfl

/-- `?` followed by `*` matches a two-byte character. -/
theorem globMatchUTF8Fuel_any_all_e_acute :
    globMatchUTF8Fuel 4 [.any, .all] [195, 169] = true := by
  rfl

/-- Literals consume bytes: the two bytes of `é` match the
literal pattern `é`. -/
theorem globMatchUTF8Fuel_lits_e_acute :
    globMatchUTF8Fuel 4 [.lit 195, .lit 169] [195, 169] = true := by
  rfl

/-- A literal `?` pattern after one ASCII byte matches the
two-byte character `é`. -/
theorem globMatchUTF8Fuel_any_lits_e_acute :
    globMatchUTF8Fuel 4 [.any, .lit 195, .lit 169] [97, 195, 169] = true := by
  rfl

/-- A literal byte does not match a multi-byte character. -/
theorem tokMatchesChar_lit_e_acute :
    tokMatchesChar (.lit 195) [195, 169] = false := rfl

/-- Whether a compiled pattern matches the whole subject, with
`?` and bracket classes consuming one UTF-8 character and
literals matching byte for byte. A subject whose bytes are not
valid UTF-8 fails closed with `none`, since its character
boundaries are not determined. -/
def casePatternMatchesUTF8 (toks : List GlobTok) (subject : List UInt8) :
    Option Bool :=
  match utf8Chars subject with
  | none => none
  | some chars => some (globMatchUTF8Fuel (toks.length + subject.length + 1) toks subject)

/-- Whether a compiled pattern matches a subject under the
locale-independent unit: `?` and bracket classes consume one
UTF-8 character, literals match byte for byte. Subjects that
are ASCII match exactly as the bytewise matcher does; a
non-ASCII subject with valid UTF-8 uses the character matcher,
and an invalid one fails closed. The bytewise matcher remains
for patterns and subjects already known to be ASCII. -/
def casePatternMatchesAny (toks : List GlobTok) (subject : List UInt8) :
    Option Bool :=
  if subject.all (· < 128) then some (casePatternMatches toks subject)
  else casePatternMatchesUTF8 toks subject

theorem casePatternMatchesUTF8_any_e_acute :
    casePatternMatchesUTF8 [.any] [195, 169] = some true := by
  unfold casePatternMatchesUTF8
  rw [utf8Chars_e_acute]
  rfl

theorem casePatternMatchesUTF8_any_any_e_acute :
    casePatternMatchesUTF8 [.any, .any] [195, 169] = some false := by
  unfold casePatternMatchesUTF8
  rw [utf8Chars_e_acute]
  rfl

theorem casePatternMatchesUTF8_all_e_acute :
    casePatternMatchesUTF8 [.all] [195, 169] = some true := by
  unfold casePatternMatchesUTF8
  rw [utf8Chars_e_acute]
  rfl

theorem casePatternMatchesUTF8_invalid :
    casePatternMatchesUTF8 [.any] [195] = none := by
  unfold casePatternMatchesUTF8
  rw [utf8Chars_truncated]

theorem casePatternMatchesAny_any_e_acute :
    casePatternMatchesAny [.any] [195, 169] = some true := by
  unfold casePatternMatchesAny casePatternMatchesUTF8
  rw [utf8Chars_e_acute]
  rfl

theorem casePatternMatchesAny_any_any_e_acute :
    casePatternMatchesAny [.any, .any] [195, 169] = some false := by
  unfold casePatternMatchesAny casePatternMatchesUTF8
  rw [utf8Chars_e_acute]
  rfl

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
    | some toks => (casePatternMatchesAny toks subject.toUTF8.toList)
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
