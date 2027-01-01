import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# Static word expansion

The statically determined fragment of word expansion: literals, backslash
escapes, single quotes, ANSI-C quoting, continuations, bare `$NAME` /
`${NAME}` / `${#NAME}` lookups, and the non-assigning, non-aborting
default operators `${NAME-word}`, `${NAME:-word}`, `${NAME+word}` and
`${NAME:+word}` with recursively expanded operands, and substring
`${NAME:offset[:length]}` with decimal-literal bounds, evaluated against an
`Env` (the ordered `environ` list). Every other construct — command or
process substitution, arithmetic, globs, tilde, brace expansion, pattern
removal and replacement, case conversion, the assigning defaults
`${NAME=word}` / `${NAME:=word}` and the aborting `${NAME?word}` /
`${NAME:?word}` (both change state or exit, so no pure expansion exists),
positional and special parameters, subscripts — is rejected with `none`
rather than approximated. This is the boundary at which the redirection
and pipeline layer below takes over: a redirect operand is only acted on
when its expansion is statically determined.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The name of a bare variable parameter, if it is a plain name. -/
def varName? : Parameter (List WordPart) → Option String
  | .variable name none => String.fromUTF8? name
  | _ => none

/-- Expand a statically determined parameter. Only plain named variables
occur; anything else is not statically determined. -/
def expandParam (env : Env) : Parameter (List WordPart) → Option (List UInt8)
  | .variable name none =>
    match String.fromUTF8? name with
    | some n => some (Option.getD ((Env.lookup env n).map (fun s => s.toUTF8.toList)) [])
    | none => none
  | _ => none

/-- Look up a plain named variable: `some (Env.lookup env n)` when the
parameter is a named variable with a decodable name, `none` for every
other parameter shape. -/
def lookupVar (p : Parameter (List WordPart)) (env : Env) : Option (Option String) :=
  match varName? p with
  | some n => some (Env.lookup env n)
  | none => none

/-- Parse a nonempty run of ASCII decimal digits as a natural number. -/
def digitsValueAux : List UInt8 → Nat → Option Nat
  | [], acc => some acc
  | b :: bs, acc =>
      if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then digitsValueAux bs (acc * 10 + (b.toNat - 48))
      else none

def digitsValue (bs : List UInt8) : Option Nat :=
  if bs.isEmpty then none else digitsValueAux bs 0

/-- Parse a signed decimal literal: an optional `+` or `-` followed by a
nonempty run of ASCII digits. Nothing else is a static bound. -/
def signedValue : List UInt8 → Option Int
  | 45 :: bs => (digitsValue bs).map fun n => -(n : Int)
  | 43 :: bs => (digitsValue bs).map Int.ofNat
  | bs => (digitsValue bs).map Int.ofNat

/-- Drop leading and trailing spaces from a byte list. Bash allows
whitespace around substring bounds, so bounds are trimmed before
parsing. -/
def trimSpaces (bs : List UInt8) : List UInt8 :=
  (bs.dropWhile (· == 32)).reverse.dropWhile (· == 32) |>.reverse

/-- The `v[offset:length]` substring: a negative offset counts back from
the end; one that underflows the start leaves the start past the end, so
the result is empty. An offset past the end is empty. A negative length
ends that many characters before the end; when it would end before the
start, Bash reports an error and the expansion is rejected. A length
past the end is truncated. Counting is by character, as Bash does in a
UTF-8 locale. -/
def substringOf (v : String) (offset length : Option Int) : Option (List UInt8) :=
  let n := v.length
  let start : Nat := match offset with
    | none => 0
    | some o => if o < 0 then (if (n : Int) + o < 0 then n else (n + o).toNat)
      else min n o.toNat
  let chars := v.toList.drop start
  let kept : Option (List Char) := match length with
    | none => some chars
    | some m => if m < 0 then
        if (n : Int) + m < (start : Int) then none
        else some (chars.take (n + m - start).toNat)
      else some (chars.take m.toNat)
  kept.map fun k => (String.ofList k).toUTF8.toList

mutual
/-- Is a part inside double quotes or a heredoc body expanded by the same rules
as outside? In `"${NAME-word}"`, Bash keeps single quotes in the operand, and
keeps a backslash unless it precedes `$`, `` ` ``, `"`, `\\` or `}`. The parts
do not record which quotes to keep, so such operands are rejected, even when the
operand is not selected. -/
def quotedPartOk : WordPart → Bool
  | .escaped b => "$`\"\\}".toUTF8.toList.contains b
  | .singleQuoted _ | .ansiCQuoted _ | .localized _ => false
  | .doubleQuoted parts => quotedPartsOk parts
  | .parameter (.braced _ _ (.defaulting _ _ operand)) => quotedPartsOk operand
  | .parameter (.braced _ _ (.substring offset len)) =>
      quotedPartsOk offset && quotedLenOk len
  | _ => true

def quotedLenOk : Option (List WordPart) → Bool
  | none => true
  | some parts => quotedPartsOk parts

def quotedPartsOk : List WordPart → Bool
  | [] => true
  | p :: ps => quotedPartOk p && quotedPartsOk ps
end

/-- Expand parts inside double quotes or a heredoc body. -/
def whenQuotedOk (parts : List WordPart) (bytes : Option (List UInt8)) :
    Option (List UInt8) :=
  if quotedPartsOk parts then bytes else none

mutual
/-- Weighted size of a `Parameter`. Each node contributes `2`, so a
child is strictly smaller than its parent even when it is the only child.
A `WordPart` carries an `Expansion`, which carries the fragment. -/
def sizeOfParam : Parameter (List WordPart) → Nat
  | .variable _ none => 1
  | .variable _ (some s) => match s with
      | .all _ => 1
      | .index expr => 2 + sizeOfParts expr
  | .positional _ => 1
  | .special _ => 1
termination_by x => sizeOf x

def sizeOfParts : List WordPart → Nat
  | [] => 0
  | p :: ps => sizeOfPart p + sizeOfParts ps
termination_by x => sizeOf x

def sizeOfPart : WordPart → Nat
  | .literal _ => 2
  | .escaped _ => 2
  | .continuation => 2
  | .singleQuoted _ => 2
  | .ansiCQuoted _ => 2
  | .doubleQuoted parts => 2 + sizeOfParts parts
  | .localized parts => 2 + sizeOfParts parts
  | .parameter (.bare p) => 2 + sizeOfParam p
  | .parameter (.braced _ p op) => 2 + sizeOfParam p + sizeOfParamOp op
  | _ => 2
termination_by x => sizeOf x

def sizeOfParamOp : ParamOp (List WordPart) → Nat
  | .value => 1
  | .length => 1
  | .defaulting _ _ operand => 1 + sizeOfParts operand
  | .substring offset len => 1 + sizeOfParts offset + (match len with
      | none => 0
      | some lp => sizeOfParts lp)
  | .remove _ _ pattern => 1 + sizeOfParts pattern
  | .replace _ pattern repl => 1 + sizeOfParts pattern + (match repl with
      | none => 0
      | some rp => sizeOfParts rp)
  | .changeCase _ _ pattern => 1 + (match pattern with
      | none => 0
      | some pp => sizeOfParts pp)
  | .toggleCase _ pattern => 1 + (match pattern with
      | none => 0
      | some pp => sizeOfParts pp)
  | .transform _ => 1
termination_by x => sizeOf x
end

mutual
/-- Expand one statically determined word part. Dynamic parts return
`none`. -/
def expandPart (env : Env) : WordPart → Option (List UInt8)
  | .literal b => some b.toList
  | .escaped b => some [b]
  | .continuation => some []
  | .singleQuoted b => some b.toList
  | .ansiCQuoted spelling =>
    match decodeAnsiC spelling with
    | .ok b => some b.toList
    | .error _ => none
  | .doubleQuoted parts => whenQuotedOk parts (expandParts env parts)
  | .localized parts => whenQuotedOk parts (expandParts env parts)
  | .parameter (.bare p) => expandParam env p
  | .parameter (.braced indirect p op) => expandBraced env indirect p op
  | _ => none
termination_by x => sizeOf x

/-- Expand a sequence of statically determined word parts, in order. -/
def expandParts (env : Env) : List WordPart → Option (List UInt8)
  | [] => some []
  | p :: ps =>
    match expandPart env p with
    | none => none
    | some v =>
      match expandParts env ps with
      | none => none
      | some rest => some (v ++ rest)
termination_by x => sizeOf x

/-- Expand a defaulting parameter `${NAME…word}`. Without a colon, only an
unset variable triggers the default or suppresses the alternate; with a
colon, an empty value triggers or suppresses as well. The operand is
expanded recursively and only when it is selected, so an unselected
operand containing dynamic parts does not reject the word. The assigning
operators `=` / `:=` mutate the environment and the error operators `?` /
`:?` abort the shell, so neither has a pure expansion and both return
`none`. -/
def expandDefaulting (env : Env) (p : Parameter (List WordPart))
    (op : DefaultOp) (testNull : Bool) :
    List WordPart → Option (List UInt8)
  | _ => match lookupVar p env with
    | none => none
    | some val =>
      match op with
      | .useDefault =>
        match val with
        | some v => if testNull && v.isEmpty then expandParts env ‹List WordPart›
                    else some v.toUTF8.toList
        | none => expandParts env ‹List WordPart›
      | .useAlternate =>
        match val with
        | some v => if testNull && v.isEmpty then some []
                    else expandParts env ‹List WordPart›
        | none => some []
      | .assignDefault | .errorIfUnset => none
termination_by operand => sizeOf operand + 1

/-- Evaluate a statically determined signed decimal bound. The operand must
expand to a decimal literal; arithmetic expressions, nested expansions that
do not yield digits, and empty operands are not statically determined. -/
def signedIntOfParts (env : Env) : List WordPart → Option Int
  | parts => match expandParts env parts with
    | none => none
    | some bytes => match String.fromUTF8? (List.toByteArray bytes) with
      | none => none
      | some _ => signedValue (trimSpaces bytes)
termination_by x => sizeOf x + 1

/-- Expand a substring parameter `${NAME:offset[:length]}`. An unset
variable behaves as the empty string. -/
def expandSubstring (env : Env) (p : Parameter (List WordPart))
    (offset : List WordPart) : Option (List WordPart) → Option (List UInt8)
  | _ => match varName? p with
    | none => none
    | some n =>
        match signedIntOfParts env offset with
        | none => none
        | some o =>
            let v := Option.getD (Env.lookup env n) ""
            match ‹Option (List WordPart)› with
            | none => substringOf v (some o) none
            | some lp => match signedIntOfParts env lp with
              | none => none
              | some m => substringOf v (some o) (some m)
termination_by length => sizeOf offset + sizeOf length + 2

/-- Expand a statically determined braced parameter: the plain value form
`${NAME}`, the length form `${#NAME}`, the non-assigning, non-aborting
default forms handled by `expandDefaulting`, and the substring form
handled by `expandSubstring`. -/
def expandBraced (env : Env) (indirect : Bool) (p : Parameter (List WordPart)) :
    ParamOp (List WordPart) → Option (List UInt8)
  | _ => if indirect then none else
      match ‹ParamOp (List WordPart)› with
      | .value => expandParam env p
      | .length =>
        match varName? p with
        | some n => some ((toString (Option.getD ((Env.lookup env n).map String.length) 0)).toUTF8.toList)
        | none => none
      | .defaulting op testNull operand => expandDefaulting env p op testNull operand
      | .substring offset length => expandSubstring env p offset length
      | _ => none
termination_by op => sizeOf op + 2
end

/-- Expand a statically determined word to bytes, or `none` when any part
is dynamic. Quote removal is exact: quotes are consumed by the case
analysis, backslash escapes keep the escaped byte, and `literal` payloads
are already post-parse. -/
def staticWord? (env : Env) (w : Word) : Option (List UInt8) :=
  expandParts env w.parts

/-- The same expansion decoded as a UTF-8 string, or `none` when the word
is dynamic or its expansion is not valid UTF-8. -/
def staticString? (env : Env) (w : Word) : Option String :=
  (staticWord? env w).bind fun bytes => String.fromUTF8? (List.toByteArray bytes)

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toUTF8 (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

theorem fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n :=
  fromUTF8?_toUTF8 n

theorem expandParts_nil (env : Env) : expandParts env [] = some [] := by
  simp only [expandParts]

theorem expandParts_cons {env : Env} {p : WordPart} {rest : List WordPart}
    {v : List UInt8} {r : List UInt8}
    (hp : expandPart env p = some v) (hr : expandParts env rest = some r) :
    expandParts env (p :: rest) = some (v ++ r) := by
  simp only [expandParts, hp, hr]

theorem staticWord?_cons {env : Env} {p : WordPart} {rest : List WordPart}
    {v : List UInt8} {r : List UInt8}
    (hp : expandPart env p = some v) (hr : expandParts env rest = some r) :
    staticWord? env ⟨⟨0, 0⟩, p :: rest⟩ = some (v ++ r) := by
  simp only [staticWord?, expandParts_cons hp hr]

theorem staticWord?_nil (env : Env) :
    staticWord? env ⟨⟨0, 0⟩, []⟩ = some [] := by
  simp only [staticWord?, expandParts_nil]

/-- An unquoted literal expands to its own bytes, including when the
literal is the only part of the word. -/
theorem staticWord?_literal (env : Env) (b : ByteArray) :
    staticWord? env ⟨⟨0, 0⟩, [.literal b]⟩ = some b.toList := by
  simp [staticWord?, expandParts, expandPart]

/-- An unset variable takes the default operand, colon or not. -/
theorem expandDefaulting_useDefault_unset {env : Env} {n : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = none) :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault testNull operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- With a colon, an empty value takes the default operand. -/
theorem expandDefaulting_useDefault_null_colon {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault true operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- Without a colon, an empty value is kept. -/
theorem expandDefaulting_useDefault_null_plain {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault false operand =
      some [] := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set, nonempty value is kept, colon or not. -/
theorem expandDefaulting_useDefault_set {env : Env} {n : String} {v : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = some v) (hv : v ≠ "") :
    expandDefaulting env (.variable n.toUTF8 none) .useDefault testNull operand =
      some v.toUTF8.toList := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h, hv]

/-- An unset variable suppresses the alternate, colon or not. -/
theorem expandDefaulting_useAlternate_unset {env : Env} {n : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = none) :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate testNull operand =
      some [] := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- With a colon, an empty value suppresses the alternate. -/
theorem expandDefaulting_useAlternate_null_colon {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate true operand =
      some [] := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- Without a colon, an empty value still selects the alternate. -/
theorem expandDefaulting_useAlternate_null_plain {env : Env} {n : String}
    {operand : List WordPart} (h : Env.lookup env n = some "") :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate false operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A set, nonempty value selects the alternate operand, colon or not. -/
theorem expandDefaulting_useAlternate_set {env : Env} {n : String} {v : String}
    {testNull : Bool} {operand : List WordPart}
    (h : Env.lookup env n = some v) (hv : v ≠ "") :
    expandDefaulting env (.variable n.toUTF8 none) .useAlternate testNull operand =
      expandParts env operand := by
  simp [expandDefaulting, lookupVar, varName?, fromUTF8?_toByteArray, h, hv]

/-- The assigning defaults mutate the environment, so they have no pure
expansion. -/
theorem expandDefaulting_assign_none (env : Env) (p : Parameter (List WordPart))
    (testNull : Bool) (operand : List WordPart) :
    expandDefaulting env p .assignDefault testNull operand = none := by
  cases h : lookupVar p env <;> simp [expandDefaulting, h]

/-- The error operators abort the shell, so they have no pure expansion. -/
theorem expandDefaulting_error_none (env : Env) (p : Parameter (List WordPart))
    (testNull : Bool) (operand : List WordPart) :
    expandDefaulting env p .errorIfUnset testNull operand = none := by
  cases h : lookupVar p env <;> simp [expandDefaulting, h]

/-- Top level: an unset variable takes the `${V:-word}` default. -/
theorem staticWord?_useDefault_unset (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = none) :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useDefault true operand))]⟩ =
      expandParts env operand := by
  simp only [staticWord?, expandParts, expandPart, expandBraced,
    expandDefaulting_useDefault_unset h]
  cases expandParts env operand <;> simp

/-- Top level: a set, nonempty variable selects the `${V:+word}` alternate. -/
theorem staticWord?_useAlternate_set (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = some "x") :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useAlternate true operand))]⟩ =
      expandParts env operand := by
  simp only [staticWord?, expandParts, expandPart, expandBraced,
    expandDefaulting_useAlternate_set h (by decide)]
  cases expandParts env operand <;> simp

/-- A single ASCII digit parses to itself. -/
theorem digitsValue_single (b : UInt8) (h : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    digitsValue [b] = some (b.toNat - 48) := by
  simp only [digitsValue, List.isEmpty_cons]
  unfold digitsValueAux
  rw [if_pos h]
  simp [digitsValueAux]

theorem signedValue_single (b : UInt8) (h : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    signedValue [b] = some ((b.toNat - 48 : Nat) : Int) := by
  have hb : b ≠ 45 := by intro e; rw [e] at h; simp at h
  have hc : b ≠ 43 := by intro e; rw [e] at h; simp at h
  simp only [signedValue]
  split
  · rename_i bs e; simp at e; exact absurd e.1 hb
  · rename_i bs e; simp at e; exact absurd e.1 hc
  · simp [digitsValue_single b h]

theorem signedValue_neg_single (b : UInt8) (h : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    signedValue (45 :: [b]) = some (-((b.toNat - 48 : Nat) : Int)) := by
  simp only [signedValue]
  rw [digitsValue_single b h]
  rfl

/-- A substring starting at `0` with no length is the whole string. -/
theorem substringOf_zero_none (v : String) :
    substringOf v (some 0) none = some v.toUTF8.toList := by
  simp only [substringOf]
  simp

/-- An offset at or past the end with no length is empty. -/
theorem substringOf_beyond_none (v : String) {o : Int} (h : v.length ≤ o.toNat) :
    substringOf v (some o) none = some [] := by
  simp only [substringOf]
  by_cases ho : o < 0
  · have h0 : o.toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [h0] at h
    have hn : v.length = 0 := Nat.eq_zero_of_le_zero h
    rw [if_pos ho, hn]
    rw [if_pos (show ((0 : Nat) : Int) + o < 0 by omega)]
    have htl : v.toList = [] := by
      cases htl : v.toList with
      | nil => rfl
      | cons c cs =>
        have hlen : v.length = cs.length + 1 := by
          have h2 : v.toList.length = cs.length + 1 := by rw [htl]; rfl
          exact h2
        omega
    rw [List.drop_zero, htl]
    simp
  · rw [if_neg ho]
    have hmin : min v.length o.toNat = v.length := by omega
    rw [hmin]
    simp [List.drop_eq_nil_of_le (Nat.le_refl v.length)]

/-- A negative offset counts back from the end, clamping at the start. -/
theorem substringOf_negative_offset (v : String) {k : Nat} (hk : k ≤ v.length) (hk0 : 0 < k) :
    substringOf v (some (-(k : Int))) none = substringOf v (some (v.length - k : Int)) none := by
  have h1 : (-(k : Int)) < 0 := by omega
  simp only [substringOf]
  rw [if_pos h1]
  have h3 : ¬ ((v.length : Int) - (k : Int) < 0) := by omega
  rw [if_neg h3]
  have hge : ¬ ((v.length : Int) + -(k : Int) < 0) := by omega
  rw [if_neg hge]
  have h4 : min v.length ((v.length : Int) - (k : Int)).toNat = ((v.length : Int) + -(k : Int)).toNat := by
    have e1 : ((v.length : Int) - (k : Int)).toNat = v.length - k := by
      rw [← Int.ofNat_sub hk, Int.toNat_natCast]
    have e2 : ((v.length : Int) + -(k : Int)).toNat = v.length - k := by
      rw [show (v.length : Int) + -(k : Int) = (v.length : Int) - (k : Int) by omega]
      exact e1
    rw [e1, e2]
    omega
  rw [h4]

/-- A negative length ends that many characters before the end. When it
would end before the start, Bash reports an error and the expansion is
rejected (`none`); otherwise it equals the nonnegative length
`v.length - o - k`. -/
theorem substringOf_negative_length (v : String) {o k : Nat} (h : 0 < k)
    (ho : o ≤ v.length) (hk2 : o + k ≤ v.length) :
    substringOf v (some (o : Int)) (some (-(k : Int))) =
      substringOf v (some (o : Int)) (some ((v.length - o - k : Nat) : Int)) := by
  simp only [substringOf]
  have ho' : ¬ ((o : Int) < 0) := by omega
  rw [if_neg ho']
  have hmin : min v.length (o : Int).toNat = o := by
    rw [Int.toNat_natCast]; omega
  rw [hmin]
  have hk' : (-(k : Int)) < 0 := by omega
  rw [if_pos hk']
  have hok : ¬ ((v.length : Int) + (-(k : Int)) < (o : Int)) := by omega
  rw [if_neg hok]
  have hnonneg : ¬ (((v.length - o - k : Nat) : Int) < 0) := by omega
  rw [if_neg hnonneg]
  congr 1
  have hcast : ((v.length : Int) + (-(k : Int)) - ((o : Nat) : Int)).toNat = v.length - o - k := by
    have h2 : ((v.length - o - k : Nat) : Int) = (v.length : Int) - (o : Int) - (k : Int) := by
      have e1 : ((v.length - o : Nat) : Int) = (v.length : Int) - (o : Int) := Int.ofNat_sub (by omega)
      have e2 : ((v.length - o - k : Nat) : Int) = ((v.length - o : Nat) : Int) - (k : Int) :=
        Int.ofNat_sub (by omega)
      rw [e2, e1]
    have h3 : ((v.length : Int) + (-(k : Int)) - ((o : Nat) : Int)) = ((v.length - o - k : Nat) : Int) := by
      rw [h2]; omega
    rw [h3]
    exact Int.toNat_natCast _
  rw [hcast]
  simp [Int.toNat_natCast]
