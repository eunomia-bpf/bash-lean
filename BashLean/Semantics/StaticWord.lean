import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# Static word expansion

The statically determined fragment of word expansion: literals, backslash
escapes, single quotes, ANSI-C quoting, continuations, bare `$NAME` /
`${NAME}` / `${#NAME}` lookups, the non-assigning, non-aborting
default operators `${NAME-word}`, `${NAME:-word}`, `${NAME+word}` and
`${NAME:+word}` with recursively expanded operands, and the transforms
`${NAME@U}`, `${NAME@L}`, `${NAME@u}` and `${NAME@Q}` on plain named
variables, evaluated against an `Env` (the ordered `environ` list).
Every other construct — command or process substitution, arithmetic,
globs, tilde, brace expansion, pattern removal and replacement, case
conversion, the assigning defaults `${NAME=word}` / `${NAME:=word}`
and the aborting `${NAME?word}` / `${NAME:?word}` (both change state
or exit, so no pure expansion exists), the other transforms
(`${NAME@E}`, `${NAME@P}`, `${NAME@A}`, `${NAME@a}`, `${NAME@K}`,
`${NAME@k}`), positional and special parameters, subscripts — is
rejected with `none`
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

mutual
/-- The nonempty pieces of an operand after Bash removes its double quotes. -/
def unquotedPieces : WordPart → List WordPart
  | .doubleQuoted parts => unquotedPiecesList parts
  | .continuation => []
  | .literal b => if b.isEmpty then [] else [.literal b]
  | p => [p]

def unquotedPiecesList : List WordPart → List WordPart
  | [] => []
  | p :: ps => unquotedPieces p ++ unquotedPiecesList ps
end

/-- Does removing double quotes join a `$` or a variable name with the text
after it? In `"${NAME-"$X"b}"`, Bash expands `$Xb`. -/
def joinsExpansion : List WordPart → Bool
  | .parameter (.bare (.variable name index)) :: .literal b :: ps =>
    b.toList.head?.any (fun c => c == 95 || (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) ||
      (97 ≤ c && c ≤ 122)) || joinsExpansion (.literal b :: ps)
  | .literal b :: p :: ps => b.toList.getLast? == some 36 || joinsExpansion (p :: ps)
  | _ :: ps => joinsExpansion ps
  | [] => false

mutual
/-- Is a part inside double quotes or a heredoc body expanded by the same rules
as outside? In `"${NAME-word}"`, Bash keeps single quotes in the operand, and
keeps a backslash unless it precedes `$`, `` ` ``, `"`, `\\` or `}`. The parts
do not record which quotes to keep, so such operands are rejected, even when the
operand is not selected. Tildes are not expanded there. -/
def quotedPartOk : WordPart → Bool
  | .escaped b => "$`\"\\}".toUTF8.toList.contains b
  | .singleQuoted _ | .ansiCQuoted _ | .localized _ | .tilde _ => false
  | .doubleQuoted parts => quotedPartsOk parts
  | .parameter (.braced _ _ (.defaulting _ _ operand)) =>
    quotedPartsOk operand && !joinsExpansion (unquotedPiecesList operand)
  | _ => true

def quotedPartsOk : List WordPart → Bool
  | [] => true
  | p :: ps => quotedPartOk p && quotedPartsOk ps
end

/-- Expand parts inside double quotes or a heredoc body. -/
def whenQuotedOk (parts : List WordPart) (bytes : Option (List UInt8)) :
    Option (List UInt8) :=
  if quotedPartsOk parts then bytes else none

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

/-- Expand a defaulting parameter `${NAME…word}`. Without a colon, only an
unset variable triggers the default or suppresses the alternate; with a
colon, an empty value triggers or suppresses as well. The operand is
expanded recursively and only when it is selected, so an unselected
operand containing dynamic parts does not reject the word. The assigning
operators `=` / `:=` mutate the environment and the error operators `?` /
`:?` abort the shell, so neither has a pure expansion and both return
`none`. -/
def expandDefaulting (env : Env) (p : Parameter (List WordPart))
    (op : DefaultOp) (testNull : Bool) (operand : List WordPart) :
    Option (List UInt8) :=
  match lookupVar p env with
  | none => none
  | some val =>
    match op with
    | .useDefault =>
      match val with
      | some v => if testNull && v.isEmpty then expandParts env operand
                  else some v.toUTF8.toList
      | none => expandParts env operand
    | .useAlternate =>
      match val with
      | some v => if testNull && v.isEmpty then some []
                  else expandParts env operand
      | none => some []
    | .assignDefault | .errorIfUnset => none

/-- Uppercase one character: ASCII `a`-`z` and the Latin-1 letters
`à`-`þ` except `÷`, shifted by 32. `Char.toUpper` is ASCII-only, so the
map is stated on `Char.toNat` explicitly. -/
def upperChar (c : Char) : Char :=
  let n := c.toNat
  if (97 ≤ n ∧ n ≤ 122) ∨ ((224 ≤ n ∧ n ≤ 254) ∧ n ≠ 247) then
    Char.ofNat (n - 32) else c

/-- Lowercase one character: ASCII `A`-`Z` and the Latin-1 letters
`À`-`Þ` except `×`, shifted by 32. -/
def lowerChar (c : Char) : Char :=
  let n := c.toNat
  if (65 ≤ n ∧ n ≤ 90) ∨ ((192 ≤ n ∧ n ≤ 222) ∧ n ≠ 215) then
    Char.ofNat (n + 32) else c

/-- Uppercase every character of a string. -/
def upperString (s : String) : String := String.ofList (s.toList.map upperChar)

/-- Lowercase every character of a string. -/
def lowerString (s : String) : String := String.ofList (s.toList.map lowerChar)

/-- Uppercase only the first character of a string. -/
def upperFirstString (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (upperChar c :: cs)

/-- The three-digit octal digits of a byte value, most significant first. -/
def octDigit (d : Nat) : UInt8 := (48 + d).toUInt8

def octal3 (n : Nat) : List UInt8 := [octDigit (n / 64), octDigit ((n / 8) % 8), octDigit (n % 8)]

/-- Escape one byte inside a `$'…'` ANSI-C string: the named escapes
Bash prints, `\'` and `\\`, and a three-digit octal escape for every
other non-printable byte. Printable bytes pass through. -/
def quoteByteAnsi (b : UInt8) : List UInt8 :=
  match b with
  | 7 => [92, 97] | 8 => [92, 98] | 9 => [92, 116] | 10 => [92, 110]
  | 11 => [92, 118] | 12 => [92, 102] | 13 => [92, 114] | 27 => [92, 69]
  | 39 => [92, 39] | 92 => [92, 92]
  | _ => if 32 ≤ b && b ≤ 126 then [b] else 92 :: octal3 b.toNat

/-- Is a byte printable ASCII? -/
def isPrintableByte (b : UInt8) : Bool := 32 ≤ b && b ≤ 126

/-- Single-quoted form: every embedded quote becomes `'\''`, other bytes
pass through unchanged. -/
def plainQuoted (bytes : List UInt8) : List UInt8 :=
  39 :: bytes.flatMap (fun b => if b = 39 then [39, 92, 39, 39] else [b]) ++ [39]

/-- `$'…'` form with each byte escaped by `quoteByteAnsi`. -/
def ansiQuoted (bytes : List UInt8) : List UInt8 :=
  [36, 39] ++ bytes.flatMap quoteByteAnsi ++ [39]

/-- Re-quote a value byte-wise as GNU Bash 5.2 does for `${NAME@Q}`:
a single-quoted string when every byte is printable ASCII, otherwise a
`$'…'` ANSI-C string. -/
def quoteBytes (bytes : List UInt8) : List UInt8 :=
  if bytes.all isPrintableByte then plainQuoted bytes else ansiQuoted bytes

/-- Expand a transform `${NAME@…}`. Only plain named variables are
statically determined, with an unset variable treated as empty. `@U`,
`@L` and `@u` map characters; `@Q` re-quotes the value's UTF-8 bytes.
The other transforms depend on the shell's prompt, quoting and
word-splitting state, so they return `none`. An unset variable expands
to empty for every transform, matching Bash, where only a set-but-empty
value quotes as `''` under `@Q`. -/
def expandTransform (env : Env) (p : Parameter (List WordPart)) (t : Transform) :
    Option (List UInt8) :=
  match varName? p with
  | none => none
  | some n =>
    match Env.lookup env n with
    | none => some []
    | some v =>
      match t with
      | .upper => some (upperString v).toUTF8.toList
      | .lower => some (lowerString v).toUTF8.toList
      | .upperFirst => some (upperFirstString v).toUTF8.toList
      | .quoted => some (quoteBytes v.toUTF8.toList)
      | _ => none

/-- Expand a statically determined braced parameter: the plain value form
`${NAME}`, the length form `${#NAME}`, and the non-assigning, non-aborting
default forms handled by `expandDefaulting`. -/
def expandBraced (env : Env) (indirect : Bool) (p : Parameter (List WordPart))
    (op : ParamOp (List WordPart)) : Option (List UInt8) :=
  if indirect then none
  else match op with
    | .value => expandParam env p
    | .length =>
      match varName? p with
      | some n => some ((toString (Option.getD ((Env.lookup env n).map String.length) 0)).toUTF8.toList)
      | none => none
    | .defaulting op testNull operand => expandDefaulting env p op testNull operand
    | .transform t => expandTransform env p t
    | _ => none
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

/-- The case maps leave non-letters unchanged. -/
theorem upperChar_nonLetter (c : Char) (h : ¬ ((97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨
    ((224 ≤ c.toNat ∧ c.toNat ≤ 254) ∧ c.toNat ≠ 247))) : upperChar c = c := by
  unfold upperChar; simp [h]

theorem lowerChar_nonLetter (c : Char) (h : ¬ ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨
    ((192 ≤ c.toNat ∧ c.toNat ≤ 222) ∧ c.toNat ≠ 215))) : lowerChar c = c := by
  unfold lowerChar; simp [h]

/-- ASCII and Latin-1 letters map by 32; the two Latin-1 non-letters in
the ranges (`÷` and `×`) do not. -/
theorem upperChar_ascii (c : Char) (h : 97 ≤ c.toNat ∧ c.toNat ≤ 122) :
    upperChar c = Char.ofNat (c.toNat - 32) := by
  unfold upperChar; simp [h]

theorem upperChar_latin1 (c : Char) (h : 224 ≤ c.toNat ∧ c.toNat ≤ 254 ∧ c.toNat ≠ 247) :
    upperChar c = Char.ofNat (c.toNat - 32) := by
  unfold upperChar; simp [h]

theorem lowerChar_ascii (c : Char) (h : 65 ≤ c.toNat ∧ c.toNat ≤ 90) :
    lowerChar c = Char.ofNat (c.toNat + 32) := by
  unfold lowerChar; simp [h]

theorem lowerChar_latin1 (c : Char) (h : 192 ≤ c.toNat ∧ c.toNat ≤ 222 ∧ c.toNat ≠ 215) :
    lowerChar c = Char.ofNat (c.toNat + 32) := by
  unfold lowerChar; simp [h]

theorem upperChar_division : upperChar '÷' = '÷' := by decide
theorem lowerChar_times : lowerChar '×' = '×' := by decide
theorem upperChar_ascii_example : upperChar 'a' = 'A' := by decide
theorem lowerChar_ascii_example : lowerChar 'Z' = 'z' := by decide
theorem upperChar_latin1_example : upperChar 'é' = 'É' := by decide
theorem lowerChar_latin1_example : lowerChar 'É' = 'é' := by decide

/-- `@U` and `@L` map every character; `@u` only the first. -/
theorem upperString_example : upperString "hello World" = "HELLO WORLD" := by decide
theorem lowerString_example : lowerString "MiXeD 123 !" = "mixed 123 !" := by decide
theorem upperString_latin1_example : upperString "é" = "É" := by decide
theorem upperFirstString_example : upperFirstString "hello World" = "Hello World" := by decide
theorem upperFirstString_rest : upperFirstString "aBC d" = "ABC d" := by decide
theorem upperFirstString_empty : upperFirstString "" = "" := by decide
theorem upperFirstString_nonLetter : upperFirstString "1ab" = "1ab" := by decide

/-- The quoter pins printable, embedded-quote, control-byte and
high-byte cases byte for byte. -/
theorem quoteBytes_empty : quoteBytes [] = [39, 39] := by decide
theorem quoteBytes_plain : quoteBytes [97, 98, 99] = [39, 97, 98, 99, 39] := by decide
theorem quoteBytes_embedded_quote :
    quoteBytes [97, 39, 98] = [39, 97, 39, 92, 39, 39, 98, 39] := by decide
theorem quoteBytes_backslash_plain : quoteBytes [97, 92, 98] = [39, 97, 92, 98, 39] := by decide
theorem quoteBytes_newline : quoteBytes [97, 10, 98] = [36, 39, 97, 92, 110, 98, 39] := by decide
theorem quoteBytes_control : quoteBytes [97, 1, 98] = [36, 39, 97, 92, 48, 48, 49, 98, 39] := by decide
theorem quoteBytes_escape : quoteBytes [97, 27, 98] = [36, 39, 97, 92, 69, 98, 39] := by decide
theorem quoteBytes_del : quoteBytes [97, 127, 98] = [36, 39, 97, 92, 49, 55, 55, 98, 39] := by decide
theorem quoteBytes_high : quoteBytes [195, 169] =
    [36, 39, 92, 51, 48, 51, 92, 50, 53, 49, 39] := by decide

/-- Top level: a set, nonempty variable selects the `${V:+word}` alternate. -/
theorem staticWord?_useAlternate_set (env : Env) (operand : List WordPart)
    (h : Env.lookup env "V" = some "x") :
    staticWord? env ⟨⟨0, 0⟩, [.parameter (.braced false
      (.variable "V".toUTF8 none) (.defaulting .useAlternate true operand))]⟩ =
      expandParts env operand := by
  simp only [staticWord?, expandParts, expandPart, expandBraced,
    expandDefaulting_useAlternate_set h (by decide)]
  cases expandParts env operand <;> simp

end BashLean.Semantics
