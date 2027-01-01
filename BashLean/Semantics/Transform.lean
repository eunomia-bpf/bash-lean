import BashLean.Parser.Parser
import BashLean.OS.Env
import BashLean.Semantics.CaseConversion

/-!
# Parameter transforms: `${NAME@...}`

The statically determined fragment of the `${NAME@OP}` transforms: the
case maps `${NAME@U}`, `${NAME@L}` and `${NAME@u}` reuse the bytewise
maps of `BashLean.Semantics.CaseConversion`, gated by its ASCII
`caseSupported` check; `${NAME@E}` is the identity; `${NAME@Q}` is
shell quoting; and `${NAME@A}` is `name=` followed by the `@Q` quoting
of the value, for plain named variables only. An unset variable
expands to empty under every transform.

Quoting follows GNU Bash 5.2. A value of printable ASCII bytes
(`0x20` through `0x7e`) is wrapped in single quotes, with each single
quote written as `'\''`. Any other byte forces ANSI-C quoting
`$'…'`: the named escapes `\a` `\b` `\E` `\f` `\n` `\r` `\t` `\v` and
`\\` and `\'`, three-digit octal for every other byte, and every other
byte as itself. How Bash treats bytes outside ASCII depends on the
locale, which `Env` does not determine, so the quoting gate admits
only ASCII values, as `caseSupported` does.

The prompt transform `${NAME@P}` needs runtime state, the attribute
flags `${NAME@a}` need array metadata, and the array/word forms
`${NAME@K}` / `${NAME@k}` need splitting, so all four stay rejected
with `none` rather than approximated. Subscripted, positional and
special parameters are likewise rejected: `@Q` on a subscripted
variable is a byte string with no name to quote, and `@A` has no
meaning there.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The name of a bare variable parameter, if it is a plain name. -/
def varName? : Parameter (List WordPart) → Option String
  | .variable name none => String.fromUTF8? name
  | _ => none

/-- Look up a plain named variable: `some (Env.lookup env n)` when the
parameter is a named variable with a decodable name, `none` for every
other parameter shape. -/
def lookupVar (p : Parameter (List WordPart)) (env : Env) : Option (Option String) :=
  match varName? p with
  | some n => some (Env.lookup env n)
  | none => none

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toUTF8 (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

theorem fromUTF8?_toByteArray (n : String) :
    String.fromUTF8? n.toByteArray = some n :=
  fromUTF8?_toUTF8 n

/-- The `'\''` written for one single quote inside single quotes. -/
def quoteSingle : List UInt8 := [39, 92, 39, 39]

/-- Quote one printable ASCII byte inside single quotes, as Bash's
`${NAME@Q}` does: a single quote becomes `'\''`, every other byte
stays itself. -/
def quoteSingleByte (b : UInt8) : List UInt8 :=
  if b == 39 then quoteSingle else [b]

/-- Quote a printable ASCII value in single quotes, as Bash's
`${NAME@Q}` does. -/
def quoteSingleQuoted (v : List UInt8) : List UInt8 :=
  39 :: v.flatMap quoteSingleByte ++ [39]

/-- The named escape for a byte inside `$'…'`, or `none` when the
byte takes octal or stays literal. The backslash and the single
quote escape themselves; ESC takes `\E`, as Bash writes it. -/
def ansiEscape? : UInt8 → Option (List UInt8)
  | 7 => some [92, 97]
  | 8 => some [92, 98]
  | 9 => some [92, 116]
  | 10 => some [92, 110]
  | 11 => some [92, 118]
  | 12 => some [92, 102]
  | 13 => some [92, 114]
  | 27 => some [92, 69]
  | 39 => some [92, 39]
  | 92 => some [92, 92]
  | _ => none

/-- The three octal digits of a byte, most significant first. -/
def octalDigits (b : UInt8) : List UInt8 :=
  [48 + (b.toNat / 64).toUInt8, 48 + ((b.toNat / 8) % 8).toUInt8,
   48 + (b.toNat % 8).toUInt8]

/-- Write one byte inside `$'…'`: a named escape when one exists, a
three-digit octal escape for a control or DEL byte, and the byte
itself otherwise. -/
def quoteAnsiByte (b : UInt8) : List UInt8 :=
  match ansiEscape? b with
  | some esc => esc
  | none => if b.toNat < 32 || b.toNat == 127 then 92 :: octalDigits b else [b]

/-- Quote a value in ANSI-C form, as Bash's `${NAME@Q}` does when
the value holds a byte outside printable ASCII. -/
def quoteAnsiC (v : List UInt8) : List UInt8 :=
  [36, 39] ++ v.flatMap quoteAnsiByte ++ [39]

/-- Whether every byte is printable ASCII (`0x20` through `0x7e`). -/
def printableAscii (v : List UInt8) : Bool :=
  v.all fun b => 32 ≤ b.toNat && b.toNat ≤ 126

/-- Whether a value may be quoted as Bash quotes it: every byte is
ASCII. Bytes outside ASCII are locale-dependent, so they reject the
word, as `caseSupported` rejects them for case conversion. -/
def quoteSupported (v : List UInt8) : Bool :=
  v.all (· < 128)

/-- Shell-quote a value as Bash's `${NAME@Q}` does: single quotes for
printable ASCII, `$'…'` otherwise. -/
def shellQuote (v : List UInt8) : List UInt8 :=
  if printableAscii v then quoteSingleQuoted v else quoteAnsiC v

/-- The case transforms, gated on ASCII values. -/
def expandTransformCase (env : Env) (p : Parameter (List WordPart)) (upper all : Bool) :
    Option (List UInt8) :=
  match lookupVar p env with
  | none => none
  | some val =>
    match val with
    | none => some []
    | some v => if caseSupported none v.toUTF8.toList
                then some (applyCase upper all none v.toUTF8.toList) else none

/-- `${NAME@E}`: the value itself. -/
def expandTransformValue (env : Env) (p : Parameter (List WordPart)) :
    Option (List UInt8) :=
  match lookupVar p env with
  | none => none
  | some val =>
    match val with
    | none => some []
    | some v => some v.toUTF8.toList

/-- `${NAME@Q}`: the value shell-quoted, gated on ASCII values. -/
def expandTransformQuoted (env : Env) (p : Parameter (List WordPart)) :
    Option (List UInt8) :=
  match lookupVar p env with
  | none => none
  | some val =>
    match val with
    | none => some []
    | some v => if quoteSupported v.toUTF8.toList
                then some (shellQuote v.toUTF8.toList) else none

/-- `${NAME@A}`: `name=` plus the `${NAME@Q}` quoting of the value. -/
def expandTransformAssignment (env : Env) (p : Parameter (List WordPart)) :
    Option (List UInt8) :=
  match lookupVar p env with
  | none => none
  | some val =>
    match val with
    | none => some []
    | some v =>
      match varName? p with
      | none => none
      | some n => if quoteSupported v.toUTF8.toList
                  then some (n.toUTF8.toList ++ [61] ++ shellQuote v.toUTF8.toList)
                  else none

/-- Expand `${NAME@OP}` for a named variable. The case maps use
`applyCase` with no pattern, all characters except the first-character
`@u`; `${NAME@E}` keeps the value; `${NAME@Q}` shell-quotes it;
`${NAME@A}` prefixes the variable's name to its `@Q` quoting. The
prompt, attribute and array/word transforms have no static expansion. -/
def expandTransform : Env → Parameter (List WordPart) → Transform →
    Option (List UInt8)
  | env, p, .upper => expandTransformCase env p true true
  | env, p, .lower => expandTransformCase env p false true
  | env, p, .upperFirst => expandTransformCase env p true false
  | env, p, .escaped => expandTransformValue env p
  | env, p, .quoted => expandTransformQuoted env p
  | env, p, .assignment => expandTransformAssignment env p
  | _, _, _ => none

/-- An unset variable expands to empty under every statically
determined transform. -/
theorem expandTransform_unset {env : Env} {n : String}
    {op : Transform} (h : Env.lookup env n = none)
    (hop : op = .upper ∨ op = .lower ∨ op = .upperFirst ∨ op = .escaped ∨
      op = .quoted ∨ op = .assignment) :
    expandTransform env (.variable n.toUTF8 none) op = some [] := by
  cases op with
  | upper | lower | upperFirst =>
      simp [expandTransform, expandTransformCase, lookupVar, varName?,
        fromUTF8?_toByteArray, h]
  | escaped =>
      simp [expandTransform, expandTransformValue, lookupVar, varName?,
        fromUTF8?_toByteArray, h]
  | quoted =>
      simp [expandTransform, expandTransformQuoted, lookupVar, varName?,
        fromUTF8?_toByteArray, h]
  | assignment =>
      simp [expandTransform, expandTransformAssignment, lookupVar, varName?,
        fromUTF8?_toByteArray, h]
  | promptString | attributes | quotedPairs | splitPairs =>
      simp_all

/-- A set variable expands to itself under `${NAME@E}`. -/
theorem expandTransform_escaped {env : Env} {n : String} {v : String}
    (h : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .escaped = some v.toUTF8.toList := by
  simp [expandTransform, expandTransformValue, lookupVar, varName?,
    fromUTF8?_toByteArray, h]

/-- A set, ASCII variable expands to its case conversion under
`${NAME@U}` and `${NAME@L}`. -/
theorem expandTransform_caseAll {env : Env} {n : String} {v : String}
    {upper : Bool} (h : Env.lookup env n = some v)
    (hsup : caseSupported none v.toUTF8.toList = true) :
    expandTransform env (.variable n.toUTF8 none) (if upper then .upper else .lower) =
      some (applyCase upper true none v.toUTF8.toList) := by
  have hsup' : caseSupported none v.toByteArray.toList = true := hsup
  cases upper <;> simp [expandTransform, expandTransformCase, lookupVar, varName?,
    fromUTF8?_toByteArray, h, hsup']

/-- A set, ASCII variable expands to its first-character conversion
under `${NAME@u}`. -/
theorem expandTransform_upperFirst {env : Env} {n : String} {v : String}
    (h : Env.lookup env n = some v)
    (hsup : caseSupported none v.toUTF8.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .upperFirst =
      some (applyCase true false none v.toUTF8.toList) := by
  have hsup' : caseSupported none v.toByteArray.toList = true := hsup
  simp [expandTransform, expandTransformCase, lookupVar, varName?,
    fromUTF8?_toByteArray, h, hsup']

/-- A set, ASCII variable expands to its shell quoting under
`${NAME@Q}`. -/
theorem expandTransform_quoted {env : Env} {n : String} {v : String}
    (h : Env.lookup env n = some v)
    (hsup : quoteSupported v.toUTF8.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .quoted =
      some (shellQuote v.toUTF8.toList) := by
  have hn : String.fromUTF8? n.toUTF8 = some n := fromUTF8?_toUTF8 n
  simp only [expandTransform, expandTransformQuoted, lookupVar, varName?, hn, h, ite_eq_left hsup]

/-- A set, ASCII variable expands to `name=` plus its shell quoting
under `${NAME@A}`. -/
theorem expandTransform_assignment {env : Env} {n : String} {v : String}
    (h : Env.lookup env n = some v)
    (hsup : quoteSupported v.toUTF8.toList = true) :
    expandTransform env (.variable n.toUTF8 none) .assignment =
      some (n.toUTF8.toList ++ [61] ++ shellQuote v.toUTF8.toList) := by
  have hn : String.fromUTF8? n.toUTF8 = some n := fromUTF8?_toUTF8 n
  simp only [expandTransform, expandTransformAssignment, lookupVar, varName?, hn, h, ite_eq_left hsup]

/-- The prompt, attribute and array/word transforms have no static
expansion. -/
theorem expandTransform_rejected (env : Env) (p : Parameter (List WordPart))
    (op : Transform) :
    op = .promptString ∨ op = .attributes ∨ op = .quotedPairs ∨ op = .splitPairs →
    expandTransform env p op = none := by
  intro h
  cases op <;> simp_all [expandTransform]

/-- A subscripted parameter has no static transform expansion. -/
theorem expandTransform_subscript_none (env : Env) (name : ByteArray)
    (sub : Subscript (List WordPart)) (op : Transform) :
    expandTransform env (.variable name (some sub)) op = none := by
  cases op <;>
    simp [expandTransform, expandTransformCase, expandTransformValue,
      expandTransformQuoted, expandTransformAssignment, lookupVar, varName?]

/-- A printable ASCII value is single-quoted. -/
theorem shellQuote_printable (v : List UInt8) (h : printableAscii v = true) :
    shellQuote v = quoteSingleQuoted v := by
  simp [shellQuote, h]

/-- A value with a byte outside printable ASCII is ANSI-C quoted. -/
theorem shellQuote_ansi (v : List UInt8) (h : printableAscii v = false) :
    shellQuote v = quoteAnsiC v := by
  simp [shellQuote, h]

/-- A value with no single quote is quoted by wrapping it. -/
theorem quoteSingleQuoted_noQuote (v : List UInt8) (h : !v.contains 39) :
    quoteSingleQuoted v = 39 :: v ++ [39] := by
  unfold quoteSingleQuoted
  congr 1
  induction v with
  | nil => rfl
  | cons b bs ih =>
    have hb : b ≠ 39 := by
      intro e; subst e; simp at h
    have hbs : (!bs.contains 39) = true := by
      simp only [List.contains_cons] at h
      rw [show (39 == b) = false from by simp [Ne.symm hb]] at h
      simpa using h
    have hbe : quoteSingleByte b = [b] := by simp [quoteSingleByte, hb]
    rw [List.flatMap_cons, hbe, List.cons_append, List.nil_append]
    have htail := ih hbs
    exact congrArg (List.cons 39) (congrArg (List.cons b) (by simpa using htail))

/-- The natural number behind a `toUInt8` of a value below 256. -/
theorem toNat_ofNat_toUInt8 (m : Nat) (hm : m < 256) :
    (m.toUInt8).toNat = m := by
  have h : (m.toUInt8).toNat = m % 256 := rfl
  rwa [Nat.mod_eq_of_lt hm] at h

/-- Adding an `OfNat` byte to a `toUInt8` stays below 256 in both
parts. -/
theorem toNat_add_ofNat_toUInt8 (m : Nat) (hm : m < 256) (hsum : 48 + m < 256) :
    (48 + m.toUInt8).toNat = 48 + m := by
  rw [UInt8.toNat_add, UInt8.toNat_ofNat, toNat_ofNat_toUInt8 m hm,
    Nat.mod_eq_of_lt (show 48 < 256 by decide), Nat.mod_eq_of_lt hsum]

/-- The octal digits of a byte read back as the byte. -/
theorem octalDigits_value (b : UInt8) :
    (octalDigits b).foldl (fun acc d => acc * 8 + (d.toNat - 48 : Nat)) 0 = b.toNat := by
  unfold octalDigits
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have e1 : (48 + (b.toNat / 64).toUInt8).toNat = 48 + b.toNat / 64 :=
    toNat_add_ofNat_toUInt8 _ (by omega) (by omega)
  have e2 : (48 + ((b.toNat / 8) % 8).toUInt8).toNat = 48 + (b.toNat / 8) % 8 :=
    toNat_add_ofNat_toUInt8 _ (by have := Nat.mod_lt (b.toNat / 8) (show 0 < 8 by decide); omega)
      (by have := Nat.mod_lt (b.toNat / 8) (show 0 < 8 by decide); omega)
  have e3 : (48 + (b.toNat % 8).toUInt8).toNat = 48 + b.toNat % 8 :=
    toNat_add_ofNat_toUInt8 _ (by have := Nat.mod_lt b.toNat (show 0 < 8 by decide); omega)
      (by have := Nat.mod_lt b.toNat (show 0 < 8 by decide); omega)
  simp only [List.foldl_cons, List.foldl_nil, e1, e2, e3]
  omega

end BashLean.Semantics
