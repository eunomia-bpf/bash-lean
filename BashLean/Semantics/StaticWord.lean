import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# Static word expansion

The statically determined fragment of word expansion: literals, backslash
escapes, single quotes, ANSI-C quoting, continuations, bare `$NAME` /
`${NAME}` / `${#NAME}` lookups, the substring forms `${NAME:offset}` and
`${NAME:offset:length}` with recursively expanded integer operands, and
the non-assigning, non-aborting default operators `${NAME-word}`,
`${NAME:-word}`, `${NAME+word}` and `${NAME:+word}` with recursively
expanded operands, evaluated against an `Env` (the ordered `environ`
list). Every other construct — command or process substitution, arithmetic,
globs, tilde, brace expansion, pattern removal and replacement, case
conversion, the assigning defaults `${NAME=word}` / `${NAME:=word}` and
the aborting `${NAME?word}` / `${NAME:?word}` (both change state or exit,
so no pure expansion exists), positional and special parameters,
subscripts — is rejected with `none` rather than approximated. This is
the boundary at which the redirection and pipeline layer below takes
over: a redirect operand is only acted on when its expansion is
statically determined.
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
  | _ => true

def quotedPartsOk : List WordPart → Bool
  | [] => true
  | p :: ps => quotedPartOk p && quotedPartsOk ps
end

/-- Expand parts inside double quotes or a heredoc body. -/
def whenQuotedOk (parts : List WordPart) (bytes : Option (List UInt8)) :
    Option (List UInt8) :=
  if quotedPartsOk parts then bytes else none

/-- `ByteArray.toList` is the stored list of bytes. -/
theorem byteArray_toList (b : ByteArray) : b.toList = b.data.toList := by
  have hsz : b.data.size = b.size := ByteArray.size_data
  have hloop : ∀ (i : Nat) (r : List UInt8), i ≤ b.size →
      ByteArray.toList.loop b i r = r.reverse ++ (b.data.toList.drop i) := by
    intro i r hi
    fun_induction ByteArray.toList.loop b i r with
    | case1 i r h ih =>
      have hlen : i < b.data.toList.length := by
        rw [Array.length_toList, hsz]; exact h
      rw [List.drop_eq_getElem_cons hlen]
      rw [ih (by omega : i + 1 ≤ b.size)]
      rw [List.reverse_cons]
      have hget : b.get! i = b.data.toList[i] := by
        cases b with | mk bs =>
          have hbs : i < bs.size := h
          have h1 : bs[i]! = bs[i] := getElem!_pos bs i hbs
          show bs[i]! = bs.toList[i]
          rw [h1]
          have e1 : bs[i]? = some bs[i] := Array.getElem?_eq_getElem hbs
          have hlen' : i < bs.toList.length := by
            rw [Array.length_toList]; exact hbs
          have e2 : bs.toList[i]? = some bs.toList[i] :=
            List.getElem?_eq_getElem hlen'
          rw [Array.getElem?_toList] at e2
          rw [e1] at e2
          injection e2 with heq
      rw [hget]
      simp
    | case2 i r h =>
      have hlen : b.data.toList.length ≤ i := by
        rw [Array.length_toList, hsz]; omega
      simp [List.drop_of_length_le hlen]
  have h0 := hloop 0 [] (by omega)
  show ByteArray.toList.loop b 0 [] = b.data.toList
  rw [h0]
  simp

/-- Re-encoding a string's UTF-8 bytes returns the string's bytes. -/
theorem utf8_toByteArray_roundtrip (s : String) : s.toUTF8.toList.toByteArray = s.toUTF8 := by
  apply ByteArray.ext
  show (s.toUTF8.toList.toByteArray).data = s.toUTF8.data
  have h2 : s.toUTF8.toList = s.toUTF8.data.toList := byteArray_toList s.toUTF8
  rw [h2]
  have h3 : s.toUTF8.data.toList.toByteArray.data.toList = s.toUTF8.data.toList :=
    List.toList_data_toByteArray
  exact Array.ext' h3

/-- The bytes of the UTF-8 encoding of a list of characters, computed
character by character. -/
def utf8Bytes (cs : List Char) : List UInt8 :=
  cs.flatMap fun c => (String.utf8EncodeChar c).toByteArray.toList

/-- Appending byte arrays appends their byte lists. -/
theorem byteArray_append_toList (a b : ByteArray) :
    (a ++ b).toList = a.toList ++ b.toList := by
  rw [byteArray_toList, byteArray_toList, byteArray_toList]
  rfl

/-- Re-encoding a list of characters gives the UTF-8 bytes of the
string they form. -/
theorem utf8Bytes_eq (cs : List Char) :
    utf8Bytes cs = (String.ofList cs).toUTF8.toList := by
  induction cs with
  | nil =>
    show ([] : List UInt8) = ([] : List Char).utf8Encode.toList
    simp
  | cons c cs ih =>
    have h1 : utf8Bytes (c :: cs) =
        (String.utf8EncodeChar c).toByteArray.toList ++ utf8Bytes cs := rfl
    rw [h1, ih]
    have h2 : (String.ofList (c :: cs)).toUTF8 =
        (String.utf8EncodeChar c).toByteArray ++ (String.ofList cs).toUTF8 := by
      show (String.ofList (c :: cs)).toByteArray =
          (String.utf8EncodeChar c).toByteArray ++ (String.ofList cs).toByteArray
      rw [String.toByteArray_ofList, List.utf8Encode_cons, List.utf8Encode_singleton,
        ← String.toByteArray_ofList]
    rw [h2, byteArray_append_toList]

/-- Whitespace skipped around a substring operand's integer: space, tab,
newline and carriage return. -/
def isIntSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Drop leading whitespace from a substring operand. -/
def dropIntSpace : List Char → List Char
  | [] => []
  | c :: rest => if isIntSpace c then dropIntSpace rest else c :: rest

/-- Drop trailing whitespace from a substring operand. -/
def dropTrailingIntSpace : List Char → List Char
  | [] => []
  | c :: rest =>
    match dropTrailingIntSpace rest with
    | [] => if isIntSpace c then [] else [c]
    | cs => c :: cs

/-- A decimal integer literal in a substring operand: an optional sign
followed by one or more decimal digits, with leading and trailing
whitespace allowed. An empty (or all-whitespace) operand is zero. Any
other spelling is not an integer. -/
def parseInt (bytes : List UInt8) : Option Int :=
  match (String.fromUTF8? (List.toByteArray bytes)).map String.toList with
  | some cs =>
    match dropTrailingIntSpace (dropIntSpace cs) with
    | [] => some 0
    | '+' :: rest => parseFirst rest 1
    | '-' :: rest => parseFirst rest (-1)
    | c :: rest => parseFirst (c :: rest) 1
  | none => none
where
  parseFirst : List Char → Int → Option Int
    | [], _ => none
    | c :: rest, sign =>
      if c.isDigit then parseDigits rest (c.toNat - 48 : Int) sign else none
  parseDigits : List Char → Int → Int → Option Int
    | [], acc, sign => some (sign * acc)
    | c :: rest, acc, sign =>
      if c.isDigit then parseDigits rest (acc * 10 + (c.toNat - 48 : Int)) sign
      else none

/-- The start of a `${NAME:offset[:length]}` selection: a negative offset
counts from the end of the value and may fall before the start (which
selects nothing); a non-negative offset clamps to the end. -/
def substringStart (value : String) (offset : Option Int) : Int :=
  let off := offset.getD 0
  if off < 0 then (value.toList.length : Int) + off
  else min off (value.toList.length : Int)

/-- The exclusive stop of a `${NAME:offset[:length]}` selection: without
a length, the end of the value; with a non-negative length, the start
plus the length clamped to the end; with a negative length, that many
characters dropped from the end of the full value. -/
def substringStop (value : String) (offset : Option Int) (length : Option Int) : Int :=
  match length with
  | none => (value.toList.length : Int)
  | some ℓ => if ℓ < 0 then (value.toList.length : Int) + ℓ
              else min (substringStart value offset + ℓ) (value.toList.length : Int)

/-- The `${NAME:offset[:length]}` selection in `value`, as a byte list.
Indices count characters. A negative offset counts from the end; a start
before the value, at or past its end, or an empty selected range gives
empty. Without a length the rest is taken; a non-negative length caps
the count; a negative length drops that many characters from the end of
the full value. -/
def substringBytes (value : String) (offset : Option Int) (length : Option Int) :
    List UInt8 :=
  let start := substringStart value offset
  let stop := substringStop value offset length
  if start < 0 || stop ≤ start then [] else utf8Bytes (value.toList.drop start.toNat |>.take (stop - start).toNat)

mutual
/-- Expand one statically determined word part. Dynamic parts return
`none`. -/
def expandPart : Env → WordPart → Option (List UInt8)
  | _, .literal b => some b.toList
  | _, .escaped b => some [b]
  | _, .continuation => some []
  | _, .singleQuoted b => some b.toList
  | _, .ansiCQuoted spelling =>
    match decodeAnsiC spelling with
    | .ok b => some b.toList
    | .error _ => none
  | env, .doubleQuoted parts => whenQuotedOk parts (expandParts env parts)
  | env, .localized parts => whenQuotedOk parts (expandParts env parts)
  | env, .parameter (.bare p) => expandParam env p
  | env, .parameter (.braced indirect p op) => expandBraced env indirect p op
  | _, _ => none
termination_by _ p => sizeOf p

/-- Expand a sequence of statically determined word parts, in order. -/
def expandParts : Env → List WordPart → Option (List UInt8)
  | _, [] => some []
  | env, p :: ps =>
    match expandPart env p with
    | none => none
    | some v =>
      match expandParts env ps with
      | none => none
      | some rest => some (v ++ rest)
termination_by _ ps => sizeOf ps

/-- Expand a substring parameter `${NAME:offset[:length]}`. The value is
the variable's value, or empty when unset. The offset and length words
expand recursively; a dynamic or non-integer operand rejects the word.
An empty offset or length word is zero. -/
def expandSubstring : Env → Parameter (List WordPart) → List WordPart →
    Option (List WordPart) → Option (List UInt8)
  | env, p, offset, length =>
    match lookupVar p env with
    | none => none
    | some val =>
      let value := Option.getD val ""
      match expandParts env offset with
      | none => none
      | some obytes =>
        match parseInt obytes with
        | none => none
        | some off =>
          match length with
          | none => some (substringBytes value (some off) none)
          | some lparts =>
            match expandParts env lparts with
            | none => none
            | some lbytes =>
              match parseInt lbytes with
              | none => none
              | some ℓ =>
                if ℓ < 0 && ((value.toList.length : Int) + ℓ < substringStart value (some off) ||
                    substringStart value (some off) < 0) then none
                else some (substringBytes value (some off) (some ℓ))
termination_by _ _ offset length => sizeOf offset + sizeOf length
decreasing_by
  · have h : 0 < sizeOf length := by
      cases length with
      | none => show 0 < 1; exact Nat.one_pos
      | some v => show 0 < 1 + sizeOf v; omega
    omega
  · show sizeOf lparts < sizeOf offset + (1 + sizeOf lparts); omega

/-- Expand a defaulting parameter `${NAME…word}`. Without a colon, only an
unset variable triggers the default or suppresses the alternate; with a
colon, an empty value triggers or suppresses as well. The operand is
expanded recursively and only when it is selected, so an unselected
operand containing dynamic parts does not reject the word. The assigning
operators `=` / `:=` mutate the environment and the error operators `?` /
`:?` abort the shell, so neither has a pure expansion and both return
`none`. -/
def expandDefaulting : Env → Parameter (List WordPart) → DefaultOp → Bool →
    List WordPart → Option (List UInt8)
  | env, p, op, testNull, operand =>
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
termination_by _ _ _ _ operand => sizeOf operand + 1

/-- Expand a statically determined braced parameter: the plain value form
`${NAME}`, the length form `${#NAME}`, and the non-assigning, non-aborting
default forms handled by `expandDefaulting`. -/
def expandBraced : Env → Bool → Parameter (List WordPart) → ParamOp (List WordPart) → Option (List UInt8)
  | env, false, p, .value => expandParam env p
  | _, true, _, _ => none
  | env, false, p, .length =>
    match varName? p with
    | some n => some ((toString (Option.getD ((Env.lookup env n).map String.length) 0)).toUTF8.toList)
    | none => none
  | env, false, p, .substring offset length => expandSubstring env p offset length
  | env, false, p, .defaulting op testNull operand => expandDefaulting env p op testNull operand
  | _, _, _, _ => none
termination_by _ _ _ op => sizeOf op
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

/-- A substring of a set variable is taken from its value. -/
theorem expandSubstring_set {env : Env} {n : String} {v : String}
    {offset : List WordPart} {length : Option (List WordPart)}
    (h : Env.lookup env n = some v) :
    expandSubstring env (.variable n.toUTF8 none) offset length =
      match expandParts env offset with
      | none => none
      | some obytes =>
        match parseInt obytes with
        | none => none
        | some off =>
          match length with
          | none => some (substringBytes v (some off) none)
          | some lparts =>
            match expandParts env lparts with
            | none => none
            | some lbytes =>
            match parseInt lbytes with
            | none => none
            | some ℓ =>
              if ℓ < 0 && ((v.toList.length : Int) + ℓ < substringStart v (some off) ||
                  substringStart v (some off) < 0) then none
              else some (substringBytes v (some off) (some ℓ)) := by
  simp [expandSubstring, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A substring of an unset variable is taken from the empty value. -/
theorem expandSubstring_unset {env : Env} {n : String}
    {offset : List WordPart} {length : Option (List WordPart)}
    (h : Env.lookup env n = none) :
    expandSubstring env (.variable n.toUTF8 none) offset length =
      match expandParts env offset with
      | none => none
      | some obytes =>
        match parseInt obytes with
        | none => none
        | some off =>
          match length with
          | none => some (substringBytes "" (some off) none)
          | some lparts =>
            match expandParts env lparts with
            | none => none
            | some lbytes =>
            match parseInt lbytes with
            | none => none
            | some ℓ =>
              if ℓ < 0 && (("".toList.length : Int) + ℓ < substringStart "" (some off) ||
                  substringStart "" (some off) < 0) then none
              else some (substringBytes "" (some off) (some ℓ)) := by
  simp [expandSubstring, lookupVar, varName?, fromUTF8?_toByteArray, h]

/-- A negative length that would end before the start rejects the
substring, as does one selected before the start of the value. -/
theorem expandSubstring_negative_length_underflow_none {env : Env} {n : String}
    {v : String} {offset : List WordPart} {lparts : List WordPart}
    {obytes : List UInt8} {lbytes : List UInt8} {off : Int} {ℓ : Int}
    (h : Env.lookup env n = some v)
    (ho : expandParts env offset = some obytes)
    (hp : parseInt obytes = some off)
    (hl : expandParts env lparts = some lbytes)
    (hℓ : parseInt lbytes = some ℓ)
    (hbad : ℓ < 0 && ((v.toList.length : Int) + ℓ < substringStart v (some off) ||
        substringStart v (some off) < 0) = true) :
    expandSubstring env (.variable n.toUTF8 none) offset (some lparts) = none := by
  have hℓneg : ℓ < 0 := by cases hℓd : decide (ℓ < 0) <;> simp_all
  have hstart : (v.toList.length : Int) + ℓ < substringStart v (some off) ∨
      substringStart v (some off) < 0 := by
    cases hℓd : decide (ℓ < 0) <;> simp_all
  simp [expandSubstring, lookupVar, varName?, fromUTF8?_toByteArray, h, ho, hp, hl, hℓ, hℓneg, hstart]

/-- A dynamic offset word rejects the substring. -/
theorem expandSubstring_dynamic_offset_none (env : Env) (p : Parameter (List WordPart))
    (offset : List WordPart) (length : Option (List WordPart))
    (h : expandParts env offset = none) :
    expandSubstring env p offset length = none := by
  cases hlookup : lookupVar p env <;> simp [expandSubstring, hlookup, h]

/-- A non-integer offset rejects the substring. -/
theorem expandSubstring_noninteger_offset_none {env : Env}
    {p : Parameter (List WordPart)} {offset : List WordPart}
    {length : Option (List WordPart)} {obytes : List UInt8}
    (hlookup : lookupVar p env = some (some "v"))
    (ho : expandParts env offset = some obytes)
    (hp : parseInt obytes = none) :
    expandSubstring env p offset length = none := by
  simp [expandSubstring, hlookup, ho, hp]

/-- `substringBytes` is the UTF-8 byte list of the selected characters,
empty when the selected range is empty. -/
theorem substringBytes_eq_utf8Bytes (value : String) (offset : Option Int)
    (length : Option Int) :
    substringBytes value offset length =
      utf8Bytes (value.toList.drop (substringStart value offset).toNat |>.take
        (substringStop value offset length - substringStart value offset).toNat) ∨
      substringBytes value offset length = [] := by
  show (if substringStart value offset < 0 ||
      substringStop value offset length ≤ substringStart value offset then []
        else utf8Bytes (value.toList.drop (substringStart value offset).toNat |>.take
          (substringStop value offset length - substringStart value offset).toNat)) =
      utf8Bytes (value.toList.drop (substringStart value offset).toNat |>.take
        (substringStop value offset length - substringStart value offset).toNat) ∨
      (if substringStart value offset < 0 ||
      substringStop value offset length ≤ substringStart value offset then []
        else utf8Bytes (value.toList.drop (substringStart value offset).toNat |>.take
          (substringStop value offset length - substringStart value offset).toNat)) = []
  by_cases h : substringStart value offset < 0 ||
      substringStop value offset length ≤ substringStart value offset
  · right; rw [ite_eq_left h]
  · left; rw [ite_eq_right h]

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

end BashLean.Semantics
