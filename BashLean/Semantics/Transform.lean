import BashLean.Semantics.CaseConversion
import BashLean.OS.Env

/-!
# `${NAME@...}` transform operators

The statically determined fragment of the `@` transforms: the case
transforms `${NAME@U}`, `${NAME@L}` and `${NAME@u}`, the identity
`${NAME@E}`, the shell quoting `${NAME@Q}` and the assignment form
`${NAME@A}`. The case transforms reuse the maps in
`BashLean.Semantics.CaseConversion` and the same `caseSupported`
ASCII restriction as the pattern case operators. `${NAME@P}` needs
prompt-expansion state, `${NAME@a}` needs attribute flags and
`${NAME@K}` / `${NAME@k}` split or join arrays and words; none of
those are determined by the environment alone, so they stay
rejected with `none` rather than approximated.

`${NAME@E}` decodes ANSI-C escape sequences in the value (see
`unescapeBytes`); an unknown escape stays literal and `\c` rejects.
`${NAME@Q}` quotes the
value for reuse as a shell word, in single quotes when every byte
is printable ASCII and in `$'...'` ANSI-C quoting otherwise.
`${NAME@A}` is `name=` followed by the `${NAME@Q}` quoting, for
plain named variables only. An unset variable expands to empty
for every transform in this fragment.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Escape one byte for `$'...'` quoting: the named escapes Bash uses,
a backslash for a quote or a backslash itself, the byte itself when
it is printable ASCII, and a three-digit octal escape otherwise. -/
def ansiEscapeByte : UInt8 → List UInt8
  | b => if b == 7 then [92, 97]
         else if b == 8 then [92, 98]
         else if b == 27 then [92, 101]
         else if b == 10 then [92, 110]
         else if b == 13 then [92, 114]
         else if b == 9 then [92, 116]
         else if b == 11 then [92, 118]
         else if b == 12 then [92, 102]
         else if b == 39 then [92, 39]
         else if b == 92 then [92, 92]
         else if 32 ≤ b.toNat && b.toNat ≤ 126 then [b]
         else [92, (48 + b.toNat / 64).toUInt8, (48 + (b.toNat / 8) % 8).toUInt8,
               (48 + b.toNat % 8).toUInt8]

/-- Quote a value as `$'...'` ANSI-C quoting. -/
def quoteAnsiC (v : List UInt8) : List UInt8 :=
  36 :: 39 :: v.flatMap ansiEscapeByte ++ [39]

/-- The tail of a single-quoted value, from a byte on: a quote is
written as `'\''`, every other byte is kept as-is. -/
def quotePlainTail : List UInt8 → List UInt8
  | [] => [39]
  | b :: bs => if b == 39 then 39 :: 92 :: 39 :: 39 :: quotePlainTail bs
               else b :: quotePlainTail bs

/-- Quote a value in single quotes. -/
def quotePlain (v : List UInt8) : List UInt8 := 39 :: quotePlainTail v

/-- Does the value need ANSI-C quoting: some byte outside printable
ASCII? -/
def needsAnsiC : List UInt8 → Bool :=
  fun v => v.any fun b => b.toNat < 32 || b.toNat > 126

/-- Quote a value for `${NAME@Q}`: ANSI-C quoting when a byte
needs it, single quotes otherwise. -/
def quoteValue (v : List UInt8) : List UInt8 :=
  if needsAnsiC v then quoteAnsiC v else quotePlain v

/-- Look up a plain named variable for a transform: `some (lookup)`
when the parameter is a named variable with a decodable name,
`none` for every other parameter shape. -/
def transformLookup (p : Parameter (List WordPart)) (env : Env) : Option (Option String) :=
  match p with
  | .variable name none => (String.fromUTF8? name).map (Env.lookup env)
  | _ => none

/-- Apply a byte map to a named variable's value, or empty when it
is unset. -/
def transformValue (env : Env) (p : Parameter (List WordPart)) (f : List UInt8 → List UInt8) :
    Option (List UInt8) :=
  match transformLookup p env with
  | none => none
  | some none => some []
  | some (some v) => some (f v.toUTF8.toList)

/-- Apply a case map to a named variable's value, gated by the same
ASCII restriction as the pattern case operators, or empty when it
is unset. -/
def transformCase (env : Env) (p : Parameter (List WordPart)) (f : List UInt8 → List UInt8) :
    Option (List UInt8) :=
  match transformLookup p env with
  | none => none
  | some none => some []
  | some (some v) =>
    if caseSupported none v.toUTF8.toList then some (f v.toUTF8.toList) else none

/-- `${NAME@A}`: `name=` followed by the quoted value, for plain
named variables only. An unset variable expands to empty. -/
def expandAssignment (env : Env) (p : Parameter (List WordPart)) : Option (List UInt8) :=
  match p with
  | .variable name none =>
    match String.fromUTF8? name with
    | some n => match Env.lookup env n with
                | none => some []
                | some v => some (n.toUTF8.toList ++ [61] ++ quoteValue v.toUTF8.toList)
    | none => none
  | _ => none

/-- Unescape one byte after a backslash for `${NAME@E}`, following the
ANSI-C quoting table: the named escapes, and the byte itself for a
quote, backslash, `$`, backtick or space. Every other byte returns
`none`, meaning Bash keeps the backslash and the byte literally. -/
def unescapeByte : UInt8 → Option UInt8
  | b => if b == 97 then some 7
         else if b == 98 then some 8
         else if b == 101 then some 27
         else if b == 102 then some 12
         else if b == 110 then some 10
         else if b == 114 then some 13
         else if b == 116 then some 9
         else if b == 118 then some 11
         else if b == 92 || b == 39 || b == 34 || b == 36 || b == 96 || b == 32
              then some b
         else none

/-- Decode ANSI-C escapes in a value for `${NAME@E}`. An unknown
escape or a hex/octal escape is kept literally, as Bash does; only
`\c` aborts, which is rejected. -/
def unescapeBytes : List UInt8 → Option (List UInt8)
  | [] => some []
  | 92 :: b :: rest =>
    if b == 99 then none
    else match unescapeByte b with
      | some c => (c :: ·) <$> unescapeBytes rest
      | none => (92 :: b :: ·) <$> unescapeBytes rest
  | 92 :: [] => some [92]
  | b :: rest => (b :: ·) <$> unescapeBytes rest

/-- `${NAME@E}`: the value with ANSI-C escapes decoded. -/
def expandEscaped (env : Env) (p : Parameter (List WordPart)) : Option (List UInt8) :=
  match transformLookup p env with
  | none => none
  | some none => some []
  | some (some v) => unescapeBytes v.toUTF8.toList

/-- Expand a statically determined `@` transform. Prompt expansion,
attribute flags and array/word splitting stay rejected: none of
them is determined by the environment alone. -/
def expandTransform (env : Env) (p : Parameter (List WordPart)) : Transform → Option (List UInt8)
  | .promptString => none
  | .attributes => none
  | .quotedPairs => none
  | .splitPairs => none
  | .upper => transformCase env p upperChar
  | .lower => transformCase env p lowerChar
  | .upperFirst => transformCase env p (fun v => match upperOne v with | (head, rest) => head ++ rest)
  | .escaped => expandEscaped env p
  | .quoted => transformValue env p quoteValue
  | .assignment => expandAssignment env p

theorem ansiEscapeByte_bell : ansiEscapeByte 7 = [92, 97] := rfl

theorem ansiEscapeByte_newline : ansiEscapeByte 10 = [92, 110] := rfl

theorem ansiEscapeByte_quote : ansiEscapeByte 39 = [92, 39] := rfl

theorem ansiEscapeByte_backslash : ansiEscapeByte 92 = [92, 92] := rfl

/-- A byte equality is false when the byte values differ. -/
private theorem uint8_beq_false_of_ne {b n : UInt8} (h : b.toNat ≠ n.toNat) :
    (b == n) = false := by
  rw [show (b == n) = decide (b.toNat = n.toNat) from rfl]
  simp [h]

theorem ansiEscapeByte_printable (b : UInt8) (h : 32 ≤ b.toNat ∧ b.toNat ≤ 126)
    (h39 : b ≠ 39) (h92 : b ≠ 92) :
    ansiEscapeByte b = [b] := by
  have h1 : (b == 7) = false := uint8_beq_false_of_ne (by show b.toNat ≠ 7; omega)
  have h2 : (b == 8) = false := uint8_beq_false_of_ne (by show b.toNat ≠ 8; omega)
  have h3 : (b == 27) = false := uint8_beq_false_of_ne (by show b.toNat ≠ 27; omega)
  have h4 : (b == 10) = false := uint8_beq_false_of_ne (by show b.toNat ≠ 10; omega)
  have h5 : (b == 13) = false := uint8_beq_false_of_ne (by show b.toNat ≠ 13; omega)
  have h6 : (b == 9) = false := uint8_beq_false_of_ne (by show b.toNat ≠ 9; omega)
  have h7 : (b == 11) = false := uint8_beq_false_of_ne (by show b.toNat ≠ 11; omega)
  have h8 : (b == 12) = false := uint8_beq_false_of_ne (by show b.toNat ≠ 12; omega)
  have h9 : (b == 39) = false :=
    uint8_beq_false_of_ne (fun he => h39 (UInt8.toNat.inj he))
  have h10 : (b == 92) = false :=
    uint8_beq_false_of_ne (fun he => h92 (UInt8.toNat.inj he))
  simp [ansiEscapeByte, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h.1, h.2]

theorem ansiEscapeByte_octal (b : UInt8) (h : ¬ (32 ≤ b.toNat ∧ b.toNat ≤ 126))
    (h7 : b ≠ 7) (h8 : b ≠ 8) (h27 : b ≠ 27) (h10 : b ≠ 10) (h13 : b ≠ 13)
    (h9 : b ≠ 9) (h11 : b ≠ 11) (h12 : b ≠ 12) (h39 : b ≠ 39) (h92 : b ≠ 92) :
    ansiEscapeByte b =
      [92, (48 + b.toNat / 64).toUInt8, (48 + (b.toNat / 8) % 8).toUInt8, (48 + b.toNat % 8).toUInt8] := by
  have h1 : (b == 7) = false := uint8_beq_false_of_ne (fun he => h7 (UInt8.toNat.inj he))
  have h2 : (b == 8) = false := uint8_beq_false_of_ne (fun he => h8 (UInt8.toNat.inj he))
  have h3 : (b == 27) = false := uint8_beq_false_of_ne (fun he => h27 (UInt8.toNat.inj he))
  have h4 : (b == 10) = false := uint8_beq_false_of_ne (fun he => h10 (UInt8.toNat.inj he))
  have h5 : (b == 13) = false := uint8_beq_false_of_ne (fun he => h13 (UInt8.toNat.inj he))
  have h6 : (b == 9) = false := uint8_beq_false_of_ne (fun he => h9 (UInt8.toNat.inj he))
  have h7' : (b == 11) = false := uint8_beq_false_of_ne (fun he => h11 (UInt8.toNat.inj he))
  have h8' : (b == 12) = false := uint8_beq_false_of_ne (fun he => h12 (UInt8.toNat.inj he))
  have h9 : (b == 39) = false :=
    uint8_beq_false_of_ne (fun he => h39 (UInt8.toNat.inj he))
  have h10 : (b == 92) = false :=
    uint8_beq_false_of_ne (fun he => h92 (UInt8.toNat.inj he))
  simp [ansiEscapeByte, h1, h2, h3, h4, h5, h6, h7', h8', h9, h10, h]

theorem quotePlain_nil : quotePlain [] = [39, 39] := rfl

theorem quotePlain_cons_quote (bs : List UInt8) :
    quotePlain (39 :: bs) = 39 :: 39 :: 92 :: 39 :: 39 :: quotePlainTail bs := rfl

theorem quotePlainTail_noQuote (v : List UInt8) (h : ∀ b ∈ v, b ≠ 39) :
    quotePlainTail v = v ++ [39] := by
  induction v with
  | nil => rfl
  | cons b bs ih =>
    have hb : b ≠ 39 := h b (by simp)
    have ih' := ih (fun c hc => h c (by simp [hc]))
    simp [quotePlainTail, hb, ih']

theorem quotePlain_noQuote (v : List UInt8) (h : ∀ b ∈ v, b ≠ 39) :
    quotePlain v = 39 :: v ++ [39] := by
  simp [quotePlain, quotePlainTail_noQuote v h]

theorem quoteAnsiC_nil : quoteAnsiC [] = [36, 39, 39] := rfl

theorem needsAnsiC_nil : needsAnsiC [] = false := rfl

theorem needsAnsiC_cons (b : UInt8) (bs : List UInt8) :
    needsAnsiC (b :: bs) = ((b.toNat < 32 || b.toNat > 126) || needsAnsiC bs) := rfl

theorem quoteValue_nil : quoteValue [] = [39, 39] := rfl

theorem quoteValue_plain (v : List UInt8) (h : needsAnsiC v = false) :
    quoteValue v = quotePlain v := by simp [quoteValue, h]

theorem quoteValue_ansi (v : List UInt8) (h : needsAnsiC v = true) :
    quoteValue v = quoteAnsiC v := by simp [quoteValue, h]

theorem transformValue_unset {env : Env} {p : Parameter (List WordPart)} (f : List UInt8 → List UInt8)
    (h : transformLookup p env = some none) :
    transformValue env p f = some [] := by
  simp [transformValue, h]

theorem transformValue_set {env : Env} {p : Parameter (List WordPart)} {v : String}
    (f : List UInt8 → List UInt8) (h : transformLookup p env = some (some v)) :
    transformValue env p f = some (f v.toUTF8.toList) := by
  simp [transformValue, h]

theorem transformCase_unset {env : Env} {p : Parameter (List WordPart)} (f : List UInt8 → List UInt8)
    (h : transformLookup p env = some none) :
    transformCase env p f = some [] := by
  simp [transformCase, h]

theorem transformCase_set {env : Env} {p : Parameter (List WordPart)} {v : String}
    (f : List UInt8 → List UInt8) (h : transformLookup p env = some (some v)) :
    transformCase env p f =
      if caseSupported none v.toUTF8.toList then some (f v.toUTF8.toList) else none := by
  simp [transformCase, h]

theorem expandAssignment_unset {env : Env} {name : ByteArray} {n : String}
    (hn : String.fromUTF8? name = some n) (h : Env.lookup env n = none) :
    expandAssignment env (.variable name none) = some [] := by
  simp [expandAssignment, hn, h]

theorem expandAssignment_set {env : Env} {name : ByteArray} {n v : String}
    (hn : String.fromUTF8? name = some n) (h : Env.lookup env n = some v) :
    expandAssignment env (.variable name none) =
      some (n.toUTF8.toList ++ [61] ++ quoteValue v.toUTF8.toList) := by
  simp [expandAssignment, hn, h]

theorem expandTransform_promptString (env : Env) (p : Parameter (List WordPart)) :
    expandTransform env p .promptString = none := rfl

theorem expandTransform_attributes (env : Env) (p : Parameter (List WordPart)) :
    expandTransform env p .attributes = none := rfl

theorem expandTransform_quotedPairs (env : Env) (p : Parameter (List WordPart)) :
    expandTransform env p .quotedPairs = none := rfl

theorem expandTransform_splitPairs (env : Env) (p : Parameter (List WordPart)) :
    expandTransform env p .splitPairs = none := rfl

theorem unescapeByte_bell : unescapeByte 97 = some 7 := rfl

theorem unescapeByte_backspace : unescapeByte 98 = some 8 := rfl

theorem unescapeByte_escape : unescapeByte 101 = some 27 := rfl

theorem unescapeByte_formfeed : unescapeByte 102 = some 12 := rfl

theorem unescapeByte_newline : unescapeByte 110 = some 10 := rfl

theorem unescapeByte_carriage : unescapeByte 114 = some 13 := rfl

theorem unescapeByte_tab : unescapeByte 116 = some 9 := rfl

theorem unescapeByte_vertical : unescapeByte 118 = some 11 := rfl

theorem unescapeByte_flush : unescapeByte 99 = none := rfl

theorem unescapeByte_unknown : unescapeByte 113 = none := rfl

theorem unescapeByte_backslash : unescapeByte 92 = some 92 := rfl

theorem unescapeByte_quote : unescapeByte 39 = some 39 := rfl

theorem unescapeBytes_nil : unescapeBytes [] = some [] := rfl

theorem unescapeBytes_noBackslash (v : List UInt8) (h : ∀ b ∈ v, b ≠ 92) :
    unescapeBytes v = some v := by
  induction v with
  | nil => rfl
  | cons b bs ih =>
    have hb : b ≠ 92 := h b (by simp)
    have ih' := ih (fun c hc => h c (by simp [hc]))
    simp [unescapeBytes, hb, ih']

theorem unescapeBytes_trailing : unescapeBytes [92] = some [92] := rfl

theorem unescapeBytes_newline : unescapeBytes [92, 110] = some [10] := rfl

theorem unescapeBytes_tab : unescapeBytes [92, 116] = some [9] := rfl

theorem unescapeBytes_backslash : unescapeBytes [92, 92] = some [92] := rfl

theorem unescapeBytes_unknown : unescapeBytes [92, 113] = some [92, 113] := rfl

theorem unescapeBytes_flush : unescapeBytes [92, 99] = none := rfl

theorem expandTransform_escaped {env : Env} {p : Parameter (List WordPart)} {v : String}
    (h : transformLookup p env = some (some v)) :
    expandTransform env p .escaped = unescapeBytes v.toUTF8.toList := by
  simp [expandTransform, expandEscaped, h]

theorem expandTransform_quoted {env : Env} {p : Parameter (List WordPart)} {v : String}
    (h : transformLookup p env = some (some v)) :
    expandTransform env p .quoted = some (quoteValue v.toUTF8.toList) := by
  simp [expandTransform, transformValue, h]

theorem expandTransform_upper {env : Env} {p : Parameter (List WordPart)} {v : String}
    (h : transformLookup p env = some (some v)) :
    expandTransform env p .upper =
      if caseSupported none v.toUTF8.toList then some (upperChar v.toUTF8.toList) else none := by
  simp [expandTransform, transformCase, h]

theorem expandTransform_upper_ascii {env : Env} {p : Parameter (List WordPart)} {v : String}
    (h : transformLookup p env = some (some v)) (hA : v.toUTF8.toList.all (· < 128) = true) :
    expandTransform env p .upper = some (upperChar v.toUTF8.toList) := by
  have hsupp : caseSupported none v.toUTF8.toList = true ∧
      caseSupported none v.toByteArray.toList = true := by
    have h2 : v.toByteArray.toList = v.toUTF8.toList := rfl
    constructor
    · simp only [caseSupported, Bool.and_true]; exact hA
    · rw [h2]; simp only [caseSupported, Bool.and_true]; exact hA
  simp [expandTransform, transformCase, h, hsupp.2]

theorem expandTransform_lower_ascii {env : Env} {p : Parameter (List WordPart)} {v : String}
    (h : transformLookup p env = some (some v)) (hA : v.toUTF8.toList.all (· < 128) = true) :
    expandTransform env p .lower = some (lowerChar v.toUTF8.toList) := by
  have hsupp : caseSupported none v.toUTF8.toList = true ∧
      caseSupported none v.toByteArray.toList = true := by
    have h2 : v.toByteArray.toList = v.toUTF8.toList := rfl
    constructor
    · simp only [caseSupported, Bool.and_true]; exact hA
    · rw [h2]; simp only [caseSupported, Bool.and_true]; exact hA
  simp [expandTransform, transformCase, h, hsupp.2]

theorem expandTransform_upperFirst_ascii {env : Env} {p : Parameter (List WordPart)} {v : String}
    (h : transformLookup p env = some (some v)) (hA : v.toUTF8.toList.all (· < 128) = true) :
    expandTransform env p .upperFirst =
      some (match upperOne v.toUTF8.toList with | (head, rest) => head ++ rest) := by
  have hsupp : caseSupported none v.toUTF8.toList = true ∧
      caseSupported none v.toByteArray.toList = true := by
    have h2 : v.toByteArray.toList = v.toUTF8.toList := rfl
    constructor
    · simp only [caseSupported, Bool.and_true]; exact hA
    · rw [h2]; simp only [caseSupported, Bool.and_true]; exact hA
  simp [expandTransform, transformCase, h, hsupp.2]

theorem expandTransform_unset {env : Env} {p : Parameter (List WordPart)}
    (h : transformLookup p env = some none) :
    expandTransform env p .upper = some [] ∧ expandTransform env p .lower = some [] ∧
      expandTransform env p .upperFirst = some [] ∧ expandTransform env p .escaped = some [] ∧
      expandTransform env p .quoted = some [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [expandTransform, transformCase, h]
  · simp [expandTransform, transformCase, h]
  · simp [expandTransform, transformCase, h]
  · simp [expandTransform, expandEscaped, h]
  · simp [expandTransform, transformValue, h]

end BashLean.Semantics
