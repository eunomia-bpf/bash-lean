import BashLean.Parser.Parser
import BashLean.Semantics.ArithParser

/-!
# Substring bounds

The pure character arithmetic behind `${NAME:offset[:length]}`: reading a
statically determined bound as an integer constant and cutting a string by
character position. A bound is read with the same integer-constant grammar
as arithmetic expansion (`ArithParser.parseNumber`: hex, `base#digits`,
leading-zero octal, decimal), wrapped into signed 64 bits. These helpers
depend only on `String`, `Int`, `List` and that grammar;
`BashLean.Semantics.StaticWord` wires them into word expansion.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser

/-- Can the parts of a bound be read as an integer after expansion? Word
expansion removes single quotes and backslashes, but Bash keeps them in a
bound and reports an arithmetic error. -/
def boundPartsOk : List WordPart → Bool
  | [] => true
  | .literal _ :: ps | .continuation :: ps | .parameter (.bare _) :: ps
  | .parameter (.braced false _ .value) :: ps => boundPartsOk ps
  | .doubleQuoted qs :: ps
  | .parameter (.braced false _ (.defaulting _ _ qs)) :: ps =>
    boundPartsOk qs && boundPartsOk ps
  | _ :: _ => false
termination_by ps => sizeOf ps

/-- Is this one part a plain named scalar length, `${#NAME}`? The
parameter must be a variable with no subscript, so `${#NAME[i]}`,
`${#NAME[@]}`, positional and special lengths fail closed, as do
indirect `${!NAME…}` lengths. -/
def isLengthPart (p : WordPart) : Bool :=
  match p with
  | .parameter (.braced false (.variable _ none) .length) => true
  | _ => false

/-- Are these bound parts free of quoting, allowing one plain named
scalar length `${#NAME}` in place of a literal or value part? A
length expands to the character count of the named variable (`0`
when unset), which is a decimal constant, so it stays inside the
statically determined bound fragment. Command substitutions,
arithmetic, subscripts, indirection, positional and special
parameters fail closed, as do any other bound parts that
`boundPartsOk` rejects. -/
def lengthBoundOk : List WordPart → Bool
  | [] => true
  | p :: ps => (isLengthPart p || boundPartsOk [p]) && lengthBoundOk ps
termination_by ps => sizeOf ps

/-- Are these bounds free of quoting? An empty offset reads as `0` in
Bash only before a length: `${X::2}` is valid but `${X:}` is a bad
substitution. The offset is checked before the value is known; the
length is checked only after the start is found inside the value,
since Bash never reads it for a start before the value or strictly
past its end. -/
def boundsOk (offset : List WordPart) (length : Option (List WordPart)) : Bool :=
  lengthBoundOk offset && match length with
    | none => !offset.isEmpty
    | some _ => true

/-- Are these length parts free of quoting? Checked only once the
start is inside the value. A plain named scalar length `${#NAME}`
is allowed, as in the offset. -/
def lengthOk (length : List WordPart) : Bool := lengthBoundOk length

/-- Whitespace Bash accepts inside a statically determined bound:
space, tab and newline only. A carriage return, vertical tab or form
feed is not bound whitespace (probed against GNU Bash 5.3:
`${X:\r1}`, `${X:\v1}` and `${X:\f1}` are arithmetic syntax errors,
as is whitespace between digits). -/
def isBoundWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n'

/-- Trim bound whitespace from both ends of a string, by character list. -/
def trimBoundWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile isBoundWs).reverse.dropWhile isBoundWs |>.reverse)

/-- Read a signed integer constant from a character list: leading
bound whitespace, then any number of unary signs — each separated by
bound whitespace — applied to an integer constant read by
`parseNumber` (decimal, leading-zero octal, `0x`/`0X` hex, or
`base#digits`), then trailing bound whitespace. Signs are unary
operators in Bash arithmetic, so `--1` is `1`, `+-1` is `-1` and
`- -2` is `2`; each negation wraps into signed 64 bits, as in
`$((...))`. A lone sign with no constant, a digit too large for its
base, a base outside `2..64`, a `base#` with no digits, whitespace
between digits, or any other shape (operators, names, quotes,
backslashes) is not a statically determined bound. -/
def signedBound? : List Char → Option Int
  | [] => none
  | c :: rest =>
    if c == '-' then (signedBound? rest).map fun v => wrap64 (-v)
    else if c == '+' then signedBound? rest
    else if isBoundWs c then signedBound? rest
    else
      let trimmed := trimBoundWs (String.ofList (c :: rest))
      if trimmed.isEmpty then none else parseNumber trimmed

/-- Whether a bound's expanded bytes are a statically determined integer
constant: a signed integer constant as in `signedBound?` — bound
whitespace (space, tab, newline), any number of unary signs, an
integer constant read by `parseNumber` — decimal, leading-zero octal,
`0x`/`0X` hex, or `base#digits` — and trailing bound whitespace,
wrapped into signed 64 bits, as in arithmetic expansion. Empty or
all-whitespace bounds are zero, matching Bash's arithmetic reading of
a blank offset. -/
def intBound? (bs : List UInt8) : Option Int :=
  match String.fromUTF8? bs.toByteArray with
  | none => none
  | some src =>
    if (src.toList.dropWhile isBoundWs).isEmpty then some 0
    else signedBound? src.toList

/-- Take `n` characters from the front of a string, by character list. -/
def takeChars (n : Nat) (s : String) : String := String.ofList (s.toList.take n)

/-- The substring of `s` starting at character `start` and taking at
most `n` characters, by character list. -/
def substringChars (start n : Nat) (s : String) : String :=
  String.ofList (s.toList.drop start |>.take n)

/-- The substring of `v` for already-parsed bounds, or `none` on Bash's
error. The start is `off` from the front, or `v.length + off` for a
negative offset; a start before the value, or past its end, is empty
before any end check. With no length the end is the value length; a
negative length ends at `v.length + len`; an end before the start is
an error, but only when the start is inside the value: a start past
the end short-circuits to empty even for a negative length, as in
`${X:100:-1}`. -/
def substringOf (off : Int) (len : Option Int) (v : String) : Option (List UInt8) :=
  let start := if off < 0 then (v.length : Int) + off else off
  if start < 0 then some []
  else if (v.length : Int) < start then some []
  else match len with
    | none => some (substringChars start.toNat v.length v).toUTF8.toList
    | some l =>
      let stop := if l < 0 then (v.length : Int) + l else start + l
      if stop < start then none
      else some (substringChars start.toNat (stop - start).toNat v).toUTF8.toList

/-- Whether the start of a substring is inside the value: the start
is `off` from the front, or `v.length + off` for a negative offset,
and is inside exactly when it is neither before the value nor
strictly past its end. A start at the end itself is inside: Bash
still reads the length there (`${X:5:08}` errors on the octal),
while a start strictly past the end is empty before the length is
read (`${X:6:08}`). -/
def substringStartInRange (off : Int) (v : String) : Bool :=
  let start := if off < 0 then (v.length : Int) + off else off
  decide (0 ≤ start ∧ start ≤ (v.length : Int))

/-- The start of a substring in range is neither before the value
nor strictly past its end, so `substringOf` proceeds to the
length/end check instead of short-circuiting to empty. -/
theorem substringStartInRange_eq_true {off : Int} {v : String}
    (h : substringStartInRange off v = true) :
    0 ≤ (if off < 0 then (v.length : Int) + off else off) ∧
      (if off < 0 then (v.length : Int) + off else off) ≤ (v.length : Int) := by
  unfold substringStartInRange at h
  exact decide_eq_true_eq.mp h

/-- A start at the end of the value is inside the value, so the
length is read (and may reject) there. -/
theorem substringStartInRange_at_end (s : String) :
    substringStartInRange (s.length : Int) s = true := by
  unfold substringStartInRange
  have h : ¬ ((s.length : Int) < 0) := by omega
  simp [h]

/-- A start strictly past the end of the value is not inside it, so
the length is never read there. -/
theorem substringStartInRange_past_end {s : String} {off : Int}
    (h : (s.length : Int) < off) : substringStartInRange off s = false := by
  unfold substringStartInRange
  have h0 : ¬ (off < 0) := by omega
  simp [h0, h]

/-- A start before the value is not inside it, so the length is
never read there. -/
theorem substringStartInRange_before {s : String} {off : Int}
    (h : (s.length : Int) + off < 0) : substringStartInRange off s = false := by
  unfold substringStartInRange
  have h0 : off < 0 := by omega
  simp only [h0, if_true]
  rw [decide_eq_false_iff_not]
  omega

/-- Dropping at least the whole list yields the empty list. -/
theorem drop_nil_of_length_le (l : List Char) : ∀ {n : Nat}, l.length ≤ n → l.drop n = [] := by
  induction l with
  | nil => intro n _; cases n <;> rfl
  | cons _ t ih => intro n h; cases n with
    | zero => rw [List.length_cons] at h; omega
    | succ n => exact ih (by rw [List.length_cons] at h; omega)

/-- The empty expansion has no characters to take. -/
theorem substringChars_nil (n start : Nat) : substringChars start n "" = "" := by
  simp [substringChars]

/-- Starting at `0` and taking the whole length returns the string. -/
theorem substringChars_self (s : String) : substringChars 0 s.length s = s := by
  unfold substringChars
  rw [List.drop_zero]
  have hle : s.toList.length ≤ s.length := by
    rw [String.length_toList]; exact Nat.le_refl _
  rw [List.take_of_length_le hle]
  exact String.ofList_toList

/-- Offset `0` with no length is the whole string. -/
theorem substringOf_zero_none (s : String) : substringOf 0 none s = some s.toUTF8.toList := by
  have h0 : ¬ ((0 : Int) < 0) := by omega
  have hlen : ¬ ((s.length : Int) < 0) := by omega
  simp only [substringOf, if_neg h0, if_neg hlen]
  have e1 : (Int.toNat (0 : Int)) = 0 := rfl
  rw [e1, substringChars_self]

/-- An offset at or past the end, with no length, is empty. -/
theorem substringOf_past_end (s : String) {off : Int} (h : (s.length : Int) ≤ off) :
    substringOf off none s = some [] := by
  have ho : ¬ (off < 0) := by omega
  simp only [substringOf, if_neg ho]
  by_cases hlt : (s.length : Int) < off
  · rw [if_pos hlt]
  · have hnot : ¬ ((s.length : Int) < off) := hlt
    rw [if_neg hnot]
    have hd : s.toList.drop off.toNat = [] := by
      have hle : s.toList.length ≤ off.toNat := by
        rw [String.length_toList]; omega
      exact drop_nil_of_length_le s.toList hle
    simp [substringChars, hd]

/-- A start past the end is empty even with a negative length: the
start check precedes the end check, as in `${X:100:-1}`. -/
theorem substringOf_past_end_neg_length (s : String) {off l : Int}
    (h : (s.length : Int) < off) (_hl : l < 0) :
    substringOf off (some l) s = some [] := by
  have ho : ¬ (off < 0) := by omega
  simp only [substringOf, if_neg ho, if_pos h]

/-- An empty bound is `0`, matching Bash's blank offset. -/
theorem intBound?_empty : intBound? [] = some 0 := by
  simp only [intBound?]
  rw [show String.fromUTF8? ([] : List UInt8).toByteArray = some "" by decide]
  simp [trimBoundWs]

/-- An unsigned bound whose first character is not bound whitespace
or a sign is the `parseNumber` constant, unwrapped only by the
grammar itself: `intBound?` delegates to the arithmetic-constant
reader, so hex, `base#digits`, octal and wrapping all agree with
`$((...))` literals. -/
theorem intBound?_of_head {bs : List UInt8} {src digits : String} {c : Char} {rest : List Char}
    (hdec : String.fromUTF8? bs.toByteArray = some src)
    (hsrc : src.toList = c :: rest)
    (hc : isBoundWs c = false) (hcNeg : c ≠ '-') (hcPos : c ≠ '+')
    (ht : trimBoundWs (String.ofList (c :: rest)) = digits)
    (htrim : trimBoundWs digits = digits) (hne : digits ≠ "") :
    intBound? bs = parseNumber digits := by
  simp only [intBound?, hdec]
  have hne' : ¬ (src.toList.dropWhile isBoundWs).isEmpty := by
    rw [hsrc]; simp [List.dropWhile, hc]
  rw [if_neg hne', hsrc]
  have h1 : (c == '-') = false := by simp [hcNeg]
  have h2 : (c == '+') = false := by simp [hcPos]
  have hne2 : digits.isEmpty = false := by
    cases h : digits.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hne
  show (if (c == '-') = true then (signedBound? rest).map fun v => wrap64 (-v)
    else if (c == '+') = true then signedBound? rest
    else if isBoundWs c = true then signedBound? rest
    else if (trimBoundWs (String.ofList (c :: rest))).isEmpty = true then none
    else parseNumber (trimBoundWs (String.ofList (c :: rest)))) = parseNumber digits
  rw [h1, h2, hc, ht, hne2]
  simp only [Bool.false_eq_true, if_false]

/-- `parseNumber "1"`: the single-digit decimal constant behind the
sign-folding facts below. Proved by unfolding, as `parseNumber`'s
string-level match does not reduce by computation. -/
theorem parseNumber_one_bound : parseNumber "1" = some 1 := by
  have hsplit : "1".splitOn "#" = ["1"] := by
    show "1".splitOnAux "#" 0 0 0 [] = ["1"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "1" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "1" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "1".splitOnAux "#" 0 (String.Pos.Raw.next "1" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["1"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "1" (String.Pos.Raw.next "1" (String.Pos.Raw.unoffsetBy 0 0)) = true from rfl]
    show [String.Pos.Raw.extract "1" 0 (String.Pos.Raw.next "1" (String.Pos.Raw.unoffsetBy 0 0))].reverse = ["1"]
    rw [show String.Pos.Raw.extract "1" 0 (String.Pos.Raw.next "1" (String.Pos.Raw.unoffsetBy 0 0)) = "1" from rfl]
    rfl
  have h1 : ("1".startsWith "0x" || "1".startsWith "0X") = false := by simp
  have h2 : ("1".length ≥ 2 && "1".startsWith "0") = false := by simp
  have hlist : "1".toList = ['1'] := rfl
  have hd : digitValue 10 '1' = some 1 := by unfold digitValue; decide
  have hl : digitValueList 10 0 ['1'] = some 1 := by
    show (match digitValue 10 '1' with
      | some d => if d < 10 then digitValueList 10 (0 * 10 + d) [] else none
      | none => none) = some 1
    rw [hd]
    show (if (1 : Int) < 10 then digitValueList 10 (0 * 10 + 1) [] else none) = some 1
    rw [show (0 : Int) * 10 + 1 = 1 from rfl]
    show (if (1 : Int) < 10 then some 1 else none) = some 1
    decide
  unfold parseNumber
  rw [hsplit]
  show (if "1".startsWith "0x" || "1".startsWith "0X" then
        let ds := "1".drop 2
        if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
      else if "1".length ≥ 2 && "1".startsWith "0" then
        (digitValueList 8 0 "1".toList).map wrap64
      else (digitValueList 10 0 "1".toList).map wrap64) = some 1
  rw [h1, h2, hlist, hl]
  show some (wrap64 1) = some 1
  rw [wrap64_of_range (by decide) (by decide)]

/-- `parseNumber "2"`, as above. -/
theorem parseNumber_two_bound : parseNumber "2" = some 2 := by
  have hsplit : "2".splitOn "#" = ["2"] := by
    show "2".splitOnAux "#" 0 0 0 [] = ["2"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "2" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "2" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "2".splitOnAux "#" 0 (String.Pos.Raw.next "2" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["2"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "2" (String.Pos.Raw.next "2" (String.Pos.Raw.unoffsetBy 0 0)) = true from rfl]
    show [String.Pos.Raw.extract "2" 0 (String.Pos.Raw.next "2" (String.Pos.Raw.unoffsetBy 0 0))].reverse = ["2"]
    rw [show String.Pos.Raw.extract "2" 0 (String.Pos.Raw.next "2" (String.Pos.Raw.unoffsetBy 0 0)) = "2" from rfl]
    rfl
  have h1 : ("2".startsWith "0x" || "2".startsWith "0X") = false := by simp
  have h2 : ("2".length ≥ 2 && "2".startsWith "0") = false := by simp
  have hlist : "2".toList = ['2'] := rfl
  have hd : digitValue 10 '2' = some 2 := by unfold digitValue; decide
  have hl : digitValueList 10 0 ['2'] = some 2 := by
    show (match digitValue 10 '2' with
      | some d => if d < 10 then digitValueList 10 (0 * 10 + d) [] else none
      | none => none) = some 2
    rw [hd]
    show (if (2 : Int) < 10 then digitValueList 10 (0 * 10 + 2) [] else none) = some 2
    rw [show (0 : Int) * 10 + 2 = 2 from rfl]
    show (if (2 : Int) < 10 then some 2 else none) = some 2
    decide
  unfold parseNumber
  rw [hsplit]
  show (if "2".startsWith "0x" || "2".startsWith "0X" then
        let ds := "2".drop 2
        if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
      else if "2".length ≥ 2 && "2".startsWith "0" then
        (digitValueList 8 0 "2".toList).map wrap64
      else (digitValueList 10 0 "2".toList).map wrap64) = some 2
  rw [h1, h2, hlist, hl]
  show some (wrap64 2) = some 2
  rw [wrap64_of_range (by decide) (by decide)]

/-- Repeated unary signs fold over the constant, with whitespace
between signs allowed: `--1` and `- -1` are `1`, `+-1` and `-+1`
are `-1`, and `++1` is `1`. -/
theorem signedBound?_signs :
    signedBound? "---1".toList = some (-1) ∧
    signedBound? "--1".toList = some 1 ∧
    signedBound? "- -1".toList = some 1 ∧
    signedBound? "+-1".toList = some (-1) ∧
    signedBound? "-+1".toList = some (-1) ∧
    signedBound? "++1".toList = some 1 ∧
    signedBound? " - 2 ".toList = some (-2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [signedBound?, trimBoundWs, isBoundWs, parseNumber_one_bound]
    rw [wrap64_of_range (by decide) (by decide)]
    rw [wrap64_of_range (by decide) (by decide)]
    rw [wrap64_of_range (by decide) (by decide)]
    decide
  · simp [signedBound?, trimBoundWs, isBoundWs, parseNumber_one_bound]
    rw [wrap64_of_range (by decide) (by decide)]
    rw [wrap64_of_range (by decide) (by decide)]
    decide
  · simp [signedBound?, trimBoundWs, isBoundWs, parseNumber_one_bound]
    rw [wrap64_of_range (by decide) (by decide)]
    rw [wrap64_of_range (by decide) (by decide)]
    decide
  · simp [signedBound?, trimBoundWs, isBoundWs, parseNumber_one_bound]
    rw [wrap64_of_range (by decide) (by decide)]
  · simp [signedBound?, trimBoundWs, isBoundWs, parseNumber_one_bound]
    rw [wrap64_of_range (by decide) (by decide)]
  · simp [signedBound?, trimBoundWs, isBoundWs, parseNumber_one_bound]
  · simp [signedBound?, trimBoundWs, isBoundWs, parseNumber_two_bound]
    rw [wrap64_of_range (by decide) (by decide)]

/-- A lone sign, or a sign followed only by whitespace, has no
constant and rejects. -/
theorem signedBound?_lone_sign :
    signedBound? "-".toList = none ∧ signedBound? "+".toList = none ∧
    signedBound? "- ".toList = none ∧ signedBound? " -".toList = none := by
  exact ⟨by simp [signedBound?], by simp [signedBound?],
    by simp [signedBound?, isBoundWs],
    by simp [signedBound?, isBoundWs]⟩

/-- Bound whitespace is exactly space, tab and newline: `trimBoundWs`
strips those from both ends and leaves a carriage return, vertical
tab or form feed in place, so `intBound?` rejects a bound that
begins or ends with one (and `intBound?_of_trimmed` then applies
only to the trimmed constant). -/
theorem trimBoundWs_whitespace :
    trimBoundWs "\t1" = "1" ∧ trimBoundWs "\n-1" = "-1" ∧
    trimBoundWs "-1\t" = "-1" ∧ trimBoundWs "\t\n " = "" ∧
    trimBoundWs "\r1" = "\r1" ∧ trimBoundWs "1\r" = "1\r" ∧
    trimBoundWs "1" = "1" ∧ trimBoundWs "1" = "1" ∧
    trimBoundWs "\r" = "\r" ∧ trimBoundWs "1 2" = "1 2" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- `${X:}` is a bad substitution in Bash, so an empty offset without
a length is rejected by `boundsOk`. -/
theorem boundsOk_empty_offset_none : boundsOk [] none = false := by
  simp [boundsOk]

/-- An empty offset before a length reads as `0`, so `boundsOk`
accepts any length parts: the length's quoting is judged only after
the start is found inside the value. -/
theorem boundsOk_empty_offset_some (ps : List WordPart) :
    boundsOk [] (some ps) = true := by
  simp [boundsOk, lengthBoundOk]

/-- A single-quoted length part makes `lengthOk` false: Bash keeps
the quotes in the bound and reports an arithmetic error. -/
theorem lengthOk_singleQuoted (b : ByteArray) :
    lengthOk (.singleQuoted b :: []) = false := by
  simp [lengthOk, lengthBoundOk, boundPartsOk, isLengthPart]

/-- A plain named scalar length `${#NAME}` is a valid offset bound:
its character count is a decimal constant. -/
theorem boundsOk_length_offset (name : ByteArray) :
    boundsOk [.parameter (.braced false (.variable name none) .length)] none =
      true := by
  simp [boundsOk, lengthBoundOk, isLengthPart]

/-- A plain named scalar length `${#NAME}` is a valid length bound. -/
theorem lengthOk_length (name : ByteArray) :
    lengthOk [.parameter (.braced false (.variable name none) .length)] = true := by
  simp [lengthOk, lengthBoundOk, isLengthPart]

/-- A subscripted length `${#NAME[i]}` is not a valid bound: the
model carries no array elements, so it fails closed. -/
theorem lengthOk_length_subscript (name : ByteArray) (i : List WordPart) :
    lengthOk [.parameter (.braced false (.variable name (some (.index i))) .length)] =
      false := by
  simp [lengthOk, lengthBoundOk, isLengthPart, boundPartsOk]

/-- An indirect length `${!NAME}` is not a valid bound. -/
theorem boundsOk_length_indirect (name : ByteArray) :
    boundsOk [.parameter (.braced true (.variable name none) .length)] none = false := by
  simp [boundsOk, lengthBoundOk, isLengthPart, boundPartsOk]

/-- A command substitution bound fails closed, with or without a
length part. -/
theorem lengthOk_length_command :
    lengthOk [.command .backquote ⟨[], none⟩] = false := by
  simp [lengthOk, lengthBoundOk, isLengthPart, boundPartsOk]

end BashLean.Semantics
