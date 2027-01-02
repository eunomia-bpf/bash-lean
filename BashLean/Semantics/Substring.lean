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

/-- Are these bounds free of quoting? An empty offset reads as `0` in
Bash only before a length: `${X::2}` is valid but `${X:}` is a bad
substitution. -/
def boundsOk (offset : List WordPart) (length : Option (List WordPart)) : Bool :=
  boundPartsOk offset && match length with
    | none => !offset.isEmpty
    | some ps => boundPartsOk ps

/-- Whether `c` is a blank Bash's arithmetic reader skips around a
bound: space, tab, or newline. A carriage return, vertical tab and
form feed are not blanks there, so they reject the bound. -/
def isArithBlank (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n'

/-- Drop leading arithmetic blanks from a character list. -/
def dropArithBlanks : List Char → List Char
  | [] => []
  | c :: cs => if isArithBlank c then dropArithBlanks cs else c :: cs

/-- Trim arithmetic blanks from both ends of a string: drop leading
blanks, then drop trailing blanks by reversing, dropping, reversing. -/
def trimArithBlanks (s : String) : String :=
  let cs := dropArithBlanks s.toList
  let cs' := dropArithBlanks cs.reverse
  String.ofList cs'.reverse

/-- Whether a bound's expanded bytes are a statically determined integer
constant: after trimming surrounding blanks, an optional sign, then
blanks again, then an integer constant read by `parseNumber` — decimal,
leading-zero octal, `0x`/`0X` hex, or `base#digits` — and wrapped into
signed 64 bits, as in arithmetic expansion. A blank here is space, tab
or newline only; a carriage return, vertical tab or form feed rejects
the bound, as does whitespace between digits. Empty or all-blank
bounds are zero, matching Bash's arithmetic reading of a blank offset.
A digit too large for its base, a base outside `2..64`, a `base#` with
no digits, or any other shape (operators, names, quotes, backslashes)
is dynamic. -/
def intBound? (bs : List UInt8) : Option Int :=
  match String.fromUTF8? bs.toByteArray with
  | none => none
  | some src =>
    let trimmed := trimArithBlanks src
    if trimmed.isEmpty then some 0
    else
      let (neg, rest) :=
        if trimmed.startsWith "-" then (true, String.ofList (trimmed.toList.drop 1))
        else if trimmed.startsWith "+" then (false, String.ofList (trimmed.toList.drop 1))
        else (false, trimmed)
      let digits := trimArithBlanks rest
      if digits.isEmpty then none
      else (parseNumber digits).map fun v => if neg then wrap64 (-v) else v

/-- Take `n` characters from the front of a string, by character list. -/
def takeChars (n : Nat) (s : String) : String := String.ofList (s.toList.take n)

/-- The substring of `s` starting at character `start` and taking at
most `n` characters, by character list. -/
def substringChars (start n : Nat) (s : String) : String :=
  String.ofList (s.toList.drop start |>.take n)

/-- The start position of a substring, as an `Int`: `off` from the front,
or `v.length + off` for a negative offset. -/
def startOf (off : Int) (v : String) : Int :=
  if off < 0 then (v.length : Int) + off else off

/-- The substring of `v` for already-parsed bounds, or `none` on Bash's
error. A start strictly past the end of `v`, or before its start,
expands to empty without reading the length, so a malformed length
is not reported there. Otherwise, with no length the end is the
value length; a negative length ends at `v.length + len`; an end
before the start is an error. -/
def substringOf (off : Int) (len : Option Int) (v : String) : Option (List UInt8) :=
  let start := startOf off v
  if start < 0 || (v.length : Int) < start then some []
  else match len with
    | none => some (substringChars start.toNat v.length v).toUTF8.toList
    | some l =>
      let stop := if l < 0 then (v.length : Int) + l else start + l
      if stop < start then none
      else some (substringChars start.toNat (stop - start).toNat v).toUTF8.toList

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
  have h0 : ¬ (startOf 0 s < 0 || (s.length : Int) < startOf 0 s) := by
    simp [startOf]
  simp only [substringOf, if_neg h0]
  have e1 : (Int.toNat (startOf 0 s)) = 0 := rfl
  rw [e1, substringChars_self]

/-- An offset at or past the end, with no length, is empty. -/
theorem substringOf_past_end (s : String) {off : Int} (h : (s.length : Int) ≤ off) :
    substringOf off none s = some [] := by
  have ho : ¬ (off < 0) := by omega
  by_cases hlt : (s.length : Int) < off
  · have hcond : startOf off s < 0 || (s.length : Int) < startOf off s := by
      simp [startOf, ho, hlt]
    simp [substringOf, hcond]
  · have hEq : (s.length : Int) = off := by omega
    have hcond : ¬ (startOf off s < 0 || (s.length : Int) < startOf off s) := by
      simp [startOf, ho, hEq]
    simp only [substringOf, if_neg hcond]
    have hstart : startOf off s = off := by simp [startOf, ho]
    rw [hstart]
    have hd : s.toList.drop off.toNat = [] := by
      have hle : s.toList.length ≤ off.toNat := by
        rw [String.length_toList]; omega
      exact drop_nil_of_length_le s.toList hle
    simp [substringChars, hd]

/-- A start strictly past the end expands to empty for any length,
including a malformed one the caller would otherwise report. -/
theorem substringOf_strictly_past_end (s : String) {off len : Int}
    (h : (s.length : Int) < off) : substringOf off (some len) s = some [] := by
  have hcond : startOf off s < 0 || (s.length : Int) < startOf off s := by
    simp [startOf, show ¬ (off < 0) by omega, h]
  simp [substringOf, hcond]

/-- A start strictly past the end expands to empty even with no length. -/
theorem substringOf_strictly_past_end_none (s : String) {off : Int}
    (h : (s.length : Int) < off) : substringOf off none s = some [] := by
  have hcond : startOf off s < 0 || (s.length : Int) < startOf off s := by
    simp [startOf, show ¬ (off < 0) by omega, h]
  simp [substringOf, hcond]

/-- A start at the end is not out of range: a negative length is still
checked against the start and rejects, unlike a start past the end. -/
theorem substringOf_at_end_negative_length (s : String) {len : Int}
    (h : len < 0) : substringOf s.length (some len) s = none := by
  have hcond : ¬ (startOf s.length s < 0 || (s.length : Int) < startOf s.length s) := by
    simp [startOf, show ¬ ((s.length : Int) < 0) by omega]
  simp only [substringOf, if_neg hcond]
  have hstart : startOf (s.length : Int) s = (s.length : Int) := by
    simp [startOf, show ¬ ((s.length : Int) < 0) by omega]
  rw [hstart]
  simp [h, show (s.length : Int) + len < (s.length : Int) by omega]

/-- A start before the value expands to empty for any length. -/
theorem substringOf_before_start (s : String) {off len : Int}
    (h : (s.length : Int) + off < 0) : substringOf off (some len) s = some [] := by
  have hcond : startOf off s < 0 || (s.length : Int) < startOf off s := by
    simp [startOf, show off < 0 by omega, h]
  simp [substringOf, hcond]

/-- An empty bound is `0`, matching Bash's blank offset. -/
theorem intBound?_empty : intBound? [] = some 0 := by
  simp only [intBound?]
  rw [show String.fromUTF8? ([] : List UInt8).toByteArray = some "" by decide]
  simp [trimArithBlanks, dropArithBlanks]

/-- An unsigned bound is the `parseNumber` constant, unwrapped only by
the grammar itself: `intBound?` delegates to the arithmetic-constant
reader, so hex, `base#digits`, octal and wrapping all agree with
`$((...))` literals. -/
theorem intBound?_of_trimmed {bs : List UInt8} {src digits : String}
    (hdec : String.fromUTF8? bs.toByteArray = some src)
    (ht : trimArithBlanks src = digits) (htrim : trimArithBlanks digits = digits)
    (hne : digits ≠ "")
    (hsign : !digits.startsWith "-" && !digits.startsWith "+") :
    intBound? bs = parseNumber digits := by
  simp only [intBound?, hdec, ht]
  have h1 : digits.startsWith "-" = false := by
    have h := hsign
    simp only [Bool.and_eq_true] at h
    cases hb : digits.startsWith "-" <;> simp_all
  have h2 : digits.startsWith "+" = false := by
    have h := hsign
    simp only [Bool.and_eq_true] at h
    cases hb : digits.startsWith "+" <;> simp_all
  rw [h1, h2]
  simp [htrim, hne]

/-- `${X:}` is a bad substitution in Bash, so an empty offset without
a length is rejected by `boundsOk`. -/
theorem boundsOk_empty_offset_none : boundsOk [] none = false := by
  simp [boundsOk]

/-- An empty offset before a length reads as `0`, so `boundsOk`
depends only on the length. -/
theorem boundsOk_empty_offset_some (ps : List WordPart) :
    boundsOk [] (some ps) = boundPartsOk ps := by
  unfold boundsOk
  simp [boundPartsOk]

end BashLean.Semantics
