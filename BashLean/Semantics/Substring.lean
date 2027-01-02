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

/-- Whether a bound's expanded bytes are a statically determined integer
constant: after trimming bound whitespace (space, tab, newline), an
optional sign, then bound whitespace again, then an integer constant
read by `parseNumber` — decimal, leading-zero octal, `0x`/`0X` hex,
or `base#digits` — and trailing bound whitespace, wrapped into signed
64 bits, as in arithmetic expansion. Empty or all-whitespace bounds
are zero, matching Bash's arithmetic reading of a blank offset. A
digit too large for its base, a base outside `2..64`, a `base#` with
no digits, whitespace between digits, or any other shape (operators,
names, quotes, backslashes) is dynamic. -/
def intBound? (bs : List UInt8) : Option Int :=
  match String.fromUTF8? bs.toByteArray with
  | none => none
  | some src =>
    let trimmed := trimBoundWs src
    if trimmed.isEmpty then some 0
    else
      let (neg, rest) :=
        if trimmed.startsWith "-" then (true, String.ofList (trimmed.toList.drop 1))
        else if trimmed.startsWith "+" then (false, String.ofList (trimmed.toList.drop 1))
        else (false, trimmed)
      let digits := trimBoundWs rest
      if digits.isEmpty then none
      else (parseNumber digits).map fun v => if neg then wrap64 (-v) else v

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

/-- The start position of a substring bound, as `substringOf` computes
it: `off` from the front, or `v.length + off` for a negative offset. -/
def substringStart (off : Int) (v : String) : Int :=
  if off < 0 then (v.length : Int) + off else off

/-- Whether a start is strictly past the end of the value. The
equality case is not out of range: `${X:5:08}` on `hello` reads the
length and rejects, while `${X:6:2}` prints empty. -/
def startPastEnd (off : Int) (v : String) : Bool :=
  (v.length : Int) < substringStart off v

/-- Whether a start falls outside the value, so a length bound need
not be read at all: Bash prints empty for `${X:100:08}` and
`${X: -6:08}` without reporting the invalid octal length, while
`${X:5:08}` (start at the end) does report it. The length parts
are expanded only when the start lies in `0..v.length`. -/
def lengthSkipped (off : Int) (v : String) : Bool :=
  substringStart off v < 0 || startPastEnd off v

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

/-- A strictly past-end start is empty for any already-parsed length:
the start check precedes the end check, so a negative length cannot
produce the end-before-start error. -/
theorem substringOf_past_end_some (s : String) {off l : Int}
    (h : (s.length : Int) < off) :
    substringOf off (some l) s = some [] := by
  have ho : ¬ (off < 0) := by omega
  simp only [substringOf, if_neg ho, if_pos h]

/-- Equality of the start with the value length is not past the end:
`${X:5:08}` must read the length and reject, unlike `${X:6:2}`. -/
theorem startPastEnd_eq_length (s : String) {off : Int} (h : (s.length : Int) = off) :
    startPastEnd off s = false := by
  have hge : 0 ≤ off := by
    have hlen : (0 : Int) ≤ s.length := by exact_mod_cast Nat.zero_le _
    omega
  simp only [startPastEnd, substringStart, if_neg (by omega : ¬ off < 0), decide_eq_false_iff_not]
  omega

/-- A negative offset whose start is inside the value is not past the
end, so its length is read: `${X: -6:08}` reports the invalid octal. -/
theorem startPastEnd_neg_inside (s : String) {off : Int} (h : 0 ≤ (s.length : Int) + off)
    (ho : off < 0) : startPastEnd off s = false := by
  simp only [startPastEnd, substringStart, if_pos ho, decide_eq_false_iff_not]
  omega

/-- The length bound is skipped exactly when the start falls outside
the value: strictly past the end, or before the value. Equality of
the start with the value length reads the length. -/
theorem lengthSkipped_iff (off : Int) (s : String) :
    lengthSkipped off s = true ↔
      substringStart off s < 0 ∨ (s.length : Int) < substringStart off s := by
  simp only [lengthSkipped, startPastEnd, Bool.or_eq_true, decide_eq_true_eq]

/-- An empty bound is `0`, matching Bash's blank offset. -/
theorem intBound?_empty : intBound? [] = some 0 := by
  simp only [intBound?]
  rw [show String.fromUTF8? ([] : List UInt8).toByteArray = some "" by decide]
  simp [trimBoundWs]

/-- An unsigned bound is the `parseNumber` constant, unwrapped only by
the grammar itself: `intBound?` delegates to the arithmetic-constant
reader, so hex, `base#digits`, octal and wrapping all agree with
`$((...))` literals. -/
theorem intBound?_of_trimmed {bs : List UInt8} {src digits : String}
    (hdec : String.fromUTF8? bs.toByteArray = some src)
    (ht : trimBoundWs src = digits) (htrim : trimBoundWs digits = digits)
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
depends only on the length. -/
theorem boundsOk_empty_offset_some (ps : List WordPart) :
    boundsOk [] (some ps) = boundPartsOk ps := by
  unfold boundsOk
  simp [boundPartsOk]

end BashLean.Semantics
