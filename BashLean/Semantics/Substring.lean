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

/-- Whitespace inside a statically determined bound: space, tab,
newline and carriage return. These may appear before the digits and
after a sign, and after the digits. A vertical tab is never bound
whitespace. -/
def isBoundWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Whitespace allowed before a bound's sign or digits: the bound
whitespace plus form feed, which Bash accepts only in the leading
position, never after a sign or after the digits. -/
def isBoundLeadingWs (c : Char) : Bool := isBoundWs c || c == '\u000C'

/-- Drop leading bound whitespace, including a leading form feed. -/
def trimBoundLeading (s : String) : String :=
  String.ofList (s.toList.dropWhile isBoundLeadingWs)

/-- Trim bound whitespace from both ends, leaving any form feed. -/
def trimBoundWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile isBoundWs).reverse.dropWhile isBoundWs |>.reverse)

/-- Whether a bound's expanded bytes are a statically determined integer
constant: after dropping leading whitespace (including a leading form
feed), an optional sign, then bound whitespace again, then an integer
constant read by `parseNumber` — decimal, leading-zero octal, `0x`/`0X`
hex, or `base#digits` — and trailing bound whitespace, wrapped into
signed 64 bits, as in arithmetic expansion. Whitespace is space, tab,
newline or carriage return, except that a form feed is accepted only
before the sign or digits; a vertical tab is never accepted. Empty or
all-whitespace bounds are zero, matching Bash's arithmetic reading of
a blank offset. A digit too large for its base, a base outside `2..64`,
a `base#` with no digits, whitespace between digits, or any other
shape (operators, names, quotes, backslashes) is dynamic. -/
def intBound? (bs : List UInt8) : Option Int :=
  match String.fromUTF8? bs.toByteArray with
  | none => none
  | some src =>
    let trimmed := trimBoundLeading src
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
negative offset; a negative start, or a start strictly past the end,
is empty before any end check. With no length the end is the value
length; a negative length ends at `v.length + len`; an end before
the start is an error. -/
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
  have hle : ¬ ((s.length : Int) < 0) := by omega
  simp only [substringOf, ite_eq_right h0, ite_eq_right hle]
  have e1 : (Int.toNat (0 : Int)) = 0 := rfl
  rw [e1, substringChars_self]

/-- An offset at or past the end, with no length, is empty. -/
theorem substringOf_past_end (s : String) {off : Int} (h : (s.length : Int) ≤ off) :
    substringOf off none s = some [] := by
  have ho : ¬ (off < 0) := by omega
  by_cases hgt : (s.length : Int) < off
  · simp only [substringOf, ite_eq_right ho, ite_eq_left hgt]
  · have heq : (s.length : Int) = off := by omega
    simp only [substringOf, ite_eq_right ho,
      ite_eq_right (by omega : ¬ (s.length : Int) < off)]
    have hd : s.toList.drop off.toNat = [] := by
      have hle : s.toList.length ≤ off.toNat := by
        rw [String.length_toList]; omega
      exact drop_nil_of_length_le s.toList hle
    simp [substringChars, hd]

/-- A start strictly past the end is empty for any already-parsed
length, without checking the end against the start. -/
theorem substringOf_past_end_some (s : String) {off l : Int}
    (h : (s.length : Int) < off) :
    substringOf off (some l) s = some [] := by
  have ho : ¬ (off < 0) := by omega
  simp only [substringOf, ite_eq_right ho, ite_eq_left h]

/-- A start before the value is empty for any already-parsed length. -/
theorem substringOf_start_neg (s : String) {off l : Int}
    (h : (if off < 0 then (s.length : Int) + off else off) < 0) :
    substringOf off (some l) s = some [] := by
  by_cases hneg : off < 0
  · rw [ite_eq_left hneg] at h
    simp only [substringOf, ite_eq_left hneg, ite_eq_left h]
  · rw [ite_eq_right hneg] at h
    omega

/-- A start before the value is empty with no length. -/
theorem substringOf_start_neg_none (s : String) {off : Int}
    (h : (if off < 0 then (s.length : Int) + off else off) < 0) :
    substringOf off none s = some [] := by
  by_cases hneg : off < 0
  · rw [ite_eq_left hneg] at h
    simp only [substringOf, ite_eq_left hneg, ite_eq_left h]
  · rw [ite_eq_right hneg] at h
    exact absurd h hneg

/-- A start strictly past the end is empty with no length. -/
theorem substringOf_start_past_none (s : String) {off : Int}
    (h : (s.length : Int) <
      (if off < 0 then (s.length : Int) + off else off)) :
    substringOf off none s = some [] := by
  by_cases hneg : off < 0
  · rw [ite_eq_left hneg] at h
    simp only [substringOf, ite_eq_left hneg,
      ite_eq_right (by omega : ¬ ((s.length : Int) + off < 0)), ite_eq_left h]
  · rw [ite_eq_right hneg] at h
    simp only [substringOf, ite_eq_right hneg, ite_eq_left h]

/-- A start strictly past the end is empty for any already-parsed
length, whether the offset was negative or not. -/
theorem substringOf_start_past (s : String) {off l : Int}
    (h : (s.length : Int) <
      (if off < 0 then (s.length : Int) + off else off)) :
    substringOf off (some l) s = some [] := by
  by_cases hneg : off < 0
  · rw [ite_eq_left hneg] at h
    simp only [substringOf, ite_eq_left hneg,
      ite_eq_right (by omega : ¬ ((s.length : Int) + off < 0)), ite_eq_left h]
  · rw [ite_eq_right hneg] at h
    simp only [substringOf, ite_eq_right hneg, ite_eq_left h]

/-- `dropWhile` keeps the whole list when no element matches. -/
theorem dropWhile_eq_self_of_not {p : Char → Bool} {l : List Char}
    (h : ∀ c ∈ l, p c = false) : l.dropWhile p = l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
      rw [List.dropWhile_cons, h c (by simp), if_neg (by simp)]

/-- Trimming bound whitespace leaves a string with no bound
whitespace unchanged: trimming preserves a valid constant's digits. -/
theorem trimBoundWs_of_no_ws {s : String}
    (h : ∀ c ∈ s.toList, isBoundWs c = false) :
    trimBoundWs s = s := by
  unfold trimBoundWs
  rw [dropWhile_eq_self_of_not h,
    dropWhile_eq_self_of_not (fun c hc =>
      h c (by
        have : c ∈ s.toList.reverse := hc
        rwa [List.mem_reverse] at this)),
    List.reverse_reverse]
  exact String.ofList_toList

/-- An empty bound is `0`, matching Bash's blank offset. -/
theorem intBound?_empty : intBound? [] = some 0 := by
  simp only [intBound?]
  rw [show String.fromUTF8? ([] : List UInt8).toByteArray = some "" by decide]
  simp [trimBoundLeading]

/-- An unsigned bound is the `parseNumber` constant, unwrapped only by
the grammar itself: `intBound?` delegates to the arithmetic-constant
reader, so hex, `base#digits`, octal and wrapping all agree with
`$((...))` literals. -/
theorem intBound?_of_trimmed {bs : List UInt8} {src digits : String}
    (hdec : String.fromUTF8? bs.toByteArray = some src)
    (ht : trimBoundLeading src = digits) (htrim : trimBoundWs digits = digits)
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
