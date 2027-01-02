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

/-- Trim spaces from both ends of a string, by character list. -/
def trimSpaces (s : String) : String :=
  String.ofList ((s.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ' ') |>.reverse)

/-- Whether a bound's expanded bytes are a statically determined integer
constant: after trimming surrounding spaces, an optional sign, then
spaces again, then an integer constant read by `parseNumber` — decimal,
leading-zero octal, `0x`/`0X` hex, or `base#digits` — and wrapped into
signed 64 bits, as in arithmetic expansion. Empty or all-space bounds
are zero, matching Bash's arithmetic reading of a blank offset. A
digit too large for its base, a base outside `2..64`, a `base#` with
no digits, or any other shape (operators, names, quotes, backslashes)
is dynamic. -/
def intBound? (bs : List UInt8) : Option Int :=
  match String.fromUTF8? bs.toByteArray with
  | none => none
  | some src =>
    let trimmed := trimSpaces src
    if trimmed.isEmpty then some 0
    else
      let (neg, rest) :=
        if trimmed.startsWith "-" then (true, String.ofList (trimmed.toList.drop 1))
        else if trimmed.startsWith "+" then (false, String.ofList (trimmed.toList.drop 1))
        else (false, trimmed)
      let digits := trimSpaces rest
      if digits.isEmpty then none
      else (parseNumber digits).map fun v => if neg then wrap64 (-v) else v

/-- Take `n` characters from the front of a string, by character list. -/
def takeChars (n : Nat) (s : String) : String := String.ofList (s.toList.take n)

/-- The substring of `s` starting at character `start` and taking at
most `n` characters, by character list. -/
def substringChars (start n : Nat) (s : String) : String :=
  String.ofList (s.toList.drop start |>.take n)

/-- The character start of `${NAME:off}` in `v`: `off` from the front,
or `v.length + off` for a negative offset. -/
def substringStart (off : Int) (v : String) : Int :=
  if off < 0 then (v.length : Int) + off else off

/-- The substring of `v` for already-parsed bounds, or `none` on Bash's
error. A start before the value, or a start strictly past the end of
the value, is empty before any length check: Bash reports neither a
bad length nor an end before the start in either case. With no length
the end is the value length; a negative length ends at `v.length +
len`; an end before the start is an error. -/
def substringOf (off : Int) (len : Option Int) (v : String) : Option (List UInt8) :=
  let start := substringStart off v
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
  unfold substringOf substringStart
  have hlen : ¬ ((s.length : Int) < 0) := by omega
  simp [hlen, substringChars_self]

/-- An offset at or past the end, with no length, is empty. -/
theorem substringOf_past_end (s : String) {off : Int} (h : (s.length : Int) ≤ off) :
    substringOf off none s = some [] := by
  have ho : ¬ (off < 0) := by omega
  have hstart : substringStart off s = off := by simp [substringStart, ho]
  by_cases hlt : (s.length : Int) < off
  · have hcond : (substringStart off s < 0 || (s.length : Int) < substringStart off s) = true := by
      simp [hstart, hlt]
    simp [substringOf, hcond]
  · have heq : off = (s.length : Int) := by omega
    have hcond : (substringStart off s < 0 || (s.length : Int) < substringStart off s) = false := by
      rw [hstart, heq]
      simp [substringStart, ho]
    have hd : s.toList.drop off.toNat = [] := by
      have hle : s.toList.length ≤ off.toNat := by
        rw [String.length_toList]; omega
      exact drop_nil_of_length_le s.toList hle
    simp only [substringOf, hcond, hstart]
    simp [substringChars, hd]

/-- A start strictly past the end is empty even with a length, before
the length is read: `${X:6:-1}` and `${X:6:08}` on `hello` both give
the empty word in Bash, while `${X:5:-1}` and `${X:5:08}` error. The
start must be strictly past the end; a start at the end still checks
the length, as `${X:5:-1}` shows. -/
theorem substringOf_past_end_some (s : String) {off : Int} {l : Int}
    (h : (s.length : Int) < off) : substringOf off (some l) s = some [] := by
  have ho : ¬ (off < 0) := by omega
  have hstart : substringStart off s = off := by simp [substringStart, ho]
  have hcond : (substringStart off s < 0 || (s.length : Int) < substringStart off s) = true := by
    simp [hstart, h]
  simp [substringOf, hcond]

/-- An empty bound is `0`, matching Bash's blank offset. -/
theorem intBound?_empty : intBound? [] = some 0 := by
  simp only [intBound?]
  rw [show String.fromUTF8? ([] : List UInt8).toByteArray = some "" by decide]
  simp [trimSpaces]

/-- An unsigned bound is the `parseNumber` constant, unwrapped only by
the grammar itself: `intBound?` delegates to the arithmetic-constant
reader, so hex, `base#digits`, octal and wrapping all agree with
`$((...))` literals. -/
theorem intBound?_of_trimmed {bs : List UInt8} {src digits : String}
    (hdec : String.fromUTF8? bs.toByteArray = some src)
    (ht : trimSpaces src = digits) (htrim : trimSpaces digits = digits)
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
