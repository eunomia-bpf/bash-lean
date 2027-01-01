import BashLean.Parser.Parser

/-!
# Substring bounds

The pure character arithmetic behind `${NAME:offset[:length]}`: reading a
statically determined bound as an integer and cutting a string by
character position. These helpers depend on nothing but `String`, `Int`
and `List`; `BashLean.Semantics.StaticWord` wires them into word
expansion.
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

/-- Are these bounds free of quoting, with an offset present? Bash accepts
an empty offset only before a length. -/
def boundsOk (offset : List WordPart) (length : Option (List WordPart)) : Bool :=
  boundPartsOk offset && match length with
    | none => !offset.isEmpty
    | some ps => boundPartsOk ps

/-- Whether a bound's expanded bytes are a statically determined integer:
after trimming surrounding spaces, an optional sign followed by digits.
A leading zero with more digits reads as octal, as in Bash arithmetic,
and an 8 or 9 there is an error. Empty or all-space bounds are zero,
matching Bash's arithmetic reading of a blank offset. Hex, arithmetic
operators, names, quotes and backslashes are dynamic. So is a magnitude
of `2 ^ 63` or more, which overflows in Bash. -/
def intBound? (bs : List UInt8) : Option Int :=
  let trimmed := (bs.dropWhile (· == 32)).reverse.dropWhile (· == 32) |>.reverse
  match trimmed with
  | [] => some 0
  | b :: rest =>
    let (neg, digits) := if b == 43 || b == 45 then (b == 45, rest) else (false, b :: rest)
    if !digits.isEmpty && (digits.head? == some 48 && digits.length > 1 →
        digits.all (fun d => 48 ≤ d && d ≤ 55)) &&
        digits.all (fun d => 48 ≤ d && d ≤ 57) then
      let base := if digits.head? == some 48 && digits.length > 1 then 8 else 10
      let mag := digits.foldl (fun acc d => acc * base + (d.toNat - 48 : Nat)) 0
      if mag < 2 ^ 63 then some (if neg then -((mag : Int)) else (mag : Int)) else none
    else none

/-- Take `n` characters from the front of a string, by character list. -/
def takeChars (n : Nat) (s : String) : String := String.ofList (s.toList.take n)

/-- The substring of `s` starting at character `start` and taking at
most `n` characters, by character list. -/
def substringChars (start n : Nat) (s : String) : String :=
  String.ofList (s.toList.drop start |>.take n)

/-- The substring of `v` for already-parsed bounds, or `none` on Bash's
error. The start is `off` from the front, or `v.length + off` for a
negative offset; a negative start is empty before any end check. With
no length the end is the value length; a negative length ends at
`v.length + len`; an end before the start is an error. -/
def substringOf (off : Int) (len : Option Int) (v : String) : Option (List UInt8) :=
  let start := if off < 0 then (v.length : Int) + off else off
  if start < 0 then some []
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
  simp only [substringOf, if_neg h0]
  have e1 : (Int.toNat (0 : Int)) = 0 := rfl
  rw [e1, substringChars_self]

/-- An offset at or past the end, with no length, is empty. -/
theorem substringOf_past_end (s : String) {off : Int} (h : (s.length : Int) ≤ off) :
    substringOf off none s = some [] := by
  have ho : ¬ (off < 0) := by omega
  simp only [substringOf, if_neg ho]
  have hd : s.toList.drop off.toNat = [] := by
    have hle : s.toList.length ≤ off.toNat := by
      rw [String.length_toList]; omega
    exact drop_nil_of_length_le s.toList hle
  simp [substringChars, hd]

end BashLean.Semantics
