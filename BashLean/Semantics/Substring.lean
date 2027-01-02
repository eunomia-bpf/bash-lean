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

/-- Whether a character is one of the blanks Bash accepts around a
substring bound: space, tab and newline. Carriage return, vertical
tab and form feed are not blanks here. -/
def isBoundBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n'

/-- Trim bound blanks from both ends of a string, by character list. -/
def trimBlanks (s : String) : String :=
  String.ofList ((s.toList.dropWhile isBoundBlank).reverse.dropWhile isBoundBlank |>.reverse)

/-- Whether a bound's expanded bytes are a statically determined integer
constant: after trimming surrounding blanks (space, tab, newline), an
optional sign, then blanks again, then an integer constant read by
`parseNumber` — decimal, leading-zero octal, `0x`/`0X` hex, or
`base#digits` — and wrapped into signed 64 bits, as in arithmetic
expansion. Empty or all-blank bounds are zero, matching Bash's
arithmetic reading of a blank offset. A carriage return, vertical
tab or form feed, a digit too large for its base, a base outside
`2..64`, a `base#` with no digits, or any other shape (operators,
names, quotes, backslashes, blanks between digits) is dynamic. -/
def intBound? (bs : List UInt8) : Option Int :=
  match String.fromUTF8? bs.toByteArray with
  | none => none
  | some src =>
    let trimmed := trimBlanks src
    if trimmed.isEmpty then some 0
    else
      let (neg, rest) :=
        if trimmed.startsWith "-" then (true, String.ofList (trimmed.toList.drop 1))
        else if trimmed.startsWith "+" then (false, String.ofList (trimmed.toList.drop 1))
        else (false, trimmed)
      let digits := trimBlanks rest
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
negative offset; a negative start is empty before any end check, and
so is a start strictly past the end of the value. With no length the
end is the value length; a negative length ends at `v.length + len`;
an end before the start is an error. -/
def substringOf (off : Int) (len : Option Int) (v : String) : Option (List UInt8) :=
  let start := if off < 0 then (v.length : Int) + off else off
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
  unfold substringOf
  rw [if_neg (show ¬ ((0 : Int) < 0) by decide)]
  show (if ((0 : Int) < 0 || (s.length : Int) < 0) = true then some []
    else some (substringChars (0 : Int).toNat s.length s).toUTF8.toList) = some s.toUTF8.toList
  have h1 : ¬ ((0 : Int) < 0) := by decide
  have h2 : ¬ ((s.length : Int) < 0) := by
    intro hc; have := Int.natCast_nonneg s.length; omega
  rw [show ((0 : Int) < 0 || (s.length : Int) < 0) = false by simp [h1, h2]]
  rw [show (Int.toNat (0 : Int)) = 0 from rfl, substringChars_self]
  simp

/-- An offset at or past the end, with no length, is empty. -/
theorem substringOf_past_end (s : String) {off : Int} (h : (s.length : Int) ≤ off) :
    substringOf off none s = some [] := by
  have hnn : (0 : Int) ≤ (s.length : Int) := Int.natCast_nonneg s.length
  have h1 : ¬ (off < 0) := fun hc => by omega
  unfold substringOf
  rw [if_neg h1]
  show (if (off < 0 || (s.length : Int) < off) = true then some []
    else some (substringChars off.toNat s.length s).toUTF8.toList) = some []
  by_cases hlt : (s.length : Int) < off
  · rw [show (off < 0 || (s.length : Int) < off) = true by simp [hlt]]
    simp
  · have h2 : ¬ ((s.length : Int) < off) := hlt
    rw [show (off < 0 || (s.length : Int) < off) = false by simp [h1, h2]]
    rw [if_neg (show ¬ (false = true) by decide)]
    have hd : s.toList.drop off.toNat = [] := by
      have hle : s.toList.length ≤ off.toNat := by
        rw [String.length_toList]; omega
      exact drop_nil_of_length_le s.toList hle
    simp [substringChars, hd]

/-- An empty bound is `0`, matching Bash's blank offset. -/
theorem intBound?_empty : intBound? [] = some 0 := by
  simp only [intBound?]
  rw [show String.fromUTF8? ([] : List UInt8).toByteArray = some "" by decide]
  simp [trimBlanks]

/-- An unsigned bound is the `parseNumber` constant, unwrapped only by
the grammar itself: `intBound?` delegates to the arithmetic-constant
reader, so hex, `base#digits`, octal and wrapping all agree with
`$((...))` literals. -/
theorem intBound?_of_trimmed {bs : List UInt8} {src digits : String}
    (hdec : String.fromUTF8? bs.toByteArray = some src)
    (ht : trimBlanks src = digits) (htrim : trimBlanks digits = digits)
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

/-- A start strictly past the end is empty for any length, before the
end check: `${X:100:-1}` with `X=hello` is `""`, not an error. -/
theorem substringOf_past_end_some {s : String} {off len : Int}
    (h : (s.length : Int) < off) :
    substringOf off (some len) s = some [] := by
  have hnn : (0 : Int) ≤ (s.length : Int) := Int.natCast_nonneg s.length
  have h1 : ¬ (off < 0) := fun hc => by omega
  unfold substringOf
  rw [if_neg h1]
  show (if (off < 0 || (s.length : Int) < off) = true then some []
    else _) = some []
  rw [show (off < 0 || (s.length : Int) < off) = true by simp [h]]
  simp

/-- A negative start is empty for any length, before the end check:
`${X:-6:-1}` with `X=hello` is `""`, not an error. -/
theorem substringOf_negative_start_some {s : String} {off len : Int}
    (h : (s.length : Int) + off < 0) :
    substringOf off (some len) s = some [] := by
  have hnn : (0 : Int) ≤ (s.length : Int) := Int.natCast_nonneg s.length
  unfold substringOf
  rw [if_pos (show off < 0 by omega)]
  show (if ((s.length : Int) + off < 0 || (s.length : Int) < (s.length : Int) + off) = true then some []
    else _) = some []
  rw [show ((s.length : Int) + off < 0 || (s.length : Int) < (s.length : Int) + off) = true by simp [h]]
  simp

/-- A start at the end is not strictly past it: `${X:5:-1}` with
`X=hello` is an error, since the end is before the start. -/
theorem substringOf_at_end_negative_length {s : String} {len : Int}
    (hl : len < 0) (h : (s.length : Int) + len < s.length) :
    substringOf s.length (some len) s = none := by
  have hnn : (0 : Int) ≤ (s.length : Int) := Int.natCast_nonneg s.length
  have h1 : ¬ ((s.length : Int) < 0) := fun hc => by omega
  unfold substringOf
  rw [if_neg h1]
  show (if ((s.length : Int) < 0 || (s.length : Int) < s.length) = true then some []
    else (let stop := if len < 0 then (s.length : Int) + len else s.length + len
          if stop < s.length then none else _)) = none
  rw [show ((s.length : Int) < 0 || (s.length : Int) < s.length) = false by simp [h1]]
  show (let stop := if len < 0 then (s.length : Int) + len else s.length + len
        if stop < s.length then none else _) = none
  rw [if_pos hl]
  show (if (s.length : Int) + len < s.length then none else _) = none
  rw [if_pos (show (s.length : Int) + len < s.length from by exact_mod_cast h)]

/-- `ByteArray.toList` is the list of the array's contents, proved by
induction on the well-founded loop with the invariant that the loop
returns the accumulated list reversed followed by the remaining
contents. -/
theorem substringByteArray_toList_eq_data_toList (b : ByteArray) :
    b.toList = b.data.toList := by
  have hget : ∀ (i : Nat) (h : i < b.size), b.get! i = b.data.toList[i] := by
    intro i h
    cases b with
    | mk data =>
      have hs : i < data.size := h
      simp [ByteArray.get!, Array.getElem_toList, hs]
  have hdrop : ∀ (i : Nat) (l : List UInt8) (h : i < l.length),
      l.drop i = l[i]'h :: l.drop (i + 1) := by
    intro i
    induction i with
    | zero => intro l h; cases l with | nil => simp at h | cons x xs => rfl
    | succ k ih =>
      intro l h
      cases l with
      | nil => simp at h
      | cons x xs =>
        have this : k < xs.length := by simpa using h
        simp only [List.drop]
        rw [ih xs this]
        rfl
  have hloop : ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop b i r with
    | case1 =>
      rename_i i' r' hlt ih
      have hsize : b.size = b.data.toList.length := by
        cases b with
        | mk data => simp [ByteArray.size, Array.length_toList]
      have hlen : i' < b.data.toList.length := by rw [← hsize]; exact hlt
      rw [ih, hdrop _ _ hlen, hget _ hlt]
      simp [List.reverse_cons]
    | case2 => simp_all
  have h := hloop 0 []
  simpa [ByteArray.toList] using h

/-- Decoding the UTF-8 bytes of a string's own byte list returns it. -/
theorem substringFromUTF8?_toByteArray_toList (n : String) :
    String.fromUTF8? n.toByteArray.toList.toByteArray = some n := by
  have h : n.toByteArray.toList.toByteArray = n.toByteArray := by
    apply ByteArray.ext
    rw [substringByteArray_toList_eq_data_toList]
    have hdata : ∀ (l : List UInt8), l.toByteArray.data = { toList := l } := by
      intro l
      fun_induction List.toByteArray.loop l ByteArray.empty with
      | case1 => simp [List.toByteArray.loop]
      | case2 => simp_all [List.toByteArray.loop]
    have := hdata (n.toByteArray.toList)
    rw [substringByteArray_toList_eq_data_toList] at this
    exact this
  rw [h]
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

/-- `parseNumber "1"`, local copy for the bound proofs below. -/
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

/-- Tab and newline are blanks around a bound; carriage return and
vertical tab are not, so a tab-prefixed `1` reads as `1` and a
CR- or VT-prefixed `1` is dynamic. -/
theorem intBound?_tab_one : intBound? "\t1".toUTF8.toList = some 1 := by
  show intBound? (String.toByteArray "\t1").toList = some 1
  rw [intBound?, substringFromUTF8?_toByteArray_toList]
  show (if (trimBlanks "\t1").isEmpty = true then some 0 else _) = some 1
  rw [show trimBlanks "\t1" = "1" by rfl]
  rw [show ("1").isEmpty = false from rfl]
  show (let (neg, rest) := (if "1".startsWith "-" = true then (true, String.ofList (List.drop 1 "1".toList)) else if "1".startsWith "+" = true then (false, String.ofList (List.drop 1 "1".toList)) else (false, "1"))
        let digits := trimBlanks rest
        if digits.isEmpty = true then none else (parseNumber digits).map (fun v => if neg then wrap64 (-v) else v)) = some 1
  have h1 : "1".startsWith "-" = false := by simp
  have h2 : "1".startsWith "+" = false := by simp
  rw [h1, h2]
  show (if (trimBlanks "1").isEmpty = true then none else (parseNumber (trimBlanks "1")).map (fun v => if false then wrap64 (-v) else v)) = some 1
  rw [show trimBlanks "1" = "1" by rfl, parseNumber_one_bound]
  simp

theorem intBound?_newline_one : intBound? "\n1".toUTF8.toList = some 1 := by
  show intBound? (String.toByteArray "\n1").toList = some 1
  rw [intBound?, substringFromUTF8?_toByteArray_toList]
  show (if (trimBlanks "\n1").isEmpty = true then some 0 else _) = some 1
  rw [show trimBlanks "\n1" = "1" by rfl]
  rw [show ("1").isEmpty = false from rfl]
  show (let (neg, rest) := (if "1".startsWith "-" = true then (true, String.ofList (List.drop 1 "1".toList)) else if "1".startsWith "+" = true then (false, String.ofList (List.drop 1 "1".toList)) else (false, "1"))
        let digits := trimBlanks rest
        if digits.isEmpty = true then none else (parseNumber digits).map (fun v => if neg then wrap64 (-v) else v)) = some 1
  have h1 : "1".startsWith "-" = false := by simp
  have h2 : "1".startsWith "+" = false := by simp
  rw [h1, h2]
  show (if (trimBlanks "1").isEmpty = true then none else (parseNumber (trimBlanks "1")).map (fun v => if false then wrap64 (-v) else v)) = some 1
  rw [show trimBlanks "1" = "1" by rfl, parseNumber_one_bound]
  simp

theorem intBound?_cr_one : intBound? "\r1".toUTF8.toList = none := by
  show intBound? (String.toByteArray "\r1").toList = none
  rw [intBound?, substringFromUTF8?_toByteArray_toList]
  show (if (trimBlanks "\r1").isEmpty = true then some 0 else _) = none
  rw [show trimBlanks "\r1" = "\r1" by rfl]
  rw [show ("\r1").isEmpty = false from rfl]
  show (let (neg, rest) := (if "\r1".startsWith "-" = true then (true, String.ofList (List.drop 1 "\r1".toList)) else if "\r1".startsWith "+" = true then (false, String.ofList (List.drop 1 "\r1".toList)) else (false, "\r1"))
        let digits := trimBlanks rest
        if digits.isEmpty = true then none else (parseNumber digits).map (fun v => if neg then wrap64 (-v) else v)) = none
  have h1 : "\r1".startsWith "-" = false := by simp
  have h2 : "\r1".startsWith "+" = false := by simp
  rw [h1, h2]
  show (if (trimBlanks "\r1").isEmpty = true then none else (parseNumber (trimBlanks "\r1")).map (fun v => if false then wrap64 (-v) else v)) = none
  rw [show trimBlanks "\r1" = "\r1" by rfl]
  have hp : parseNumber "\r1" = none := by
    have hsplit : "\r1".splitOn "#" = ["\r1"] := by
      show "\r1".splitOnAux "#" 0 0 0 [] = ["\r1"]
      unfold String.splitOnAux
      rw [show String.Pos.Raw.atEnd "\r1" 0 = false from rfl]
      rw [show (String.Pos.Raw.get "\r1" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
      show "\r1".splitOnAux "#" 0 (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["\r1"]
      unfold String.splitOnAux
      rw [show String.Pos.Raw.atEnd "\r1" (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy 0 0)) = false from rfl]
      rw [show (String.Pos.Raw.get "\r1" (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy 0 0)) == String.Pos.Raw.get "#" 0) = false from rfl]
      show "\r1".splitOnAux "#" 0 (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0 [] = ["\r1"]
      unfold String.splitOnAux
      rw [show String.Pos.Raw.atEnd "\r1" (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = true from rfl]
      show [String.Pos.Raw.extract "\r1" 0 (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy 0 0)) 0))].reverse = ["\r1"]
      rw [show String.Pos.Raw.extract "\r1" 0 (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "\r1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = "\r1" from rfl]
      rfl
    unfold parseNumber
    rw [hsplit]
    simp [digitValue, digitValueList]
  rw [hp]
  simp


theorem intBound?_vt_one : intBound? "\x0b1".toUTF8.toList = none := by
  show intBound? (String.toByteArray "\x0b1").toList = none
  rw [intBound?, substringFromUTF8?_toByteArray_toList]
  show (if (trimBlanks "\x0b1").isEmpty = true then some 0 else _) = none
  rw [show trimBlanks "\x0b1" = "\x0b1" by rfl]
  rw [show ("\x0b1").isEmpty = false from rfl]
  show (let (neg, rest) := (if "\x0b1".startsWith "-" = true then (true, String.ofList (List.drop 1 "\x0b1".toList)) else if "\x0b1".startsWith "+" = true then (false, String.ofList (List.drop 1 "\x0b1".toList)) else (false, "\x0b1"))
        let digits := trimBlanks rest
        if digits.isEmpty = true then none else (parseNumber digits).map (fun v => if neg then wrap64 (-v) else v)) = none
  have h1 : "\x0b1".startsWith "-" = false := by simp
  have h2 : "\x0b1".startsWith "+" = false := by simp
  rw [h1, h2]
  show (if (trimBlanks "\x0b1").isEmpty = true then none else (parseNumber (trimBlanks "\x0b1")).map (fun v => if false then wrap64 (-v) else v)) = none
  rw [show trimBlanks "\x0b1" = "\x0b1" by rfl]
  have hp : parseNumber "\x0b1" = none := by
    have hsplit : "\x0b1".splitOn "#" = ["\x0b1"] := by
      show "\x0b1".splitOnAux "#" 0 0 0 [] = ["\x0b1"]
      unfold String.splitOnAux
      rw [show String.Pos.Raw.atEnd "\x0b1" 0 = false from rfl]
      rw [show (String.Pos.Raw.get "\x0b1" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
      show "\x0b1".splitOnAux "#" 0 (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["\x0b1"]
      unfold String.splitOnAux
      rw [show String.Pos.Raw.atEnd "\x0b1" (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy 0 0)) = false from rfl]
      rw [show (String.Pos.Raw.get "\x0b1" (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy 0 0)) == String.Pos.Raw.get "#" 0) = false from rfl]
      show "\x0b1".splitOnAux "#" 0 (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0 [] = ["\x0b1"]
      unfold String.splitOnAux
      rw [show String.Pos.Raw.atEnd "\x0b1" (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = true from rfl]
      show [String.Pos.Raw.extract "\x0b1" 0 (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy 0 0)) 0))].reverse = ["\x0b1"]
      rw [show String.Pos.Raw.extract "\x0b1" 0 (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "\x0b1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = "\x0b1" from rfl]
      rfl
    unfold parseNumber
    rw [hsplit]
    simp [digitValue, digitValueList]
  rw [hp]
  simp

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
