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

/-- Whether `c` is a blank in a substring bound: space, tab or newline,
the blanks arithmetic expansion skips. Carriage return, vertical tab
and form feed are not blanks, matching Bash. -/
def isBoundBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n'

/-- Trim blanks from both ends of a string, by character list. -/
def trimSpaces (s : String) : String :=
  String.ofList ((s.toList.dropWhile isBoundBlank).reverse.dropWhile isBoundBlank |>.reverse)

/-- The character position an offset starts at: `off` from the front,
or `v.length + off` for a negative offset. -/
def substringStart (off : Int) (v : String) : Int :=
  if off < 0 then (v.length : Int) + off else off

/-- Whether the start lies outside the value, before it or strictly
past its end. Bash expands such a start to empty without reading the
length at all, so a malformed or erroring length there is not
reported. -/
def substringPastEnd (off : Int) (v : String) : Bool :=
  substringStart off v < 0 || (v.length : Int) < substringStart off v

/-- Whether a bound's expanded bytes are a statically determined integer
  constant: after trimming surrounding blanks, an optional sign, then
  blanks again, then an integer constant read by `parseNumber` — decimal,
leading-zero octal, `0x`/`0X` hex, or `base#digits` — and wrapped into
signed 64 bits, as in arithmetic expansion. Empty or all-blank bounds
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

/-- The substring of `v` for already-parsed bounds, or `none` on Bash's
error. The start is `off` from the front, or `v.length + off` for a
negative offset; a start outside the value is empty before any end
check, so a negative length is not reported there. With no length the
end is the value length; a negative length ends at `v.length + len`;
an end before the start is an error. -/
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

/-- A start strictly past the end expands to empty for any length,
including a negative one that would end before the start. -/
theorem substringOf_past_end_some {off : Int} {l : Int} {v : String}
    (h : (v.length : Int) < off) :
    substringOf off (some l) v = some [] := by
  have ho : ¬ (off < 0) := by omega
  unfold substringOf substringStart
  rw [ite_eq_right ho]
  simp [h]

/-- A start at or past the end expands to empty with no length. -/
theorem substringOf_past_end_none {off : Int} {v : String}
    (h : (v.length : Int) ≤ off) :
    substringOf off none v = some [] := by
  have ho : ¬ (off < 0) := by omega
  simp only [substringOf, substringStart, ite_eq_right ho]
  by_cases hlt : (v.length : Int) < off
  · simp [hlt]
  · have heq : off = (v.length : Int) := by omega
    rw [heq]
    have hd : v.toList.drop v.length = [] := by
      have hle : v.toList.length ≤ v.length := by
        rw [String.length_toList]; exact Nat.le_refl _
      exact drop_nil_of_length_le v.toList hle
    simp [substringChars, hd]

/-- A start before the value expands to empty for any length. -/
theorem substringOf_before_some {off : Int} {l : Int} {v : String}
    (h : substringStart off v < 0) :
    substringOf off (some l) v = some [] := by
  unfold substringOf
  simp [h]

/-- A start before the value expands to empty with no length. -/
theorem substringOf_before_none {off : Int} {v : String}
    (h : substringStart off v < 0) :
    substringOf off none v = some [] := by
  unfold substringOf
  simp [h]

/-- `substringPastEnd` reports exactly a start outside the value. -/
theorem substringPastEnd_iff {off : Int} {v : String} :
    substringPastEnd off v = true ↔
      substringStart off v < 0 ∨ (v.length : Int) < substringStart off v := by
  simp [substringPastEnd]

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
  simp only [substringOf, substringStart, ite_eq_right h0, decide_eq_false h0,
    decide_eq_false hlen, Bool.false_or, Int.toNat_zero]
  simp [substringChars_self]

/-- An offset at or past the end, with no length, is empty. -/
theorem substringOf_past_end (s : String) {off : Int} (h : (s.length : Int) ≤ off) :
    substringOf off none s = some [] := by
  exact substringOf_past_end_none h

/-- An empty bound is `0`, matching Bash's blank offset. -/
theorem intBound?_empty : intBound? [] = some 0 := by
  simp only [intBound?]
  rw [show String.fromUTF8? ([] : List UInt8).toByteArray = some "" by decide]
  simp [trimSpaces]

/-- A bound of only blanks is `0`, matching Bash's arithmetic reading
of a blank offset. -/
theorem intBound?_blank (bs : List UInt8) {s : String}
    (hdec : String.fromUTF8? bs.toByteArray = some s)
    (ht : trimSpaces s = "") : intBound? bs = some 0 := by
  simp [intBound?, hdec, ht]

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

/-- `ByteArray.toList` is the array's contents (proof pattern from
`BashLean.Semantics.ByteList`, inlined here to avoid the import cycle
through `StaticWord`). -/
theorem byteArray_toList_eq_data_toList' (b : ByteArray) :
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

/-- A tab or newline bound is read as its digits, as in Bash. -/
theorem intBound?_tab_newline : intBound? "\t1\t".toUTF8.toList = some 1 ∧
    intBound? "\n1\n".toUTF8.toList = some 1 := by
  have h1 : trimSpaces "\t1\t" = "1" := rfl
  have h2 : trimSpaces "\n1\n" = "1" := rfl
  have hdec : ∀ {bs : List UInt8} {s : String},
      String.fromUTF8? bs.toByteArray = some s → trimSpaces s = "1" →
      intBound? bs = some 1 := by
    intro bs s hdec ht
    have htrim : trimSpaces "1" = "1" := rfl
    have hsign : (!"1".startsWith "-" && !"1".startsWith "+") = true := by simp
    have h := intBound?_of_trimmed hdec ht htrim (by decide) hsign
    have hp1 : parseNumber "1" = some 1 := by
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
    rwa [hp1] at h
  have hdec' : ∀ {s : String}, String.fromUTF8? s.toUTF8.toList.toByteArray = some s := by
    intro s
    have hdata : ∀ (l : List UInt8), l.toByteArray.data = { toList := l } := by
      intro l
      fun_induction List.toByteArray.loop l ByteArray.empty with
      | case1 => simp
      | case2 => simp_all
    have h : s.toUTF8.toList.toByteArray = s.toByteArray := by
      apply ByteArray.ext
      rw [hdata (s.toUTF8.toList)]
      apply Array.ext
      · rw [byteArray_toList_eq_data_toList']
        simp [String.toByteArray, Array.length_toList]
      · intro i hi hi₂
        have e : s.toUTF8.toList = s.toByteArray.data.toList := by
          show s.toByteArray.toList = s.toByteArray.data.toList
          exact byteArray_toList_eq_data_toList' _
        show (s.toUTF8.toList)[i] = s.toByteArray.data[i]
        have hi' : i < (s.toByteArray.data.toList).length := by
          rw [Array.length_toList]; exact hi₂
        have hget : (s.toUTF8.toList)[i] = s.toByteArray.data.toList[i] := by
          simp only [e]
        rw [hget, Array.getElem_toList]
    rw [h]
    unfold String.fromUTF8?
    rw [dite_eq_left (by simpa using s.isValidUTF8)]
    apply congrArg some
    exact (String.append_left_inj s).mp rfl
  exact ⟨hdec (hdec' (s := "\t1\t")) h1, hdec (hdec' (s := "\n1\n")) h2⟩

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
