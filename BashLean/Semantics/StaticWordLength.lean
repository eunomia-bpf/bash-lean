import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.BraceProofs

/-!
# Static length proofs

Proofs for `staticLength?` over `BashLean.Semantics.StaticWord`: the
character count of a statically determined word, through the byte-list
round trip and the single-part expanders it rests on.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The same expansion decoded as a UTF-8 string, or `none` when the word
is dynamic or its expansion is not valid UTF-8. -/
def staticString? (env : Env) (w : Word) : Option String :=
  (staticWord? env w).bind fun bytes => String.fromUTF8? (List.toByteArray bytes)

/-- The character count of a statically determined word, or `none` when the
word is dynamic or its expansion is not valid UTF-8. Characters, not
bytes: the count is `String.length` of the decoded expansion, so
`staticLength?` is the word-level form of the `${#NAME}` length, which
is defined only on a named variable. -/
def staticLength? (env : Env) (w : Word) : Option Nat :=
  (staticString? env w).map String.length

/-- `l.drop i` is the `i`-th element followed by the rest of the drop. -/
theorem drop_eq_cons (l : List UInt8) (i : Nat) (h : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  induction i generalizing l with
  | zero => cases l with | nil => simp at h | cons x xs => rfl
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons x xs =>
      have hxs : i < xs.length := by simp_all
      rw [show List.drop (i + 1) (x :: xs) = xs.drop i from rfl]
      rw [ih xs hxs]
      rfl

/-- The accumulator of `ByteArray.toList.loop` is the reversed prefix,
followed by the not-yet-scanned suffix. -/
theorem toList_loop_aux (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  fun_induction ByteArray.toList.loop bs i r with
  | case1 =>
    rename_i i r h ih
    have hlen : bs.data.toList.length = bs.size := by simp
    have hlt : i < bs.data.toList.length := by omega
    have hdrop : bs.data.toList.drop i = bs.data[i]! :: bs.data.toList.drop (i + 1) := by
      rw [drop_eq_cons _ _ hlt]
      congr 1
      rw [Array.getElem_toList hlt]
      have h1 : bs.data[i]? = some bs.data[i] := Array.getElem?_eq_getElem (by omega)
      have h2 : bs.data[i]? = some bs.data[i]! :=
        Array.getElem?_eq_some_getElem! bs.data i (by omega)
      rw [h1] at h2; exact Option.some.inj h2
    have hget : bs.get! i = bs.data[i]! := rfl
    rw [ih, hdrop, hget]
    simp [List.reverse_cons]
  | case2 =>
    rename_i i r h
    rw [List.drop_eq_nil_of_le]
    · simp
    · have hlen : bs.data.toList.length = bs.size := by simp
      omega

/-- Rebuilding a byte array from its byte list returns the array. -/
theorem toList_toByteArray (b : ByteArray) : List.toByteArray b.toList = b := by
  apply ByteArray.ext
  rw [List.data_toByteArray]
  have h := toList_loop_aux b 0 []
  rw [show b.toList = ByteArray.toList.loop b 0 [] from rfl, h]
  simp

/-- The `staticString?` decode of a string's byte list returns the string. -/
theorem fromUTF8?_toList_toByteArray (n : String) :
    String.fromUTF8? (List.toByteArray n.toUTF8.toList) = some n := by
  rw [toList_toByteArray]
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

/-- Expand a single literal part followed by the empty tail. -/
theorem expandParts_literal (env : Env) (s : String) :
    expandParts env [.literal s.toUTF8] = some s.toUTF8.toList := by
  unfold expandParts expandPart
  simp only []
  show (match expandParts env [] with
    | none => none | some rest => some (s.toUTF8.toList ++ rest)) = some s.toUTF8.toList
  unfold expandParts
  simp only []
  rw [List.append_nil]

/-- Expand a single bare-variable part followed by the empty tail. -/
theorem expandParts_bare (env : Env) (p : Parameter (List WordPart)) :
    expandParts env [.parameter (.bare p)] =
      (expandParam env p).bind fun v => some (v ++ []) := by
  unfold expandParts expandPart
  show (match expandParam env p with
    | none => none
    | some v => match expandParts env [] with
      | none => none | some rest => some (v ++ rest)) =
      (expandParam env p).bind fun v => some (v ++ [])
  unfold expandParts
  simp only []
  cases expandParam env p with
  | none => rfl
  | some v => rfl

/-- A set bare variable expands to its value. -/
theorem expandParam_set {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandParam env (.variable n.toUTF8 none) = some v.toUTF8.toList := by
  have e : String.fromUTF8? n.toByteArray = some n := fromUTF8?_toByteArray n
  show (match String.fromUTF8? n.toByteArray with
    | some n => some ((Option.map (fun s => s.toUTF8.toList) (env.lookup n)).getD [])
    | none => none) = some v.toUTF8.toList
  rw [e]
  simp only []
  rw [h]
  rfl

/-- An unset bare variable expands to empty. -/
theorem expandParam_unset {env : Env} {n : String}
    (h : Env.lookup env n = none) :
    expandParam env (.variable n.toUTF8 none) = some [] := by
  have e : String.fromUTF8? n.toByteArray = some n := fromUTF8?_toByteArray n
  show (match String.fromUTF8? n.toByteArray with
    | some n => some ((Option.map (fun s => s.toUTF8.toList) (env.lookup n)).getD [])
    | none => none) = some []
  rw [e]
  simp only []
  rw [h]
  rfl

/-- `staticLength?` counts the characters of a literal word. -/
theorem staticLength?_literal (env : Env) (s : String) :
    staticLength? env ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩ = some s.length := by
  have e : staticString? env ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩ = some s := by
    unfold staticString?
    rw [staticWord?_of_expandParts (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; rfl), expandParts_literal]
    show (some s.toUTF8.toList).bind
      (fun bytes => String.fromUTF8? (List.toByteArray bytes)) = some s
    show String.fromUTF8? (List.toByteArray s.toUTF8.toList) = some s
    rw [fromUTF8?_toList_toByteArray]
  unfold staticLength?
  rw [e]
  rfl

/-- A set bare variable expands to its value through `staticString?`. -/
theorem staticString?_bare_set {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    staticString? env ⟨⟨0, 0⟩,
      [.parameter (.bare (.variable n.toUTF8 none))]⟩ = some v := by
  unfold staticString?
  rw [staticWord?_of_expandParts (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; rfl), expandParts_bare, expandParam_set h]
  show ((some v.toUTF8.toList).bind (fun v => some (v ++ []))).bind
    (fun bytes => String.fromUTF8? (List.toByteArray bytes)) = some v
  simp only [List.append_nil]
  show String.fromUTF8? (List.toByteArray v.toUTF8.toList) = some v
  rw [fromUTF8?_toList_toByteArray]

/-- `staticLength?` counts the characters of a set bare variable,
multibyte characters counting once. -/
theorem staticLength?_bare_set {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    staticLength? env ⟨⟨0, 0⟩,
      [.parameter (.bare (.variable n.toUTF8 none))]⟩ = some v.length := by
  unfold staticLength?
  rw [staticString?_bare_set h]
  rfl

/-- An unset bare variable has length zero, matching `${#NAME}`. -/
theorem staticLength?_bare_unset {env : Env} {n : String}
    (h : Env.lookup env n = none) :
    staticLength? env ⟨⟨0, 0⟩,
      [.parameter (.bare (.variable n.toUTF8 none))]⟩ = some 0 := by
  unfold staticLength? staticString?
  rw [staticWord?_of_expandParts (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; rfl), expandParts_bare, expandParam_unset h]
  show ((some ([] : List UInt8)).bind
    (fun bytes => String.fromUTF8? (List.toByteArray bytes))).map String.length = some 0
  show (String.fromUTF8? (List.toByteArray ([] : List UInt8))).map String.length = some 0
  rfl

/-- A dynamic word has no static length. -/
theorem staticLength?_none_of_staticWord?_none {env : Env} {w : Word}
    (h : staticWord? env w = none) : staticLength? env w = none := by
  simp [staticLength?, staticString?, h]

/-- An expansion that is not valid UTF-8 has no static length, even
though `staticWord?` returns its bytes. -/
theorem staticLength?_none_of_invalid_utf8 {env : Env} {w : Word} {bs : List UInt8}
    (h : staticWord? env w = some bs)
    (hi : String.fromUTF8? (List.toByteArray bs) = none) :
    staticLength? env w = none := by
  simp [staticLength?, staticString?, h, hi]

/-- Expand a single braced-variable part followed by the empty tail. -/
theorem expandParts_braced_value {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandParts env [.parameter (.braced false (.variable n.toUTF8 none) .value)] =
      some v.toUTF8.toList := by
  unfold expandParts expandPart
  show (match expandBraced env false (.variable n.toUTF8 none) .value with
    | none => none
    | some v => match expandParts env [] with
      | none => none | some rest => some (v ++ rest)) = some v.toUTF8.toList
  unfold expandBraced
  have hnil : expandParts env ([] : List WordPart) = some [] := by
    unfold expandParts
    rfl
  rw [hnil]
  simp only []
  rw [expandParam_set h]
  simp only []
  rw [List.append_nil]

/-- `staticLength?` agrees with `${#NAME}` on a named variable. -/
theorem staticLength?_length_form {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    staticLength? env ⟨⟨0, 0⟩,
      [.parameter (.braced false (.variable n.toUTF8 none) .value)]⟩ = some v.length := by
  unfold staticLength? staticString?
  rw [staticWord?_of_expandParts (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; rfl), expandParts_braced_value h]
  show ((some v.toUTF8.toList).bind
    (fun bytes => String.fromUTF8? (List.toByteArray bytes))).map String.length = some v.length
  show (String.fromUTF8? (List.toByteArray v.toUTF8.toList)).map String.length = some v.length
  rw [fromUTF8?_toList_toByteArray]
  rfl


end BashLean.Semantics
