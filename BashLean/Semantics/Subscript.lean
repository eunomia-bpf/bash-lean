import BashLean.OS.Env
import BashLean.Semantics.Substring

/-!
# Scalar indexed subscripts

A scalar variable is a one-element array in Bash 5.2: `${NAME[0]}`
and `${NAME[-1]}` read the value, a positive index reads an unset
element, and an index of `-2` or less is a bad array subscript.
`Env` stores scalars only, so a subscript is statically determined
only when it expands to an integer constant: decimal, leading-zero
octal, `0x` hexadecimal, or `base#digits`, with unary signs and
bound whitespace, read by the same `intBound?` grammar as substring
bounds. A subscript naming a variable, using arithmetic operators,
or carrying quoting that Bash keeps in the subscript stays rejected
with `none` rather than approximated.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Whether the parts of a scalar subscript can be read as an integer
constant after expansion. Literal bytes and bare or plain braced
variable reads, default operands, continuations and double quotes
are allowed; single quotes, ANSI-C quotes, tilde sites, globs,
substitutions, arithmetic and other parts are not. -/
def scalarSubscriptPartsOk : List WordPart → Bool
  | [] => true
  | .literal _ :: ps | .continuation :: ps
  | .parameter (.bare _) :: ps
  | .parameter (.braced false _ .value) :: ps => scalarSubscriptPartsOk ps
  | .doubleQuoted qs :: ps => scalarSubscriptPartsOk qs && scalarSubscriptPartsOk ps
  | .parameter (.braced false _ (.defaulting _ _ qs)) :: ps =>
    scalarSubscriptPartsOk qs && scalarSubscriptPartsOk ps
  | _ :: _ => false
termination_by ps => sizeOf ps

/-- The bytes of a plain named variable read, empty when unset. -/
def expandScalarParam (env : Env) : Parameter (List WordPart) → Option (List UInt8)
  | .variable name none =>
    match String.fromUTF8? name with
    | some n => some (Option.getD ((Env.lookup env n).map (fun s => s.toUTF8.toList)) [])
    | none => none
  | _ => none

/-- Expand the restricted subscript fragment to bytes. Default
operators select by setness only (`=` / `:=` and `?` / `:?` reject);
double quotes are stripped, as Bash reads a subscript as arithmetic
text. -/
def scalarSubscriptExpand : Env → List WordPart → Option (List UInt8)
  | _, [] => some []
  | env, .literal b :: ps =>
    match scalarSubscriptExpand env ps with
    | some rest => some (b.toList ++ rest)
    | none => none
  | env, .continuation :: ps => scalarSubscriptExpand env ps
  | env, .doubleQuoted qs :: ps =>
    match scalarSubscriptExpand env qs with
    | none => none
    | some head =>
      match scalarSubscriptExpand env ps with
      | some rest => some (head ++ rest)
      | none => none
  | env, .parameter (.bare p) :: ps =>
    match expandScalarParam env p with
    | none => none
    | some head =>
      match scalarSubscriptExpand env ps with
      | some rest => some (head ++ rest)
      | none => none
  | env, .parameter (.braced false p .value) :: ps =>
    match expandScalarParam env p with
    | none => none
    | some head =>
      match scalarSubscriptExpand env ps with
      | some rest => some (head ++ rest)
      | none => none
  | env, .parameter (.braced false (.variable name none) (.defaulting op colon qs)) :: ps =>
    match String.fromUTF8? name with
    | none => none
    | some n =>
      match Env.lookup env n with
      | some v =>
        match op with
        | .useDefault => if colon && v.isEmpty then scalarSubscriptExpand env qs
                         else some v.toUTF8.toList
        | .useAlternate => if colon && v.isEmpty then some []
                           else scalarSubscriptExpand env qs
        | .assignDefault | .errorIfUnset => none
      | none =>
        match op with
        | .useDefault => scalarSubscriptExpand env qs
        | .useAlternate => some []
        | .assignDefault | .errorIfUnset => none
  | _, _ :: _ => none
termination_by env ps => sizeOf ps

/-- The statically determined integer of a scalar subscript, or
`none` when the parts are not a readable integer constant. -/
def scalarIndex? (env : Env) (parts : List WordPart) : Option Int :=
  match scalarSubscriptExpand env parts with
  | none => none
  | some bs => if scalarSubscriptPartsOk parts then intBound? bs else none

/-- Select from a scalar by index: `0` reads the value (set or
unset), a positive index reads an unset element, and a negative
index is a bad subscript. Bash 5.2 treats a scalar as a
one-element array whose only readable element is index `0`; a
negative index is a bad subscript, reported as an error. -/
def selectScalar (val : Option String) (i : Int) : Option (Option String) :=
  if i = 0 then some val
  else if 0 < i then some none
  else none

/-- Look up a plain named variable, or a scalar indexed by a
statically determined integer constant. All-element subscripts,
subscripted or positional or special parameters, and non-constant
indices reject with `none`. -/
def lookupScalar (env : Env) : Parameter (List WordPart) → Option (Option String)
  | .variable name none =>
    match String.fromUTF8? name with
    | some n => some (Env.lookup env n)
    | none => none
  | .variable name (some (.index parts)) =>
    match String.fromUTF8? name with
    | some n =>
      match scalarIndex? env parts with
      | some i => selectScalar (Env.lookup env n) i
      | none => none
    | none => none
  | _ => none

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toUTF8_sub (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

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
theorem byteArray_toList_toByteArray (b : ByteArray) :
    List.toByteArray b.toList = b := by
  apply ByteArray.ext
  rw [List.data_toByteArray]
  have h := toList_loop_aux b 0 []
  rw [show b.toList = ByteArray.toList.loop b 0 [] from rfl, h]
  simp

/-- Index `0` selects the variable's value. -/
theorem scalarIndex?_zero (env : Env) :
    scalarIndex? env [.literal "0".toUTF8] = some 0 := by
  simp only [scalarIndex?, scalarSubscriptExpand, scalarSubscriptPartsOk, List.append_nil]
  show intBound? "0".toUTF8.toList = some 0
  unfold intBound?
  rw [byteArray_toList_toByteArray, fromUTF8?_toUTF8_sub]
  have hsplit : "0".splitOn "#" = ["0"] := by
    show "0".splitOnAux "#" 0 0 0 [] = ["0"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "0" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "0" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "0".splitOnAux "#" 0 (String.Pos.Raw.next "0" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["0"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "0" (String.Pos.Raw.next "0" (String.Pos.Raw.unoffsetBy 0 0)) = true from rfl]
    show [String.Pos.Raw.extract "0" 0 (String.Pos.Raw.next "0" (String.Pos.Raw.unoffsetBy 0 0))].reverse = ["0"]
    rw [show String.Pos.Raw.extract "0" 0 (String.Pos.Raw.next "0" (String.Pos.Raw.unoffsetBy 0 0)) = "0" from rfl]
    rfl
  simp [isBoundWs, signedBound?, trimBoundWs, parseNumber, hsplit, digitValueList, digitValue, wrap64]

/-- Index `1` selects an unset element. -/
theorem scalarIndex?_one (env : Env) :
    scalarIndex? env [.literal "1".toUTF8] = some 1 := by
  simp only [scalarIndex?, scalarSubscriptExpand, scalarSubscriptPartsOk, List.append_nil]
  show intBound? "1".toUTF8.toList = some 1
  unfold intBound?
  rw [byteArray_toList_toByteArray, fromUTF8?_toUTF8_sub]
  simp [isBoundWs, signedBound?, trimBoundWs, parseNumber_one_bound]

/-- Index `-1` selects the value from the end of the one-element
array. -/
theorem scalarIndex?_negOne (env : Env) :
    scalarIndex? env [.literal "-1".toUTF8] = some (-1) := by
  simp only [scalarIndex?, scalarSubscriptExpand, scalarSubscriptPartsOk, List.append_nil]
  show intBound? "-1".toUTF8.toList = some (-1)
  unfold intBound?
  rw [byteArray_toList_toByteArray, fromUTF8?_toUTF8_sub]
  simp [isBoundWs, signedBound?, trimBoundWs, parseNumber_one_bound]
  rw [wrap64_of_range (by decide) (by decide)]

/-- Index `-2` is a bad subscript for a scalar. -/
theorem scalarIndex?_negTwo (env : Env) :
    scalarIndex? env [.literal "-2".toUTF8] = some (-2) := by
  simp only [scalarIndex?, scalarSubscriptExpand, scalarSubscriptPartsOk, List.append_nil]
  show intBound? "-2".toUTF8.toList = some (-2)
  unfold intBound?
  rw [byteArray_toList_toByteArray, fromUTF8?_toUTF8_sub]
  simp [isBoundWs, signedBound?, trimBoundWs, parseNumber_two_bound]
  rw [wrap64_of_range (by decide) (by decide)]

/-- An octal digit too large for its base is not a constant. -/
theorem scalarIndex?_badOctal (env : Env) :
    scalarIndex? env [.literal "08".toUTF8] = none := by
  simp only [scalarIndex?, scalarSubscriptExpand, scalarSubscriptPartsOk, List.append_nil]
  show intBound? "08".toUTF8.toList = none
  unfold intBound?
  rw [byteArray_toList_toByteArray, fromUTF8?_toUTF8_sub]
  have hsplit : "08".splitOn "#" = ["08"] := by
    show "08".splitOnAux "#" 0 0 0 [] = ["08"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "08" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "08" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "08".splitOnAux "#" 0 (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["08"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "08" (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy 0 0)) = false from rfl]
    rw [show (String.Pos.Raw.get "08" (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy 0 0)) == String.Pos.Raw.get "#" 0) = false from rfl]
    show "08".splitOnAux "#" 0 (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0 [] = ["08"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "08" (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = true from rfl]
    show [String.Pos.Raw.extract "08" 0 (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy 0 0)) 0))].reverse = ["08"]
    rw [show String.Pos.Raw.extract "08" 0 (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "08" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = "08" from rfl]
    rfl
  simp [isBoundWs, signedBound?, trimBoundWs, parseNumber, hsplit, digitValueList, digitValue,
    show "08".length = 2 from rfl]

/-- A name in the subscript is not a constant. -/
theorem scalarIndex?_name (env : Env) :
    scalarIndex? env [.literal "i".toUTF8] = none := by
  simp only [scalarIndex?, scalarSubscriptExpand, scalarSubscriptPartsOk, List.append_nil]
  show intBound? "i".toUTF8.toList = none
  unfold intBound?
  rw [byteArray_toList_toByteArray, fromUTF8?_toUTF8_sub]
  have hsplit : "i".splitOn "#" = ["i"] := by
    show "i".splitOnAux "#" 0 0 0 [] = ["i"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "i" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "i" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "i".splitOnAux "#" 0 (String.Pos.Raw.next "i" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["i"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "i" (String.Pos.Raw.next "i" (String.Pos.Raw.unoffsetBy 0 0)) = true from rfl]
    show [String.Pos.Raw.extract "i" 0 (String.Pos.Raw.next "i" (String.Pos.Raw.unoffsetBy 0 0))].reverse = ["i"]
    rw [show String.Pos.Raw.extract "i" 0 (String.Pos.Raw.next "i" (String.Pos.Raw.unoffsetBy 0 0)) = "i" from rfl]
    rfl
  simp [isBoundWs, signedBound?, trimBoundWs, parseNumber, hsplit, digitValueList, digitValue]

/-- Surrounding bound whitespace is accepted. -/
theorem scalarIndex?_spaced (env : Env) :
    scalarIndex? env [.literal " 1 ".toUTF8] = some 1 := by
  simp only [scalarIndex?, scalarSubscriptExpand, scalarSubscriptPartsOk, List.append_nil]
  show intBound? " 1 ".toUTF8.toList = some 1
  unfold intBound?
  rw [byteArray_toList_toByteArray, fromUTF8?_toUTF8_sub]
  simp [isBoundWs, signedBound?, trimBoundWs, parseNumber_one_bound]

/-- Index `0` reads the variable's value, set or unset. -/
theorem selectScalar_zero (val : Option String) :
    selectScalar val 0 = some val := rfl

/-- A positive index reads an unset element. -/
theorem selectScalar_pos {val : Option String} {i : Int} (h : 0 < i) :
    selectScalar val i = some none := by
  have h0 : i ≠ 0 := by omega
  simp only [selectScalar, ite_eq_right h0]
  rw [ite_eq_left h]

/-- A negative index is a bad subscript. -/
theorem selectScalar_neg {val : Option String} {i : Int} (h : i < 0) :
    selectScalar val i = none := by
  have h0 : i ≠ 0 := by omega
  simp only [selectScalar, ite_eq_right h0, ite_eq_right (by omega : ¬ 0 < i)]

/-- `${NAME[0]}` reads the variable's value. -/
theorem lookupScalar_index_zero {env : Env} {n : String}
    (hdec : String.fromUTF8? n.toUTF8 = some n) :
    lookupScalar env (.variable n.toUTF8 (some (.index [.literal "0".toUTF8]))) =
      some (Env.lookup env n) := by
  simp only [lookupScalar, hdec, scalarIndex?_zero, selectScalar_zero]

/-- `${NAME[1]}` reads an unset element. -/
theorem lookupScalar_index_one {env : Env} {n : String}
    (hdec : String.fromUTF8? n.toUTF8 = some n) :
    lookupScalar env (.variable n.toUTF8 (some (.index [.literal "1".toUTF8]))) =
      some none := by
  simp only [lookupScalar, hdec, scalarIndex?_one]
  exact selectScalar_pos (by decide)

/-- `${NAME[-1]}` is a bad subscript and rejects. -/
theorem lookupScalar_index_negOne_none {env : Env} {n : String}
    (hdec : String.fromUTF8? n.toUTF8 = some n) :
    lookupScalar env (.variable n.toUTF8 (some (.index [.literal "-1".toUTF8]))) = none := by
  simp only [lookupScalar, hdec, scalarIndex?_negOne]
  exact selectScalar_neg (by decide)

/-- `${NAME[-2]}` is a bad subscript and rejects. -/
theorem lookupScalar_index_negTwo_none {env : Env} {n : String}
    (hdec : String.fromUTF8? n.toUTF8 = some n) :
    lookupScalar env (.variable n.toUTF8 (some (.index [.literal "-2".toUTF8]))) = none := by
  simp only [lookupScalar, hdec, scalarIndex?_negTwo]
  exact selectScalar_neg (by decide)

/-- An all-elements subscript rejects. -/
theorem lookupScalar_all_none {env : Env} {n : String} {mode : AllElements} :
    lookupScalar env (.variable n.toUTF8 (some (.all mode))) = none := rfl

/-- A named subscript rejects. -/
theorem lookupScalar_index_name_none {env : Env} {n : String}
    (hdec : String.fromUTF8? n.toUTF8 = some n) :
    lookupScalar env (.variable n.toUTF8 (some (.index [.literal "i".toUTF8]))) = none := by
  simp only [lookupScalar, hdec, scalarIndex?_name]

end BashLean.Semantics
