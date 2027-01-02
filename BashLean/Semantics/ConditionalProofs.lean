import BashLean.Semantics.Conditional
import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.ArithParseFacts
import BashLean.Semantics.ControlFlowProofs
import BashLean.Semantics.BraceProofs

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Conditional pattern and numeric comparisons -/

/-- An unquoted `*` compiles to a bare `all` token. -/
theorem compileCondPattern_nil (env : Env) :
    compileCondPattern env ([] : List WordPart) = some [] := by
  rw [compileCondPattern]

theorem compileCondPattern_star (env : Env) :
    compileCondPattern env [.star] = some [.all] := by
  rw [compileCondPattern, compileCondPattern]

/-- A literal prefix followed by `*` compiles to its literal
tokens then `all`. -/
theorem compileCondPattern_lit_star (env : Env) (b : ByteArray) :
    compileCondPattern env [.literal b, .star] =
      some (b.toList.map GlobTok.lit ++ [.all]) := by
  rw [compileCondPattern, compileCondPattern_star]

/-- A double-quoted `*` stays a literal byte: quoting disables
glob meaning. -/
theorem compileCondPattern_doubleQuoted_star (env : Env) :
    compileCondPattern env [.doubleQuoted [.literal "*".toUTF8]] =
      some [.lit 42] := by
  have h : ("*".toUTF8 : ByteArray).toList = [42] := by
    rw [show ("*".toUTF8 : ByteArray) = "*".toByteArray from rfl, byteArray_toList_eq_data_toList]
    decide
  rw [compileCondPattern]
  simp only [expandParts, expandPart]
  rw [h, compileCondPattern_nil]
  rfl

/-- An unquoted parameter re-reads its bytes as glob syntax, so a
value of `h*` compiles to a literal `h` then `all`. -/
theorem compileCondPattern_param_star {env : Env} {n : String}
    (h : Env.lookup env n = some "h*") :
    compileCondPattern env [.parameter (.bare (.variable n.toUTF8 none))] =
      some [.lit 104, .all] := by
  have h1 : expandParam env (.variable n.toUTF8 none) = some [104, 42] := by
    have hn : String.fromUTF8? n.toUTF8 = some n := fromUTF8?_toByteArray n
    have hb : ("h*".toUTF8 : ByteArray).toList = [104, 42] := by
      rw [show ("h*".toUTF8 : ByteArray) = "h*".toByteArray from rfl, byteArray_toList_eq_data_toList]
      decide
    show (match String.fromUTF8? n.toUTF8 with
      | some n' => some (Option.getD ((Env.lookup env n').map (fun s => s.toUTF8.toList)) [])
      | none => none) = some [104, 42]
    rw [hn]
    show some (Option.getD ((Env.lookup env n).map (fun s => s.toUTF8.toList)) []) = some [104, 42]
    rw [h]
    show some ("h*".toUTF8.toList) = some [104, 42]
    rw [hb]
  rw [compileCondPattern, h1, compileCondPattern]
  rfl

theorem compilePatParts_star (env : Env) :
    compilePatParts env [.star] = some [.toks [.all]] := by
  simp [compilePatParts, compilePatPartsFuel, compilePatSeg]

theorem splitToks_all_mem_nil (bs : List UInt8) :
    ([] : List UInt8) ∈ splitToks [.all] bs := by
  induction bs with
  | nil => simp [splitToks]
  | cons b bs ih =>
    show [] ∈ splitToks [.all] (b :: bs)
    simp only [splitToks, List.mem_append]
    exact Or.inr ih

theorem matchPartsFuel_toks_all {fuel : Nat} {subject : List UInt8}
    (hf : subject.length < fuel) :
    matchPartsFuel fuel [.toks [.all]] subject = true := by
  induction subject generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [matchPartsFuel, splitToks]
  | cons b bs ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [matchPartsFuel]
      have h1 : (splitToks [.all] (b :: bs)).any
          (fun rem => matchPartsFuel fuel [] rem) = true := by
        have hsplit : (splitToks [.all] (b :: bs)).any
            (fun rem => matchPartsFuel fuel [] rem) =
          (matchPartsFuel fuel [] (b :: bs) ||
            (splitToks [.all] bs).any (fun rem => matchPartsFuel fuel [] rem)) := by
          simp [splitToks]
        rw [hsplit]
        simp only [matchPartsFuel, Bool.false_or]
        -- `splitToks [.all] bs` contains `[]`, so the empty
        -- remainder matches the empty pattern.
        have hmem : ([] : List UInt8) ∈ splitToks [.all] bs :=
          splitToks_all_mem_nil bs
        exact List.any_eq_true.mpr ⟨[], hmem, by simp [matchPartsFuel]⟩
      exact h1

theorem patMatches_toks_all (subject : List UInt8) :
    patMatches [.toks [.all]] subject = true := by
  unfold patMatches
  have hfuel : patPartsSize [.toks [.all]] = 2 := rfl
  rw [hfuel]
  exact matchPartsFuel_toks_all (by omega)

theorem matchPattern_star {env : Env} {subject : String}
    (hs : staticString? env
        ⟨⟨0, 0⟩, [.parameter (.bare (.variable "X".toUTF8 none))]⟩ = some subject) :
    matchPattern env
        ⟨⟨0, 0⟩, [.parameter (.bare (.variable "X".toUTF8 none))]⟩
        ⟨⟨0, 0⟩, [.star]⟩ = some true := by
  simp only [matchPattern, hs, compilePatParts_star, patMatches_toks_all]

/-- A literal `5` operand evaluates to `5` without changing `Env`. -/
theorem arithOperand_lit (env : Env) :
    arithOperand env ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩ = some (5, env) := by
  have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩ = some "5" := by
    simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
      fromUTF8?_toByteArray_toList]
  rw [arithOperand, h1]
  have hp : parseArith "5" = some (.lit 5) := parseArith_five
  simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]

/-- An unset operand reads as `0` without changing `Env`. -/
theorem arithOperand_unset {env : Env} {n : String}
    (h : Env.lookup env n = none) :
    arithOperand env ⟨⟨0, 0⟩, [.parameter (.bare (.variable n.toUTF8 none))]⟩ =
      some (0, env) := by
  have h1 : staticString? env
      ⟨⟨0, 0⟩, [.parameter (.bare (.variable n.toUTF8 none))]⟩ = some "" := by
    simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart, expandParam,
      varName?, fromUTF8?_toByteArray, h, show String.fromUTF8? (ByteArray.empty : ByteArray) = some "" from rfl]
  rw [arithOperand, h1]
  have hp : parseArith "" = some (.lit 0) := parseArith_empty
  simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]

/-- `5 -eq 05` compares the arithmetic values, not the spellings. -/
theorem matchArith_eq_of_lit {env : Env} :
    matchArith env .eq ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some true := by
  have h5 : arithOperand env ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩ = some (5, env) :=
    arithOperand_lit env
  have h05 : arithOperand env ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some (5, env) := by
    have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some "05" := by
      simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, h1]
    have hp : parseArith "05" = some (.lit 5) := parseArith_05
    simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]
  simp only [matchArith, h5, h05]
  rfl

/-- `hello -eq 1` is false: a non-numeric operand reads as `0`. -/
theorem matchArith_nonNumeric_eq {env : Env}
    (henv : Env.lookup env "hello" = none) :
    matchArith env .eq ⟨⟨0, 0⟩, [.literal "hello".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some false := by
  have hh : arithOperand env ⟨⟨0, 0⟩, [.literal "hello".toUTF8]⟩ = some (0, env) := by
    have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "hello".toUTF8]⟩ = some "hello" := by
      simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, h1]
    have hp : parseArith "hello" = some (.var "hello") := parseArith_hello
    have he : evalArithDefault env (.var "hello") = .ok 0 env := by
      unfold evalArithDefault defaultFuel
      simp [evalArith, lookupArith, henv]
    simp [evalArithText, hp, he]
  have h1 : arithOperand env ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some (1, env) := by
    have hs : staticString? env ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some "1" := by
      simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, hs]
    have hp : parseArith "1" = some (.lit 1) := parseArith_one
    simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]
  simp only [matchArith, hh, h1]
  rfl


/-- The empty arm leaves the subject unchanged, at any fuel. -/
theorem armRemsFuel_nil (f : Nat) (bs : List UInt8) :
    armRemsFuel f ([] : List PatPart) bs = [bs] := armRemsFuel.eq_1 _ _

/-- The empty pattern matches only the empty subject. -/
theorem matchPartsFuel_nil_nil (f : Nat) :
    matchPartsFuel f ([] : List PatPart) ([] : List UInt8) = true :=
  matchPartsFuel.eq_1 _

theorem matchPartsFuel_nil_cons (f : Nat) (b : UInt8) (bs : List UInt8) :
    matchPartsFuel f ([] : List PatPart) (b :: bs) = false :=
  matchPartsFuel.eq_2 _ _ _

/-- A single literal token matches exactly its byte. -/
theorem matchPartsFuel_lit {f : Nat} (hf : 1 ≤ f) :
    matchPartsFuel f [.toks [.lit 97]] [97] = true ∧
    matchPartsFuel f [.toks [.lit 97]] [98] = false ∧
    matchPartsFuel f [.toks [.lit 97]] ([] : List UInt8) = false := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [matchPartsFuel.eq_4]
    simp only [List.any_eq_true]
    refine ⟨[], ?_, ?_⟩
    · simp [splitToks, tokMatches]
    · exact matchPartsFuel_nil_nil _
  · rw [matchPartsFuel.eq_4]
    simp [splitToks, tokMatches]
  · rw [matchPartsFuel.eq_4]
    simp [splitToks]

/-- An arm of one literal token leaves exactly the empty
remainder on its byte, and nothing otherwise. -/
theorem armRemsFuel_lit {f : Nat} (hf : 1 ≤ f) :
    armRemsFuel f [.toks [.lit 97]] [97] = [[]] ∧
    armRemsFuel f [.toks [.lit 97]] [98] = ([] : List (List UInt8)) ∧
    armRemsFuel f [.toks [.lit 97]] ([] : List UInt8) = [] := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [armRemsFuel.eq_3]
    simp [splitToks, tokMatches, armRemsFuel_nil]
  · rw [armRemsFuel.eq_3]
    simp [splitToks, tokMatches]
  · rw [armRemsFuel.eq_3]
    simp [splitToks]

/-- `!(a)` rejects the byte `a` in full and accepts `b`: the
extglob leaves the whole subject only when no alternative
matches a prefix in full. -/
theorem patMatches_except_singleton :
    patMatches [.ext .except ⟨[.toks [.lit 97]], []⟩] [97] = false ∧
    patMatches [.ext .except ⟨[.toks [.lit 97]], []⟩] [98] = true := by
  have hsize : patPartsSize [.ext .except ⟨[.toks [.lit 97]], []⟩] = 3 := by rfl
  constructor
  · unfold patMatches
    rw [hsize]
    show matchPartsFuel 5 [.ext .except ⟨[.toks [.lit 97]], []⟩] [97] = false
    rw [matchPartsFuel.eq_5]
    have hex : extRemsFuel 4 .except ⟨[.toks [.lit 97]], []⟩ [97] = [[97]] := by
      have h97' := (matchPartsFuel_lit (f := 3) (by omega)).1
      have hnil' := (matchPartsFuel_lit (f := 3) (by omega)).2.2
      rw [extRemsFuel.eq_6]
      have hsp : splitPrefixes [97] = [([], [97]), ([97], [])] := by simp [splitPrefixes]
      rw [hsp]
      show List.filterMap (fun x => if ([[.toks [.lit 97]]].any fun arm => matchPartsFuel 3 arm x.fst) = true then none else some x.snd)
          [([], [97]), ([97], [])] = [[97]]
      simp only [List.filterMap_cons, List.filterMap_nil]
      have h1 : ([[.toks [.lit 97]]].any fun arm => matchPartsFuel 3 arm ([] : List UInt8)) = false := by
        simp [hnil']
      have h2 : ([[.toks [.lit 97]]].any fun arm => matchPartsFuel 3 arm [97]) = true := by
        simp [h97']
      rw [h1, h2]
      decide
    rw [hex]
    simp [matchPartsFuel_nil_cons]
  · unfold patMatches
    rw [hsize]
    show matchPartsFuel 5 [.ext .except ⟨[.toks [.lit 97]], []⟩] [98] = true
    rw [matchPartsFuel.eq_5]
    have hex : extRemsFuel 4 .except ⟨[.toks [.lit 97]], []⟩ [98] = [[98], []] := by
      have h98' := (matchPartsFuel_lit (f := 3) (by omega)).2.1
      have hnil' := (matchPartsFuel_lit (f := 3) (by omega)).2.2
      rw [extRemsFuel.eq_6]
      have hsp : splitPrefixes [98] = [([], [98]), ([98], [])] := by simp [splitPrefixes]
      rw [hsp]
      show List.filterMap (fun x => if ([[.toks [.lit 97]]].any fun arm => matchPartsFuel 3 arm x.fst) = true then none else some x.snd)
          [([], [98]), ([98], [])] = [[98], []]
      simp only [List.filterMap_cons, List.filterMap_nil]
      have h1 : ([[.toks [.lit 97]]].any fun arm => matchPartsFuel 3 arm ([] : List UInt8)) = false := by
        simp [hnil']
      have h2 : ([[.toks [.lit 97]]].any fun arm => matchPartsFuel 3 arm [98]) = false := by
        simp [h98']
      rw [h1, h2]
      decide
    rw [hex]
    simp [matchPartsFuel_nil_nil, matchPartsFuel_nil_cons]

/-- `?(a)` and `*(a)` match the empty subject; `+(a)` matches
`a` but not the empty subject. -/
theorem patMatches_extglob_repetitions :
    patMatches [.ext .optional ⟨[.toks [.lit 97]], []⟩] ([] : List UInt8) = true ∧
    patMatches [.ext .zeroOrMore ⟨[.toks [.lit 97]], []⟩] ([] : List UInt8) = true ∧
    patMatches [.ext .oneOrMore ⟨[.toks [.lit 97]], []⟩] [97] = true ∧
    patMatches [.ext .oneOrMore ⟨[.toks [.lit 97]], []⟩] ([] : List UInt8) = false := by
  have hsize : patPartsSize [.ext .optional ⟨[.toks [.lit 97]], []⟩] = 3 := by rfl
  have hsize2 : patPartsSize [.ext .zeroOrMore ⟨[.toks [.lit 97]], []⟩] = 3 := by rfl
  have hsize3 : patPartsSize [.ext .oneOrMore ⟨[.toks [.lit 97]], []⟩] = 3 := by rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold patMatches
    rw [hsize]
    show matchPartsFuel 4 [.ext .optional ⟨[.toks [.lit 97]], []⟩] ([] : List UInt8) = true
    rw [matchPartsFuel.eq_5]
    have h : extRemsFuel 3 .optional ⟨[.toks [.lit 97]], []⟩ ([] : List UInt8) = [[]] := by
      rw [extRemsFuel.eq_2]
      simp only [OneOrMore.first]
      rw [(armRemsFuel_lit (f := 2) (by omega)).2.2]
      rfl
    rw [h]
    simp [matchPartsFuel_nil_nil]
  · unfold patMatches
    rw [hsize2]
    show matchPartsFuel 4 [.ext .zeroOrMore ⟨[.toks [.lit 97]], []⟩] ([] : List UInt8) = true
    rw [matchPartsFuel.eq_5]
    have h : extRemsFuel 3 .zeroOrMore ⟨[.toks [.lit 97]], []⟩ ([] : List UInt8) = [[]] := by
      rw [extRemsFuel.eq_4]
      simp only [OneOrMore.toList, List.flatMap_cons, List.flatMap_nil]
      rw [(armRemsFuel_lit (f := 2) (by omega)).2.2]
      simp
    rw [h]
    simp [matchPartsFuel_nil_nil]
  · unfold patMatches
    rw [hsize3]
    show matchPartsFuel 5 [.ext .oneOrMore ⟨[.toks [.lit 97]], []⟩] [97] = true
    rw [matchPartsFuel.eq_5]
    have h : extRemsFuel 4 .oneOrMore ⟨[.toks [.lit 97]], []⟩ [97] = [[], []] := by
      have hz3 : extRemsFuel 3 .zeroOrMore ⟨[.toks [.lit 97]], []⟩ ([] : List UInt8) = [[]] := by
        rw [extRemsFuel.eq_4]
        simp only [OneOrMore.toList, List.flatMap_cons, List.flatMap_nil]
        rw [(armRemsFuel_lit (f := 2) (by omega)).2.2]
        simp
      rw [extRemsFuel.eq_5]
      simp only [OneOrMore.toList, List.flatMap_cons, List.flatMap_nil]
      rw [(armRemsFuel_lit (f := 3) (by omega)).1]
      simp only [List.flatMap_cons, List.flatMap_nil]
      rw [hz3]
      simp
    rw [h]
    simp [matchPartsFuel_nil_nil]
  · unfold patMatches
    rw [hsize3]
    show matchPartsFuel 4 [.ext .oneOrMore ⟨[.toks [.lit 97]], []⟩] ([] : List UInt8) = false
    rw [matchPartsFuel.eq_5]
    have h : extRemsFuel 3 .oneOrMore ⟨[.toks [.lit 97]], []⟩ ([] : List UInt8) = [] := by
      rw [extRemsFuel.eq_5]
      simp only [OneOrMore.toList, List.flatMap_cons, List.flatMap_nil]
      rw [(armRemsFuel_lit (f := 2) (by omega)).2.2]
      simp
    rw [h]
    simp

/-- An empty arm makes `+()` match the empty subject, as in Bash:
one repetition of the empty alternative consumes nothing. -/
theorem patMatches_oneOrMore_empty_arm :
    patMatches [.ext .oneOrMore ⟨[], []⟩] ([] : List UInt8) = true := by
  have hsize : patPartsSize [.ext .oneOrMore ⟨[], []⟩] = 1 := by rfl
  unfold patMatches
  rw [hsize]
  show matchPartsFuel 2 [.ext .oneOrMore ⟨[], []⟩] ([] : List UInt8) = true
  rw [matchPartsFuel.eq_5]
  have h : extRemsFuel 1 .oneOrMore ⟨[], []⟩ ([] : List UInt8) = [[]] := by
    rw [extRemsFuel.eq_5]
    simp only [OneOrMore.toList, List.flatMap_cons, List.flatMap_nil]
    rw [armRemsFuel_nil]
    simp only [List.flatMap_cons, List.flatMap_nil]
    rw [extRemsFuel.eq_1]
    simp
  rw [h]
  simp [matchPartsFuel_nil_nil]

/-- The two arms of `@(a|b)`, for the exactly-one theorem. -/
def abArms : OneOrMore (List PatPart) :=
  { first := [.toks [.lit 97]], rest := [[.toks [.lit 98]]] }

/-- `@(a|b)*` matches `abc` (one alternative, then `*`) and
rejects `xyz` (no first alternative). -/
theorem patMatches_exactlyOne_then_all :
    patMatches [.ext .exactlyOne abArms, .toks [.all]] [97, 98, 99] = true ∧
    patMatches [.ext .exactlyOne abArms, .toks [.all]] [120, 121, 122] = false := by
  have hsize : patPartsSize [.ext .exactlyOne abArms, .toks [.all]] = 7 := by rfl
  constructor
  · unfold patMatches
    rw [hsize]
    show matchPartsFuel 11 [.ext .exactlyOne abArms, .toks [.all]] [97, 98, 99] = true
    rw [matchPartsFuel.eq_5]
    have h : extRemsFuel 10 .exactlyOne abArms [97, 98, 99] = [[98, 99]] := by
      rw [extRemsFuel.eq_3]
      show armRemsFuel 9 abArms.first [97, 98, 99] ++
          List.flatMap (fun arm => armRemsFuel 9 arm [97, 98, 99]) abArms.rest = [[98, 99]]
      have hA : armRemsFuel 9 [.toks [.lit 97]] [97, 98, 99] = [[98, 99]] := by
        rw [armRemsFuel.eq_3]
        simp [splitToks, tokMatches, armRemsFuel_nil]
      have hB : armRemsFuel 9 [.toks [.lit 98]] [97, 98, 99] = ([] : List (List UInt8)) := by
        rw [armRemsFuel.eq_3]
        simp [splitToks, tokMatches]
      show armRemsFuel 9 [.toks [.lit 97]] [97, 98, 99] ++
          List.flatMap (fun arm => armRemsFuel 9 arm [97, 98, 99]) [[.toks [.lit 98]]] = [[98, 99]]
      simp only [List.flatMap_cons, List.flatMap_nil]
      rw [hA, hB]
      simp
    rw [h]
    simp only [List.any_eq_true]
    refine ⟨[98, 99], by simp, ?_⟩
    rw [matchPartsFuel.eq_4]
    simp only [List.any_eq_true]
    refine ⟨[], ?_, ?_⟩
    · simp [splitToks]
    · exact matchPartsFuel_nil_nil _
  · unfold patMatches
    rw [hsize]
    show matchPartsFuel 11 [.ext .exactlyOne abArms, .toks [.all]] [120, 121, 122] = false
    rw [matchPartsFuel.eq_5]
    have h : extRemsFuel 10 .exactlyOne abArms [120, 121, 122] = ([] : List (List UInt8)) := by
      rw [extRemsFuel.eq_3]
      show armRemsFuel 9 abArms.first [120, 121, 122] ++
          List.flatMap (fun arm => armRemsFuel 9 arm [120, 121, 122]) abArms.rest = []
      have hA : armRemsFuel 9 [.toks [.lit 97]] [120, 121, 122] = ([] : List (List UInt8)) := by
        rw [armRemsFuel.eq_3]
        simp [splitToks, tokMatches]
      have hB : armRemsFuel 9 [.toks [.lit 98]] [120, 121, 122] = ([] : List (List UInt8)) := by
        rw [armRemsFuel.eq_3]
        simp [splitToks, tokMatches]
      show armRemsFuel 9 [.toks [.lit 97]] [120, 121, 122] ++
          List.flatMap (fun arm => armRemsFuel 9 arm [120, 121, 122]) [[.toks [.lit 98]]] = []
      simp only [List.flatMap_cons, List.flatMap_nil]
      rw [hA, hB]
      simp
    rw [h]
    simp


/-- The shared boundary leaves a first class alone when the next
part is a closing `]` literal: `[[:alpha:]][[:digit:]]` is two
classes, the first consumed here and the second left as the
remainder. -/
theorem consumeBracketParts_separate_first (b1 b2 : ByteArray)
    (hopen : bracketStillOpen [.literal b1] = true) :
    consumeBracketParts false
        [.bracket [.literal b1], .literal (List.toByteArray [93]),
         .bracket [.literal b2], .literal (List.toByteArray [93])] =
      some ([.literal b1],
            [.bracket [.literal b2], .literal (List.toByteArray [93])], []) := by
  show consumeBracketParts false
      (.bracket [.literal b1] :: .literal (List.toByteArray [93]) ::
        (.bracket [.literal b2] :: .literal (List.toByteArray [93]) :: [])) = _
  rw [consumeBracketParts]
  rw [if_neg (by simp [hopen]), if_pos hopen]
  have hspan : (List.toByteArray [93]).toList.span (fun c => c != 93) = ([], [93]) := by
    rw [byteArray_toList_eq_data_toList]
    decide
  rw [hspan]
  rfl

/-- The shared boundary joins adjacent `.bracket` parts while the
first class is still open: `[[:alpha:][:digit:]]` is one class,
consumed whole. -/
theorem consumeBracketParts_joined (b1 b2 : ByteArray)
    (hopen : bracketStillOpen [.literal b1] = true)
    (hopen2 : bracketStillOpen [.literal b2] = true) :
    consumeBracketParts false
        [.bracket [.literal b1], .bracket [.literal b2],
         .literal (List.toByteArray [93])] =
      some ([.literal b1, .bracket [.literal b2]], [], []) := by
  show consumeBracketParts false
      (.bracket [.literal b1] :: .bracket [.literal b2] ::
        .literal (List.toByteArray [93]) :: []) = _
  rw [consumeBracketParts]
  rw [if_neg (by simp [hopen])]
  have hrec : consumeBracketParts true
      (.bracket [.literal b2] :: .literal (List.toByteArray [93]) :: []) =
      some ([.bracket [.literal b2]], [], []) := by
    rw [consumeBracketParts]
    rw [if_neg (by simp), if_pos hopen2]
    have hspan : (List.toByteArray [93]).toList.span (fun c => c != 93) = ([], [93]) := by
      rw [byteArray_toList_eq_data_toList]
      decide
    rw [hspan]
    rfl
  rw [hrec]
  rfl


/-- Two separate bracket tokens consume two characters. -/
theorem patMatches_two_bracket_singleton (a b : UInt8)
    (ha : bracketItemMatches (BracketItem.posix [97, 108, 112, 104, 97, 58]) a = true)
    (hb : bracketItemMatches (BracketItem.posix [100, 105, 103, 105, 116, 58]) b = true) :
    patMatches [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
                       .bracket false [.posix [100, 105, 103, 105, 116, 58]]]]
      [a, b] = true := by
  unfold patMatches
  have hsize : patPartsSize [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
                       .bracket false [.posix [100, 105, 103, 105, 116, 58]]]] = 3 := rfl
  rw [hsize]
  show matchPartsFuel 6
      [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
              .bracket false [.posix [100, 105, 103, 105, 116, 58]]]] [a, b] = true
  rw [matchPartsFuel.eq_4]
  have hsplit : splitToks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
                            .bracket false [.posix [100, 105, 103, 105, 116, 58]]] [a, b] = [[]] := by
    rw [splitToks.eq_def]
    simp [tokMatches, bracketMatch, bracketContains, ha]
    rw [splitToks.eq_def]
    simp [tokMatches, bracketMatch, bracketContains, hb]
    rw [splitToks.eq_def]
  rw [hsplit]
  simp [matchPartsFuel]

/-- Two separate bracket tokens cannot match a one-character
subject. -/
theorem patMatches_two_brackets_reject_one (a : UInt8)
    (ha : bracketItemMatches (BracketItem.posix [97, 108, 112, 104, 97, 58]) a = true) :
    patMatches [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
                       .bracket false [.posix [100, 105, 103, 105, 116, 58]]]]
      [a] = false := by
  unfold patMatches
  have hsize : patPartsSize [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
                       .bracket false [.posix [100, 105, 103, 105, 116, 58]]]] = 3 := rfl
  rw [hsize]
  show matchPartsFuel 5
      [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
              .bracket false [.posix [100, 105, 103, 105, 116, 58]]]] [a] = false
  rw [matchPartsFuel.eq_4]
  have hsplit : splitToks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
                            .bracket false [.posix [100, 105, 103, 105, 116, 58]]] [a] = [] := by
    rw [splitToks.eq_def]
    simp [tokMatches, bracketMatch, bracketContains, ha]
    rw [splitToks.eq_def]
  rw [hsplit]
  rfl

/-- One bracket token with two POSIX items consumes one
character. -/
theorem patMatches_joined_one (a : UInt8)
    (ha : bracketItemMatches (BracketItem.posix [97, 108, 112, 104, 97, 58]) a = true) :
    patMatches [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                                        .posix [100, 105, 103, 105, 116, 58]]]]
      [a] = true := by
  unfold patMatches
  have hsize : patPartsSize [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                                        .posix [100, 105, 103, 105, 116, 58]]]] = 2 := rfl
  rw [hsize]
  show matchPartsFuel 4
      [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                              .posix [100, 105, 103, 105, 116, 58]]]] [a] = true
  rw [matchPartsFuel.eq_4]
  have hsplit : splitToks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                            .posix [100, 105, 103, 105, 116, 58]]] [a] = [[]] := by
    rw [splitToks.eq_def]
    simp [tokMatches, bracketMatch, bracketContains, ha]
    rw [splitToks.eq_def]
  rw [hsplit]
  simp [matchPartsFuel]

/-- One bracket token cannot match a two-character subject. -/
theorem patMatches_joined_reject_two (a b : UInt8) :
    patMatches [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                                        .posix [100, 105, 103, 105, 116, 58]]]]
      [a, b] = false := by
  unfold patMatches
  have hsize : patPartsSize [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                                        .posix [100, 105, 103, 105, 116, 58]]]] = 2 := rfl
  rw [hsize]
  show matchPartsFuel 5
      [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                              .posix [100, 105, 103, 105, 116, 58]]]] [a, b] = false
  rw [matchPartsFuel.eq_4]
  have hsplit : splitToks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                            .posix [100, 105, 103, 105, 116, 58]]] [a, b] = [] ∨
      splitToks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                            .posix [100, 105, 103, 105, 116, 58]]] [a, b] = [[b]] := by
    by_cases hm : tokMatches (.bracket false [.posix [97, 108, 112, 104, 97, 58],
                              .posix [100, 105, 103, 105, 116, 58]]) a = true
    · right
      rw [splitToks.eq_def]
      simp only [hm, if_true]
      rw [splitToks.eq_1]
    · left
      simp [splitToks, hm]
  rcases hsplit with hsplit | hsplit
  · rw [hsplit]
    rfl
  · rw [hsplit]
    simp [matchPartsFuel]

/-- The separated pattern accepts `a7`: `[[:alpha:]]` matches
`a`, then `[[:digit:]]` matches `7`. -/
theorem patMatches_separate_a7 :
    patMatches [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
                       .bracket false [.posix [100, 105, 103, 105, 116, 58]]]]
      [97, 55] = true :=
  patMatches_two_bracket_singleton 97 55
    (by rw [bracketItemMatches, posixClassContains]; decide)
    (by rw [bracketItemMatches, posixClassContains]; decide)

/-- The joined pattern accepts `a`: one class, one character. -/
theorem patMatches_joined_a :
    patMatches [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58],
                                        .posix [100, 105, 103, 105, 116, 58]]]]
      [97] = true :=
  patMatches_joined_one 97 (by rw [bracketItemMatches, posixClassContains]; decide)

end BashLean.Semantics
