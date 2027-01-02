import BashLean.Semantics.Conditional
import BashLean.Semantics.ByteList
import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.ArithParseFacts
import BashLean.Semantics.ControlFlowProofs
import BashLean.Semantics.BraceProofs

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Conditional pattern and numeric comparisons -/

theorem toByteArray_toList (l : List UInt8) :
    (List.toByteArray l).toList = l := by
  rw [byteArray_toList_eq_data_toList]
  have hdata : ∀ (l : List UInt8), l.toByteArray.data = { toList := l } := by
    intro l
    fun_induction List.toByteArray.loop l ByteArray.empty with
    | case1 => simp [List.toByteArray.loop]
    | case2 => simp_all
  rw [hdata]

theorem compilePatParts_star (env : Env) :
    compilePatParts env [.star] = some [.toks [.all]] := by
  show compilePatPartsFuel env true 128 [.star] = _
  rw [compilePatPartsFuel.eq_def]
  simp [compilePatSeg, compilePatSegFuel, compilePatPartsFuel]

/-- The inner parts of a POSIX class as the parser emits them,
built from byte lists directly. -/
private def posixParts (name : List UInt8) : List WordPart :=
  [.literal (List.toByteArray ([91, 58] ++ name ++ [58]))]

/-- The part list of a closed POSIX class plus its closing
literal, as the parser emits them. -/
private def posixClassPart (name : List UInt8) : List WordPart :=
  [.bracket (posixParts name), .literal (List.toByteArray [93])]

/-- A bracket whose bytes are one POSIX class compiles to a
single POSIX item. The byte list is the parser's inner literal
`[`:name`:` closed by the separating `]`. -/
private theorem bracketTok_alpha : bracketTok
    [.literal (List.toByteArray [91, 58, 97, 108, 112, 104, 97, 58])] =
    some (.bracket false [.posix [97, 108, 112, 104, 97, 58]]) := by
  have htoList : (List.toByteArray [91, 58, 97, 108, 112, 104, 97, 58]).toList =
      [91, 58, 97, 108, 112, 104, 97, 58] := by
    rw [byteArray_toList_eq_data_toList]
    rfl
  have hname : posixName [97, 108, 112, 104, 97, 58, 93, 93] =
      some ([97, 108, 112, 104, 97, 58], [93]) := by
    unfold posixName
    simp [posixName]
  have hnil : bracketBytes ([] : List WordPart) = some [] := by
    rw [bracketBytes.eq_def]
  have hb : bracketBytes
      [.literal (List.toByteArray [91, 58, 97, 108, 112, 104, 97, 58])] =
      some [91, 58, 97, 108, 112, 104, 97, 58, 93] := by
    rw [bracketBytes.eq_def]
    dsimp only
    rw [hnil]
    simp only [htoList]
    rfl
  unfold bracketTok
  simp only [htoList]
  unfold bracketTokFrom
  rw [hb]
  show (match bracketItems false [] ([91, 58, 97, 108, 112, 104, 97, 58, 93] ++ [93]) with
    | some (tok, []) => some tok
    | _ => none) = _
  unfold bracketItems
  simp [bracketItemsFuel, hname]

private theorem bracketTok_digit : bracketTok
    [.literal (List.toByteArray [91, 58, 100, 105, 103, 105, 116, 58])] =
    some (.bracket false [.posix [100, 105, 103, 105, 116, 58]]) := by
  have htoList : (List.toByteArray [91, 58, 100, 105, 103, 105, 116, 58]).toList =
      [91, 58, 100, 105, 103, 105, 116, 58] := by
    rw [byteArray_toList_eq_data_toList]
    rfl
  have hname : posixName [100, 105, 103, 105, 116, 58, 93, 93] =
      some ([100, 105, 103, 105, 116, 58], [93]) := by
    unfold posixName
    simp [posixName]
  have hnil : bracketBytes ([] : List WordPart) = some [] := by
    rw [bracketBytes.eq_def]
  have hb : bracketBytes
      [.literal (List.toByteArray [91, 58, 100, 105, 103, 105, 116, 58])] =
      some [91, 58, 100, 105, 103, 105, 116, 58, 93] := by
    rw [bracketBytes.eq_def]
    dsimp only
    rw [hnil]
    simp only [htoList]
    rfl
  unfold bracketTok
  simp only [htoList]
  unfold bracketTokFrom
  rw [hb]
  show (match bracketItems false [] ([91, 58, 100, 105, 103, 105, 116, 58, 93] ++ [93]) with
    | some (tok, []) => some tok
    | _ => none) = _
  unfold bracketItems
  simp [bracketItemsFuel, hname]

/-- A bracket holding two adjacent POSIX classes compiles to
one bracket token with both items. -/
private theorem bracketTok_unionAlphaDigit : bracketTok
    [.literal (List.toByteArray [91, 58, 97, 108, 112, 104, 97, 58]),
     .bracket [.literal (List.toByteArray [58, 100, 105, 103, 105, 116, 58])]] =
    some (.bracket false
      [.posix [97, 108, 112, 104, 97, 58], .posix [100, 105, 103, 105, 116, 58]]) := by
  have htoList1 : (List.toByteArray [91, 58, 97, 108, 112, 104, 97, 58]).toList =
      [91, 58, 97, 108, 112, 104, 97, 58] := by
    rw [byteArray_toList_eq_data_toList]
    rfl
  have htoList2 : (List.toByteArray [58, 100, 105, 103, 105, 116, 58]).toList =
      [58, 100, 105, 103, 105, 116, 58] := by
    rw [byteArray_toList_eq_data_toList]
    rfl
  have hname1 : posixName [97, 108, 112, 104, 97, 58, 93, 91, 58, 100, 105, 103, 105, 116, 58, 93, 93] =
      some ([97, 108, 112, 104, 97, 58], [91, 58, 100, 105, 103, 105, 116, 58, 93, 93]) := by
    unfold posixName
    simp [posixName]
  have hname2 : posixName [100, 105, 103, 105, 116, 58, 93, 93] =
      some ([100, 105, 103, 105, 116, 58], [93]) := by
    unfold posixName
    simp [posixName]
  have hnil : bracketBytes ([] : List WordPart) = some [] := by
    rw [bracketBytes.eq_def]
  have hinner : bracketBytes [.literal (List.toByteArray [58, 100, 105, 103, 105, 116, 58])] =
      some [58, 100, 105, 103, 105, 116, 58] := by
    rw [bracketBytes.eq_def]
    dsimp only
    rw [hnil]
    simp only [htoList2]
    rfl
  have hb : bracketBytes
      [.literal (List.toByteArray [91, 58, 97, 108, 112, 104, 97, 58]),
       .bracket [.literal (List.toByteArray [58, 100, 105, 103, 105, 116, 58])]] =
      some [91, 58, 97, 108, 112, 104, 97, 58, 93, 91, 58, 100, 105, 103, 105, 116, 58, 93] := by
    rw [bracketBytes.eq_def]
    dsimp only
    rw [bracketBytes.eq_def]
    dsimp only
    rw [hinner, hnil]
    simp [htoList1]
  unfold bracketTok
  simp only [htoList1]
  unfold bracketTokFrom
  rw [hb]
  show (match bracketItems false []
      ([91, 58, 97, 108, 112, 104, 97, 58, 93, 91, 58, 100, 105, 103, 105, 116, 58, 93] ++ [93]) with
    | some (tok, []) => some tok
    | _ => none) = _
  unfold bracketItems
  simp [bracketItemsFuel, hname1, hname2]

/-- Two POSIX classes separated by a closing `]` compile to
two bracket tokens, so the pattern consumes two characters.
The union `[[:alpha:][:digit:]]` inside one bracket compiles
to one token and matches one character. -/
theorem compilePatParts_separatePosix (env : Env) :
    compilePatParts env
        (posixClassPart [97, 108, 112, 104, 97] ++
          posixClassPart [100, 105, 103, 105, 116]) =
      some [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
        .bracket false [.posix [100, 105, 103, 105, 116, 58]]]] := by
  show compilePatPartsFuel env true 320
    [.bracket (posixParts [97, 108, 112, 104, 97]),
      .literal (List.toByteArray [93]),
      .bracket (posixParts [100, 105, 103, 105, 116]),
      .literal (List.toByteArray [93])] = _
  rw [compilePatPartsFuel.eq_def]
  show (match compilePatSeg env true
      [.bracket (posixParts [97, 108, 112, 104, 97]),
        .literal (List.toByteArray [93]),
        .bracket (posixParts [100, 105, 103, 105, 116]),
        .literal (List.toByteArray [93])] with
    | none => none
    | some (toks, rest) =>
      match compilePatPartsFuel env true 319 rest with
      | none => none
      | some restParts => some (PatPart.toks toks :: restParts)) = _
  have hseg : compilePatSeg env true
      [.bracket (posixParts [97, 108, 112, 104, 97]),
        .literal (List.toByteArray [93]),
        .bracket (posixParts [100, 105, 103, 105, 116]),
        .literal (List.toByteArray [93])] =
      some ([.bracket false [.posix [97, 108, 112, 104, 97, 58]],
        .bracket false [.posix [100, 105, 103, 105, 116, 58]]], []) := by
    have hfirst : compileBracketTok (posixParts [97, 108, 112, 104, 97])
        [.literal (List.toByteArray [93]),
          .bracket (posixParts [100, 105, 103, 105, 116]),
          .literal (List.toByteArray [93])] =
        some (.bracket false [.posix [97, 108, 112, 104, 97, 58]],
          [.bracket (posixParts [100, 105, 103, 105, 116]),
            .literal (List.toByteArray [93])]) := by
      unfold compileBracketTok
      dsimp only
      simp [bracketStillOpen, bracketClosedBy, bracketTok, bracketTokFrom,
        bracketBytes, bracketItems, bracketItemsFuel, posixName, bracketTailParts,
        posixParts, toByteArray_toList]
    have hsecond : compileBracketTok (posixParts [100, 105, 103, 105, 116])
        [.literal (List.toByteArray [93])] =
        some (.bracket false [.posix [100, 105, 103, 105, 116, 58]], []) := by
      unfold compileBracketTok
      dsimp only
      simp [bracketStillOpen, bracketClosedBy, bracketTok, bracketTokFrom,
        bracketBytes, bracketItems, bracketItemsFuel, posixName, bracketTailParts,
        posixParts, toByteArray_toList]
    show compilePatSegFuel env true 5
      [.bracket (posixParts [97, 108, 112, 104, 97]),
        .literal (List.toByteArray [93]),
        .bracket (posixParts [100, 105, 103, 105, 116]),
        .literal (List.toByteArray [93])] = _
    rw [compilePatSegFuel.eq_def]
    dsimp only
    rw [hfirst]
    dsimp only
    rw [compilePatSegFuel.eq_def]
    dsimp only
    rw [hsecond]
    dsimp only
    rw [compilePatSegFuel.eq_def]
  rw [hseg]
  dsimp only
  rw [compilePatPartsFuel.eq_def]

/-- A union of two POSIX classes inside one bracket compiles
to a single bracket token. -/
theorem compilePatParts_unionPosix (env : Env) :
    compilePatParts env
        ([.bracket (posixParts [97, 108, 112, 104, 97]),
          .bracket [.literal (List.toByteArray [58, 100, 105, 103, 105, 116, 58])],
          .literal (List.toByteArray [93])] : List WordPart) =
      some [.toks [.bracket false
        [.posix [97, 108, 112, 104, 97, 58], .posix [100, 105, 103, 105, 116, 58]]]] := by
  have hseg : compilePatSeg env true
      [.bracket (posixParts [97, 108, 112, 104, 97]),
        .bracket [.literal (List.toByteArray [58, 100, 105, 103, 105, 116, 58])],
        .literal (List.toByteArray [93])] =
      some ([.bracket false
        [.posix [97, 108, 112, 104, 97, 58], .posix [100, 105, 103, 105, 116, 58]]], []) := by
    have htok : compileBracketTok (posixParts [97, 108, 112, 104, 97])
        [.bracket [.literal (List.toByteArray [58, 100, 105, 103, 105, 116, 58])],
          .literal (List.toByteArray [93])] =
        some (.bracket false
          [.posix [97, 108, 112, 104, 97, 58], .posix [100, 105, 103, 105, 116, 58]], []) := by
      unfold compileBracketTok
      dsimp only
      simp [bracketStillOpen, bracketClosedBy, bracketTok, bracketTokFrom,
        bracketBytes, bracketItems, bracketItemsFuel, posixName, bracketTailParts,
        posixParts, bracketRun, toByteArray_toList]
    show compilePatSegFuel env true 4
      [.bracket (posixParts [97, 108, 112, 104, 97]),
        .bracket [.literal (List.toByteArray [58, 100, 105, 103, 105, 116, 58])],
        .literal (List.toByteArray [93])] = _
    rw [compilePatSegFuel.eq_def]
    dsimp only
    rw [htok]
    dsimp only
    rw [compilePatSegFuel.eq_def]
  show compilePatPartsFuel env true 256
    [.bracket (posixParts [97, 108, 112, 104, 97]),
      .bracket [.literal (List.toByteArray [58, 100, 105, 103, 105, 116, 58])],
      .literal (List.toByteArray [93])] = _
  rw [compilePatPartsFuel.eq_def]
  show (match compilePatSeg env true
      [.bracket (posixParts [97, 108, 112, 104, 97]),
        .bracket [.literal (List.toByteArray [58, 100, 105, 103, 105, 116, 58])],
        .literal (List.toByteArray [93])] with
    | none => none
    | some (toks, rest) =>
      match compilePatPartsFuel env true 255 rest with
      | none => none
      | some restParts => some (PatPart.toks toks :: restParts)) = _
  rw [hseg]
  dsimp only
  rw [compilePatPartsFuel.eq_def]

/-- The two-token separated pattern matches `a7` but not `a`
or `7`: the first token must consume one character and the
second must consume another. -/
theorem patMatches_separatePosix :
    patMatches [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
        .bracket false [.posix [100, 105, 103, 105, 116, 58]]]] [97, 55] = true ∧
    patMatches [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
        .bracket false [.posix [100, 105, 103, 105, 116, 58]]]] [97] = false ∧
    patMatches [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
        .bracket false [.posix [100, 105, 103, 105, 116, 58]]]] [55] = false := by
  have hAlpha97 : bracketMatch false [.posix [97, 108, 112, 104, 97, 58]] 97 = true := by
    simp [bracketMatch, bracketContains, bracketItemMatches, posixClassContains]
  have hAlpha55 : bracketMatch false [.posix [97, 108, 112, 104, 97, 58]] 55 = false := by
    simp [bracketMatch, bracketContains, bracketItemMatches, posixClassContains]
  have hDigit55 : bracketMatch false [.posix [100, 105, 103, 105, 116, 58]] 55 = true := by
    simp [bracketMatch, bracketContains, bracketItemMatches, posixClassContains]
  have hDigit97 : bracketMatch false [.posix [100, 105, 103, 105, 116, 58]] 97 = false := by
    simp [bracketMatch, bracketContains, bracketItemMatches, posixClassContains]
  unfold patMatches
  rw [show patPartsSize [.toks [.bracket false [.posix [97, 108, 112, 104, 97, 58]],
      .bracket false [.posix [100, 105, 103, 105, 116, 58]]]] = 3 from rfl]
  refine ⟨?_, ?_, ?_⟩
  · rw [matchPartsFuel.eq_def]
    simp [splitToks, tokMatches, hAlpha97, hDigit55, matchPartsFuel]
  · rw [matchPartsFuel.eq_def]
    simp [splitToks, tokMatches, hAlpha97, hDigit97, matchPartsFuel]
  · rw [matchPartsFuel.eq_def]
    simp [splitToks, tokMatches, hAlpha55, matchPartsFuel]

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
    arithOperand env ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩ = some (some 5, env) := by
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
      some (some 0, env) := by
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
      ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some (true, env) := by
  have h5 : arithOperand env ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩ = some (some 5, env) :=
    arithOperand_lit env
  have h05 : arithOperand env ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some (some 5, env) := by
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
      ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some (false, env) := by
  have hh : arithOperand env ⟨⟨0, 0⟩, [.literal "hello".toUTF8]⟩ = some (some 0, env) := by
    have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "hello".toUTF8]⟩ = some "hello" := by
      simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, h1]
    have hp : parseArith "hello" = some (.var "hello") := parseArith_hello
    have he : evalArithDefault env (.var "hello") = .ok 0 env := by
      unfold evalArithDefault defaultFuel
      simp [evalArith, lookupArith, henv]
    simp [evalArithText, hp, he]
  have h1 : arithOperand env ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some (some 1, env) := by
    have hs : staticString? env ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some "1" := by
      simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, hs]
    have hp : parseArith "1" = some (.lit 1) := parseArith_one
    simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]
  simp only [matchArith, hh, h1]
  rfl

/-- `evalArithText` on a fully evaluated parse: unfold once so the
parse fact can rewrite the `parseArith` call. -/
theorem evalArithText_of_parse {env : Env} {src : String} {e : Arith}
    (h : parseArith src = some e) :
    evalArithText env src = evalArithDefault env e := by
  unfold evalArithText
  rw [h]

/-- `1/0` errors with the environment unchanged. -/
theorem evalArithText_one_div_zero {env : Env} :
    evalArithText env "1/0" = .err env := by
  rw [evalArithText_of_parse parseArith_one_div_zero]
  unfold evalArithDefault defaultFuel
  have h1 : evalArith 999 env (.lit 1) = .ok (wrap64 1) env := evalArith_lit 999 env 1
  have h0 : evalArith 999 env (.lit 0) = .ok (wrap64 0) env := evalArith_lit 999 env 0
  rw [evalArith_div_zero h1 h0]

/-- `++X` with `X = "0"` increments to `1`, persisting the write. -/
theorem evalArithText_preInc_X {env : Env} (hx : Env.lookup env "X" = some "0") :
    evalArithText env "++X" = .ok 1 (Env.set env "X" "1") := by
  rw [evalArithText_of_parse parseArith_preInc_X]
  unfold evalArithDefault defaultFuel evalArith
  show (match lookupArith 999 env "X" with
    | ArithResult.ok v env2 => ArithResult.ok (wrap64 (v + 1)) (Env.set env2 "X" (toString (wrap64 (v + 1))))
    | ArithResult.err e2 => ArithResult.err e2) = .ok 1 (Env.set env "X" "1")
  have hlk : lookupArith 999 env "X" = (match Env.lookup env "X" with
      | none => ArithResult.ok 0 env
      | some text => evalVarText 999 env text) := by
    unfold lookupArith
    rfl
  rw [hlk]
  show (match (match Env.lookup env "X" with
      | none => ArithResult.ok 0 env
      | some text => evalVarText 999 env text) with
    | ArithResult.ok v env2 => ArithResult.ok (wrap64 (v + 1)) (Env.set env2 "X" (toString (wrap64 (v + 1))))
    | ArithResult.err e2 => ArithResult.err e2) = .ok 1 (Env.set env "X" "1")
  rw [hx]
  show (match evalVarText 999 env "0" with
    | ArithResult.ok v env2 => ArithResult.ok (wrap64 (v + 1)) (Env.set env2 "X" (toString (wrap64 (v + 1))))
    | ArithResult.err e2 => ArithResult.err e2) = .ok 1 (Env.set env "X" "1")
  have h0 : evalVarText 999 env "0" = .ok 0 env := by
    unfold evalVarText
    show (match parseArith "0" with
      | none => ArithResult.err env
      | some e => evalArith 998 env e) = .ok 0 env
    rw [parseArith_zero]
    show evalArith 998 env (Arith.lit 0) = .ok 0 env
    rw [evalArith_lit]
    simp [wrap64]
  rw [h0]
  show ArithResult.ok (wrap64 (0 + 1)) (Env.set env "X" (toString (wrap64 (0 + 1)))) = .ok 1 (Env.set env "X" "1")
  have hw : wrap64 (0 + 1) = (1 : Int) := by simp [wrap64]
  rw [hw]
  rfl

/-- A division by zero in the left operand is `false` with the
environment unchanged, and the right operand is not evaluated. -/
theorem matchArith_div_zero_left {env : Env} :
    matchArith env .eq ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "0".toUTF8]⟩ = some (false, env) := by
  have h : arithOperand env ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩ = some (none, env) := by
    have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩ = some "1/0" := by
      simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, h1]
    show (match evalArithText env "1/0" with
      | .err env2 => some (none, env2)
      | .ok v env2 => some (some v, env2)) = some (none, env)
    rw [evalArithText_one_div_zero]
  simp only [matchArith, h]

/-- A division by zero in the right operand is `false`, keeping the
left operand's effects: `++X` on the left still increments `X`. -/
theorem matchArith_div_zero_right_preInc {env : Env}
    (hx : Env.lookup env "X" = some "0") :
    matchArith env .eq ⟨⟨0, 0⟩, [.literal "++X".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩ =
      some (false, Env.set env "X" "1") := by
  have hL : arithOperand env ⟨⟨0, 0⟩, [.literal "++X".toUTF8]⟩ =
      some (some 1, Env.set env "X" "1") := by
    have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "++X".toUTF8]⟩ = some "++X" := by
      simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, h1]
    show (match evalArithText env "++X" with
      | .err env2 => some (none, env2)
      | .ok v env2 => some (some v, env2)) = some (some 1, Env.set env "X" "1")
    rw [evalArithText_preInc_X hx]
  have hR : arithOperand (Env.set env "X" "1") ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩ =
      some (none, Env.set env "X" "1") := by
    have h1 : staticString? (Env.set env "X" "1") ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩ =
        some "1/0" := by
      simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, h1]
    show (match evalArithText (Env.set env "X" "1") "1/0" with
      | .err env2 => some (none, env2)
      | .ok v env2 => some (some v, env2)) = some (none, Env.set env "X" "1")
    rw [evalArithText_one_div_zero]
  simp only [matchArith, hL, hR]

/-- A left error skips the right operand entirely: `++X` on the
right is not evaluated when the left operand divides by zero. -/
theorem matchArith_left_error_skips_right {env : Env}
    (hx : Env.lookup env "X" = some "0") :
    matchArith env .eq ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "++X".toUTF8]⟩ = some (false, env) := by
  have h : arithOperand env ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩ = some (none, env) := by
    have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩ = some "1/0" := by
      simp [staticString?, staticWord?, staticWords?, expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, h1]
    show (match evalArithText env "1/0" with
      | .err env2 => some (none, env2)
      | .ok v env2 => some (some v, env2)) = some (none, env)
    rw [evalArithText_one_div_zero]
  simp only [matchArith, h]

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

end BashLean.Semantics
