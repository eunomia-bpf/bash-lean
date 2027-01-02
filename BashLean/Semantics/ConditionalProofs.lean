import BashLean.Semantics.Conditional
import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.ArithParseFacts
import BashLean.Semantics.ControlFlowProofs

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

theorem matchPattern_star {env : Env} {subject : String}
    (hs : staticString? env
        ⟨⟨0, 0⟩, [.parameter (.bare (.variable "X".toUTF8 none))]⟩ = some subject) :
    matchPattern env
        ⟨⟨0, 0⟩, [.parameter (.bare (.variable "X".toUTF8 none))]⟩
        ⟨⟨0, 0⟩, [.star]⟩ = some true := by
  simp only [matchPattern, hs, compileCondPattern_star, casePatternMatches_all]

/-- A literal `5` operand evaluates to `5` without changing `Env`. -/
theorem arithOperand_lit (env : Env) :
    arithOperand env ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩ = some (5, env) := by
  have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩ = some "5" := by
    simp [staticString?, staticWord?, expandParts, expandPart,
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
    simp [staticString?, staticWord?, expandParts, expandPart, expandParam,
      varName?, fromUTF8?_toByteArray, h, show String.fromUTF8? (ByteArray.empty : ByteArray) = some "" from rfl]
  rw [arithOperand, h1]
  have hp : parseArith "" = some (.lit 0) := parseArith_empty
  simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]

/-- `5 -eq 05` compares the arithmetic values, not the spellings. -/
theorem matchArith_eq_of_lit {env : Env} :
    matchArith env .eq ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some (true, env) := by
  rw [matchArith]
  have h5 : staticString? env ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩ = some "5" := by
    simp [staticString?, staticWord?, expandParts, expandPart,
      fromUTF8?_toByteArray_toList]
  have h05 : staticString? env ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some "05" := by
    simp [staticString?, staticWord?, expandParts, expandPart,
      fromUTF8?_toByteArray_toList]
  have e5 : evalArithText env "5" = some (5, env) := by
    have hp : parseArith "5" = some (Arith.lit 5) := parseArith_five
    simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]
  have e05 : evalArithText env "05" = some (5, env) := by
    have hp : parseArith "05" = some (Arith.lit 5) := parseArith_05
    simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]
  simp only [h5, h05, e5, e05]
  rfl

/-- `hello -eq 1` is false: a non-numeric operand reads as `0`. -/
theorem matchArith_nonNumeric_eq {env : Env}
    (henv : Env.lookup env "hello" = none) :
    matchArith env .eq ⟨⟨0, 0⟩, [.literal "hello".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some (false, env) := by
  have h1s : staticString? env ⟨⟨0, 0⟩, [.literal "hello".toUTF8]⟩ = some "hello" := by
    simp [staticString?, staticWord?, expandParts, expandPart,
      fromUTF8?_toByteArray_toList]
  have h2s : staticString? env ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some "1" := by
    simp [staticString?, staticWord?, expandParts, expandPart,
      fromUTF8?_toByteArray_toList]
  have he : evalArithText env "hello" = some (0, env) := by
    have hp : parseArith "hello" = some (.var "hello") := parseArith_hello
    have hd : evalArithDefault env (.var "hello") = some (0, env) := by
      unfold evalArithDefault defaultFuel
      simp [evalArith, lookupArith, henv]
    simp [evalArithText, hp, hd]
  have h1e : evalArithText env "1" = some (1, env) := by
    have hp : parseArith "1" = some (.lit 1) := parseArith_one
    simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]
  unfold matchArith
  simp only [h1s, h2s, he, h1e]
  rfl

/-! ### Local parse facts for `08` and `1/0` -/

theorem parseNumber_zero : parseNumber "0" = some 0 := by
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
  have h1 : ("0".startsWith "0x" || "0".startsWith "0X") = false := by simp
  have h2 : ("0".length ≥ 2 && "0".startsWith "0") = false := by simp [show "0".length = 1 from rfl]
  have hlist : "0".toList = ['0'] := rfl
  have hd : digitValue 10 '0' = some 0 := by unfold digitValue; decide
  have hl : digitValueList 10 0 ['0'] = some 0 := by
    show (match digitValue 10 '0' with
      | some d => if d < 10 then digitValueList 10 (0 * 10 + d) [] else none
      | none => none) = some 0
    rw [hd]
    show (if (0 : Int) < 10 then digitValueList 10 (0 * 10 + 0) [] else none) = some 0
    rw [show (0 : Int) * 10 + 0 = 0 from rfl]
    show (if (0 : Int) < 10 then some 0 else none) = some 0
    decide
  unfold parseNumber
  rw [hsplit]
  show (if "0".startsWith "0x" || "0".startsWith "0X" then
        let ds := "0".drop 2
        if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
      else if "0".length ≥ 2 && "0".startsWith "0" then
        (digitValueList 8 0 "0".toList).map wrap64
      else (digitValueList 10 0 "0".toList).map wrap64) = some 0
  rw [h1, h2, hlist, hl]
  show some (wrap64 0) = some 0
  rw [wrap64_of_range (by decide) (by decide)]
theorem parseNumber_08 : parseNumber "08" = none := by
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
  have h1 : ("08".startsWith "0x" || "08".startsWith "0X") = false := by simp
  have h2 : ("08".length ≥ 2 && "08".startsWith "0") = true := by simp [show "08".length = 2 from rfl]
  have hlist : "08".toList = ['0', '8'] := rfl
  have hd0 : digitValue 8 '0' = some 0 := by unfold digitValue; decide
  have hd8 : digitValue 8 '8' = some 8 := by unfold digitValue; decide
  have hl : digitValueList 8 0 ['0', '8'] = none := by
    show (match digitValue 8 '0' with
      | some d => if d < 8 then digitValueList 8 (0 * 8 + d) ['8'] else none
      | none => none) = none
    rw [hd0]
    show (if (0 : Int) < 8 then digitValueList 8 (0 * 8 + 0) ['8'] else none) = none
    rw [show (0 : Int) * 8 + 0 = 0 from rfl]
    show (if (0 : Int) < 8 then (match digitValue 8 '8' with
      | some d => if d < 8 then digitValueList 8 (0 * 8 + d) [] else none
      | none => none) else none) = none
    rw [hd8]
    show (if (0 : Int) < 8 then (if (8 : Int) < 8 then digitValueList 8 (0 * 8 + 8) [] else none) else none) = none
    rw [show (0 : Int) * 8 + 8 = 8 from rfl]
    decide
  unfold parseNumber
  rw [hsplit]
  show (if "08".startsWith "0x" || "08".startsWith "0X" then
        let ds := "08".drop 2
        if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
      else if "08".length ≥ 2 && "08".startsWith "0" then
        (digitValueList 8 0 "08".toList).map wrap64
      else (digitValueList 10 0 "08".toList).map wrap64) = none
  rw [h1, h2, hlist, hl]
  rfl
theorem tokenize_08 : tokenizeChars "08".toList = some [Tok.num "08"] := by
  show tokenizeChars ['0', '8'] = some [Tok.num "08"]
  simp [tokenizeChars, isSpaceC, isDigitC, scanNum, isAlnumC, isAlphaC]
theorem tokenize_1div0 : tokenizeChars "1/0".toList = some [Tok.num "1", Tok.op "/", Tok.num "0"] := by
  show tokenizeChars ['1', '/', '0'] = some [Tok.num "1", Tok.op "/", Tok.num "0"]
  simp [tokenizeChars, isSpaceC, isDigitC, scanNum, isAlnumC, isAlphaC, oneOps, twoOps]

theorem parsePrimary_113 : parsePrimary 113 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 }) := by
  unfold parsePrimary
  simp [BashLean.Semantics.peek, BashLean.Semantics.advance, parseNumber_one]
theorem parsePrimary_112 : parsePrimary 112 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } = some (.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parsePrimary
  simp [BashLean.Semantics.peek, BashLean.Semantics.advance, parseNumber_zero]
theorem parseUnary_114 : parseUnary 114 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 }) := by
  unfold parseUnary
  rw [show BashLean.Semantics.peek { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.num "1") from rfl]
  exact parsePrimary_113
theorem parseUnary_113 : parseUnary 113 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } = some (.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseUnary
  rw [show BashLean.Semantics.peek { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } = some (.num "0") from rfl]
  exact parsePrimary_112
theorem parsePow_115 : parsePow 115 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 }) := by
  unfold parsePow
  rw [parseUnary_114]
  simp [eatOp, BashLean.Semantics.peek]
theorem parsePow_114 : parsePow 114 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } = some (.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parsePow
  rw [parseUnary_113]
  simp [eatOp, BashLean.Semantics.peek]
theorem parseMul_116 : parseMul 116 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseMul
  rw [parsePow_115]
  unfold parseMul.go
  show parseMul.go 115 (.lit 1) { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 } = _
  unfold parseMul.go
  rw [show BashLean.Semantics.peek { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 } = some (.op "/") from rfl]
  rw [show BashLean.Semantics.advance { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 } = { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } from rfl]
  rw [parsePow_114]
  unfold parseMul.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseAdd_117 : parseAdd 117 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseAdd
  rw [parseMul_116]
  unfold parseAdd.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseShift_118 : parseShift 118 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseShift
  rw [parseAdd_117]
  unfold parseShift.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseRel_119 : parseRel 119 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseRel
  rw [parseShift_118]
  unfold parseRel.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseEq_120 : parseEq 120 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseEq
  rw [parseRel_119]
  unfold parseEq.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseBitAnd_121 : parseBitAnd 121 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseBitAnd
  rw [parseEq_120]
  unfold parseBitAnd.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseBitXor_122 : parseBitXor 122 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseBitXor
  rw [parseBitAnd_121]
  unfold parseBitXor.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseBitOr_123 : parseBitOr 123 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseBitOr
  rw [parseBitXor_122]
  unfold parseBitOr.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseLand_124 : parseLand 124 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseLand
  rw [parseBitOr_123]
  unfold parseLand.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseLor_125 : parseLor 125 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseLor
  rw [parseLand_124]
  unfold parseLor.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl

theorem parseTernary_126 : parseTernary 126 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseTernary
  rw [parseLor_125]
  simp [eatOp, BashLean.Semantics.peek]
theorem parseAssign_127 : parseAssign 127 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseAssign
  rw [show BashLean.Semantics.peek { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.num "1") from rfl,
      show BashLean.Semantics.peekAt { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } 1 = some (.op "/") from rfl]
  exact parseTernary_126
theorem parseComma_128 : parseComma 128 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseComma
  rw [parseAssign_127]
  unfold parseComma.go
  show (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState)) = (some (Arith.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) : Option (Arith × PState))
  rfl
theorem parseArith_1div0 : parseArith "1/0" = some (.div (.lit 1) (.lit 0)) := by
  unfold parseArith
  rw [tokenize_1div0]
  show (match parseComma (32 * 3 + 32)
        { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } with
    | some (e, st) => if (st.pos = 3 && !staticallyNegExp e) then some e else none
    | none => none) = some (.div (.lit 1) (.lit 0))
  rw [show (32 * 3 + 32 : Nat) = 128 from rfl, parseComma_128]
  decide

theorem parseArith_08 : parseArith "08" = none := by
  unfold parseArith
  rw [tokenize_08]
  unfold parseComma parseAssign parseTernary parseLor parseLand parseBitOr
    parseBitXor parseBitAnd parseEq parseRel parseShift parseAdd parseMul
    parsePow parseUnary parsePrimary
  simp [BashLean.Semantics.peek, BashLean.Semantics.peekAt, eatOp,
    BashLean.Semantics.advance, parseNumber_08, isSpaceC, isDigitC]

/-- `08 -eq 8` is false: an octal constant with a digit too large
for base 8 is an arithmetic error, not `0`. -/
theorem matchArith_badOctal_false (env : Env) :
    matchArith env .eq ⟨⟨0, 0⟩, [.literal "08".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "8".toUTF8]⟩ = some (false, env) := by
  have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "08".toUTF8]⟩ = some "08" := by
    simp [staticString?, staticWord?, expandParts, expandPart,
      fromUTF8?_toByteArray_toList]
  have hbad : evalArithText env "08" = none := by
    unfold evalArithText
    rw [parseArith_08]
  unfold matchArith
  simp only [h1, hbad]

/-- `1 -lt 1/0` is false: a division by zero in an operand is an
arithmetic error, not a value. -/
theorem matchArith_divZero_false (env : Env) :
    matchArith env .lt ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩ = some (false, env) := by
  have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some "1" := by
    simp [staticString?, staticWord?, expandParts, expandPart,
      fromUTF8?_toByteArray_toList]
  have h2 : staticString? env ⟨⟨0, 0⟩, [.literal "1/0".toUTF8]⟩ = some "1/0" := by
    simp [staticString?, staticWord?, expandParts, expandPart,
      fromUTF8?_toByteArray_toList]
  have h1e : evalArithText env "1" = some (1, env) := by
    have hp : parseArith "1" = some (.lit 1) := parseArith_one
    simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]
  have hdz : evalArithText env "1/0" = none := by
    have hp : parseArith "1/0" = some (.div (.lit 1) (.lit 0)) := parseArith_1div0
    simp only [evalArithText, hp, evalArithDefault]
    exact evalArith_div_zero (evalArith_lit _ _ 1) (evalArith_lit _ _ 0)
  unfold matchArith
  simp only [h1, h1e, h2, hdz]

end BashLean.Semantics
