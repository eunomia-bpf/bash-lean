import BashLean.Semantics.ArithParseProofs
import BashLean.Semantics.ArithParseChainProofs

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Concrete `parseArith` facts

The five single-token parses the conditional numeric proofs rest
on, assembled from the tokenization, number-parse and chain
lemmas. -/

theorem parseArith_five : parseArith "5" = some (Arith.lit 5) := by
  unfold parseArith
  rw [tokenize_five]
  show (match some [Tok.num "5"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length && !topNegExp e) then some e else none
      | none => none) = some (Arith.lit 5)
  show (match parseComma (32 * [Tok.num "5"].length + 32) { toks := [Tok.num "5"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "5"].length && !topNegExp e) then some e else none
    | none => none) = some (Arith.lit 5)
  rw [show (32 * [Tok.num "5"].length + 32) = 64 from rfl, show [Tok.num "5"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "5"], pos := 0 } with
    | some (e, st) => if (st.pos = 1 && !topNegExp e) then some e else none
    | none => none) = some (Arith.lit 5)
  rw [parseComma_five]
  show some (Arith.lit 5) = some (Arith.lit 5)
  rfl

theorem parseArith_empty : parseArith "" = some (.lit 0) := by
  unfold parseArith
  show (match tokenizeChars "".toList with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length && !topNegExp e) then some e else none
      | none => none) = some (.lit 0)
  rw [tokenize_empty]

theorem parseArith_05 : parseArith "05" = some (Arith.lit 5) := by
  unfold parseArith
  rw [tokenize_05]
  show (match some [Tok.num "05"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length && !topNegExp e) then some e else none
      | none => none) = some (Arith.lit 5)
  show (match parseComma (32 * [Tok.num "05"].length + 32) { toks := [Tok.num "05"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "05"].length && !topNegExp e) then some e else none
    | none => none) = some (Arith.lit 5)
  rw [show (32 * [Tok.num "05"].length + 32) = 64 from rfl, show [Tok.num "05"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "05"], pos := 0 } with
    | some (e, st) => if (st.pos = 1 && !topNegExp e) then some e else none
    | none => none) = some (Arith.lit 5)
  rw [parseComma_05]
  show some (Arith.lit 5) = some (Arith.lit 5)
  rfl

theorem parseArith_hello : parseArith "hello" = some (Arith.var "hello") := by
  unfold parseArith
  rw [tokenize_hello]
  show (match some [Tok.name "hello"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length && !topNegExp e) then some e else none
      | none => none) = some (Arith.var "hello")
  show (match parseComma (32 * [Tok.name "hello"].length + 32) { toks := [Tok.name "hello"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.name "hello"].length && !topNegExp e) then some e else none
    | none => none) = some (Arith.var "hello")
  rw [show (32 * [Tok.name "hello"].length + 32) = 64 from rfl, show [Tok.name "hello"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.name "hello"], pos := 0 } with
    | some (e, st) => if (st.pos = 1 && !topNegExp e) then some e else none
    | none => none) = some (Arith.var "hello")
  rw [parseComma_hello]
  show some (Arith.var "hello") = some (Arith.var "hello")
  rfl

theorem parseArith_one : parseArith "1" = some (Arith.lit 1) := by
  unfold parseArith
  rw [tokenize_one]
  show (match some [Tok.num "1"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length && !topNegExp e) then some e else none
      | none => none) = some (Arith.lit 1)
  show (match parseComma (32 * [Tok.num "1"].length + 32) { toks := [Tok.num "1"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "1"].length && !topNegExp e) then some e else none
    | none => none) = some (Arith.lit 1)
  rw [show (32 * [Tok.num "1"].length + 32) = 64 from rfl, show [Tok.num "1"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "1"], pos := 0 } with
    | some (e, st) => if (st.pos = 1 && !topNegExp e) then some e else none
    | none => none) = some (Arith.lit 1)
  rw [parseComma_one]
  show some (Arith.lit 1) = some (Arith.lit 1)
  rfl


/-! ## Parse facts for `[[ ]]` numeric-comparison errors and writes

The concrete parses the `matchArith` proofs rest on: a bad octal
constant, a division by zero, and the single-name / increment /
assignment / comma shapes whose side effects the comparison must
preserve. Single-token `parseComma` chains unfold the whole
precedence stack and discharge the `.go` loops on the terminal
token. -/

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
  have h2 : ("0".length ≥ 2 && "0".startsWith "0") = false := by decide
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

theorem parseNumber_two : parseNumber "2" = some 2 := by
  have hsplit : "2".splitOn "#" = ["2"] := by
    show "2".splitOnAux "#" 0 0 0 [] = ["2"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "2" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "2" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "2".splitOnAux "#" 0 (String.Pos.Raw.next "2" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["2"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "2" (String.Pos.Raw.next "2" (String.Pos.Raw.unoffsetBy 0 0)) = true from rfl]
    show [String.Pos.Raw.extract "2" 0 (String.Pos.Raw.next "2" (String.Pos.Raw.unoffsetBy 0 0))].reverse = ["2"]
    rw [show String.Pos.Raw.extract "2" 0 (String.Pos.Raw.next "2" (String.Pos.Raw.unoffsetBy 0 0)) = "2" from rfl]
    rfl
  have h1 : ("2".startsWith "0x" || "2".startsWith "0X") = false := by simp
  have h2 : ("2".length ≥ 2 && "2".startsWith "0") = false := by decide
  have hlist : "2".toList = ['2'] := rfl
  have hd : digitValue 10 '2' = some 2 := by unfold digitValue; decide
  have hl : digitValueList 10 0 ['2'] = some 2 := by
    show (match digitValue 10 '2' with
      | some d => if d < 10 then digitValueList 10 (0 * 10 + d) [] else none
      | none => none) = some 2
    rw [hd]
    show (if (2 : Int) < 10 then digitValueList 10 (0 * 10 + 2) [] else none) = some 2
    rw [show (0 : Int) * 10 + 2 = 2 from rfl]
    show (if (2 : Int) < 10 then some 2 else none) = some 2
    decide
  unfold parseNumber
  rw [hsplit]
  show (if "2".startsWith "0x" || "2".startsWith "0X" then
        let ds := "2".drop 2
        if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
      else if "2".length ≥ 2 && "2".startsWith "0" then
        (digitValueList 8 0 "2".toList).map wrap64
      else (digitValueList 10 0 "2".toList).map wrap64) = some 2
  rw [h1, h2, hlist, hl]
  show some (wrap64 2) = some 2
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

theorem tokenize_two : tokenizeChars "2".toList = some [Tok.num "2"] := by
  show tokenizeChars ['2'] = some [Tok.num "2"]
  simp [tokenizeChars, isSpaceC, isDigitC, scanNum]

theorem tokenize_x : tokenizeChars "x".toList = some [Tok.name "x"] := by
  show tokenizeChars ['x'] = some [Tok.name "x"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlphaC, scanName]

theorem tokenize_08 : tokenizeChars "08".toList = some [Tok.num "08"] := by
  show tokenizeChars ['0', '8'] = some [Tok.num "08"]
  simp [tokenizeChars, isSpaceC, isDigitC, scanNum, isAlnumC, isAlphaC]

theorem tokenize_1div0 : tokenizeChars "1/0".toList =
    some [Tok.num "1", Tok.op "/", Tok.num "0"] := by
  show tokenizeChars ['1', '/', '0'] = some [Tok.num "1", Tok.op "/", Tok.num "0"]
  simp [tokenizeChars, isSpaceC, isDigitC, scanNum, isAlnumC, isAlphaC, oneOps, twoOps]

theorem tokenize_ppX : tokenizeChars "++x".toList = some [Tok.op "++", Tok.name "x"] := by
  show tokenizeChars ['+', '+', 'x'] = some [Tok.op "++", Tok.name "x"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlphaC, scanName, twoOps]

theorem tokenize_x_eq_1 : tokenizeChars "x=1".toList =
    some [Tok.name "x", Tok.op "=", Tok.num "1"] := by
  show tokenizeChars ['x', '=', '1'] = some [Tok.name "x", Tok.op "=", Tok.num "1"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlphaC, scanName, isAlnumC, oneOps, twoOps, scanNum]

theorem tokenize_x_comma_1div0 : tokenizeChars "x=1, 1/0".toList =
    some [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
      Tok.op "/", Tok.num "0"] := by
  show tokenizeChars ['x', '=', '1', ',', ' ', '1', '/', '0'] =
    some [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
      Tok.op "/", Tok.num "0"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlphaC, scanName, isAlnumC, oneOps, twoOps, scanNum]

private theorem parseComma_08 : parseComma 64 { toks := [Tok.num "08"], pos := 0 } = none := by
  unfold parseComma parseAssign parseTernary parseLor parseLand parseBitOr parseBitXor
    parseBitAnd parseEq parseRel parseShift parseAdd parseMul parsePow parseUnary parsePrimary
  simp [BashLean.Semantics.peek, parseNumber_08]

theorem parseArith_08 : parseArith "08" = none := by
  unfold parseArith
  rw [tokenize_08]
  show (match parseComma (32 * [Tok.num "08"].length + 32) { toks := [Tok.num "08"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "08"].length && !topNegExp e) then some e else none
    | none => none) = none
  rw [show (32 * [Tok.num "08"].length + 32 : Nat) = 64 from rfl, parseComma_08]

private theorem parseComma_two : parseComma 64 { toks := [Tok.num "2"], pos := 0 } =
    some (.lit 2, { toks := [Tok.num "2"], pos := 1 }) := by
  unfold parseComma parseAssign parseTernary parseLor parseLand parseBitOr parseBitXor
    parseBitAnd parseEq parseRel parseShift parseAdd parseMul parsePow parseUnary parsePrimary
  simp [BashLean.Semantics.peek, BashLean.Semantics.advance, BashLean.Semantics.peekAt,
    parseNumber_two, BashLean.Semantics.eatOp, parseMul.go, parseAdd.go, parseShift.go,
    parseRel.go, parseEq.go, parseBitAnd.go, parseBitXor.go, parseBitOr.go, parseLand.go,
    parseLor.go, parseComma.go]

theorem parseArith_two : parseArith "2" = some (.lit 2) := by
  unfold parseArith
  rw [tokenize_two]
  show (match parseComma (32 * [Tok.num "2"].length + 32) { toks := [Tok.num "2"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "2"].length && !topNegExp e) then some e else none
    | none => none) = some (.lit 2)
  rw [show (32 * [Tok.num "2"].length + 32 : Nat) = 64 from rfl, parseComma_two]
  decide

private theorem parseComma_zero : parseComma 64 { toks := [Tok.num "0"], pos := 0 } =
    some (.lit 0, { toks := [Tok.num "0"], pos := 1 }) := by
  unfold parseComma parseAssign parseTernary parseLor parseLand parseBitOr parseBitXor
    parseBitAnd parseEq parseRel parseShift parseAdd parseMul parsePow parseUnary parsePrimary
  simp [BashLean.Semantics.peek, BashLean.Semantics.advance, BashLean.Semantics.peekAt,
    parseNumber_zero, BashLean.Semantics.eatOp, parseMul.go, parseAdd.go, parseShift.go,
    parseRel.go, parseEq.go, parseBitAnd.go, parseBitXor.go, parseBitOr.go, parseLand.go,
    parseLor.go, parseComma.go]

theorem parseArith_zero : parseArith "0" = some (.lit 0) := by
  have htok : tokenizeChars "0".toList = some [Tok.num "0"] := by
    show tokenizeChars ['0'] = some [Tok.num "0"]
    simp [tokenizeChars, isSpaceC, isDigitC, scanNum]
  unfold parseArith
  rw [htok]
  show (match parseComma (32 * [Tok.num "0"].length + 32) { toks := [Tok.num "0"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "0"].length && !topNegExp e) then some e else none
    | none => none) = some (.lit 0)
  rw [show (32 * [Tok.num "0"].length + 32 : Nat) = 64 from rfl, parseComma_zero]
  decide

private theorem parseComma_x : parseComma 64 { toks := [Tok.name "x"], pos := 0 } =
    some (.var "x", { toks := [Tok.name "x"], pos := 1 }) := by
  unfold parseComma parseAssign parseTernary parseLor parseLand parseBitOr parseBitXor
    parseBitAnd parseEq parseRel parseShift parseAdd parseMul parsePow parseUnary parsePrimary
  simp [BashLean.Semantics.peek, BashLean.Semantics.advance, BashLean.Semantics.peekAt,
    BashLean.Semantics.eatOp, parseMul.go, parseAdd.go, parseShift.go,
    parseRel.go, parseEq.go, parseBitAnd.go, parseBitXor.go, parseBitOr.go, parseLand.go,
    parseLor.go, parseComma.go]

theorem parseArith_x : parseArith "x" = some (.var "x") := by
  unfold parseArith
  rw [tokenize_x]
  show (match parseComma (32 * [Tok.name "x"].length + 32) { toks := [Tok.name "x"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.name "x"].length && !topNegExp e) then some e else none
    | none => none) = some (.var "x")
  rw [show (32 * [Tok.name "x"].length + 32 : Nat) = 64 from rfl, parseComma_x]
  decide

private theorem parseComma_ppX : parseComma 96 { toks := [Tok.op "++", Tok.name "x"], pos := 0 } =
    some (.preInc "x", { toks := [Tok.op "++", Tok.name "x"], pos := 2 }) := by
  unfold parseComma parseAssign parseTernary parseLor parseLand parseBitOr parseBitXor
    parseBitAnd parseEq parseRel parseShift parseAdd parseMul parsePow parseUnary
  simp [BashLean.Semantics.peek, BashLean.Semantics.advance, BashLean.Semantics.peekAt,
    BashLean.Semantics.eatOp, parseMul.go, parseAdd.go, parseShift.go,
    parseRel.go, parseEq.go, parseBitAnd.go, parseBitXor.go, parseBitOr.go, parseLand.go,
    parseLor.go, parseComma.go]

theorem parseArith_ppX : parseArith "++x" = some (.preInc "x") := by
  unfold parseArith
  rw [tokenize_ppX]
  show (match parseComma (32 * [Tok.op "++", Tok.name "x"].length + 32)
      { toks := [Tok.op "++", Tok.name "x"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.op "++", Tok.name "x"].length && !topNegExp e) then some e else none
    | none => none) = some (.preInc "x")
  rw [show (32 * [Tok.op "++", Tok.name "x"].length + 32 : Nat) = 96 from rfl, parseComma_ppX]
  decide

private theorem parseComma_x_eq_1 :
    parseComma 128 { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 0 } =
    some (.assign "x" (.lit 1), { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 3 }) := by
  have h_rhs : parseAssign 126 { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 2 } =
      some (.lit 1, { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 3 }) := by
    unfold parseAssign parseTernary parseLor parseLand parseBitOr parseBitXor
      parseBitAnd parseEq parseRel parseShift parseAdd parseMul parsePow parseUnary parsePrimary
    simp [BashLean.Semantics.peek, BashLean.Semantics.advance, BashLean.Semantics.peekAt,
      parseNumber_one, BashLean.Semantics.eatOp, parseMul.go, parseAdd.go, parseShift.go,
      parseRel.go, parseEq.go, parseBitAnd.go, parseBitXor.go, parseBitOr.go, parseLand.go,
      parseLor.go]
  have h0 : parseAssign 127 { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 0 } =
      some (.assign "x" (.lit 1), { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 3 }) := by
    unfold parseAssign
    rw [show BashLean.Semantics.peek { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 0 } =
        some (.name "x") from rfl,
      show BashLean.Semantics.peekAt { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 0 } 1 =
        some (.op "=") from rfl,
      show BashLean.Semantics.peekAt { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 0 } 2 =
        some (.num "1") from rfl]
    show (match (fun op => match op with
          | "=" => some Arith.assign
          | "+=" => some Arith.addAssign
          | "-=" => some Arith.subAssign
          | "*=" => some Arith.mulAssign
          | "/=" => some Arith.divAssign
          | "%=" => some Arith.modAssign
          | "<<=" => some Arith.shlAssign
          | ">>=" => some Arith.shrAssign
          | "&=" => some Arith.bitAndAssign
          | "^=" => some Arith.bitXorAssign
          | "|=" => some Arith.bitOrAssign
          | _ => none) "=" with
        | some f => match parseAssign 126 { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 2 } with
          | some (rhs, st2) => some (f "x" rhs, st2)
          | none => none
        | none => parseTernary 127 { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 0 }) = _
    show (match parseAssign 126 { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 2 } with
      | some (rhs, st2) => some (Arith.assign "x" rhs, st2)
      | none => none) = _
    rw [h_rhs]
  unfold parseComma
  rw [h0]
  unfold parseComma.go
  simp [BashLean.Semantics.eatOp, BashLean.Semantics.peek]

theorem parseArith_x_eq_1 : parseArith "x=1" = some (.assign "x" (.lit 1)) := by
  unfold parseArith
  rw [tokenize_x_eq_1]
  show (match parseComma (32 * [Tok.name "x", Tok.op "=", Tok.num "1"].length + 32)
      { toks := [Tok.name "x", Tok.op "=", Tok.num "1"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.name "x", Tok.op "=", Tok.num "1"].length && !topNegExp e) then some e else none
    | none => none) = some (.assign "x" (.lit 1))
  rw [show (32 * [Tok.name "x", Tok.op "=", Tok.num "1"].length + 32 : Nat) = 128 from rfl,
    parseComma_x_eq_1]
  decide

private theorem parsePrimary_1div0_l :
    parsePrimary 113 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 }) := by
  unfold parsePrimary
  simp [BashLean.Semantics.peek, BashLean.Semantics.advance, parseNumber_one]
private theorem parsePrimary_1div0_r :
    parsePrimary 112 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } =
    some (.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parsePrimary
  simp [BashLean.Semantics.peek, BashLean.Semantics.advance, parseNumber_zero]
private theorem parseUnary_1div0_l :
    parseUnary 114 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 }) := by
  unfold parseUnary
  rw [show BashLean.Semantics.peek { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
      some (.num "1") from rfl]
  exact parsePrimary_1div0_l
private theorem parseUnary_1div0_r :
    parseUnary 113 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } =
    some (.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseUnary
  rw [show BashLean.Semantics.peek { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } =
      some (.num "0") from rfl]
  exact parsePrimary_1div0_r
private theorem parsePow_1div0_l :
    parsePow 115 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 }) := by
  unfold parsePow
  rw [parseUnary_1div0_l]
  simp [eatOp, BashLean.Semantics.peek]
private theorem parsePow_1div0_r :
    parsePow 114 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } =
    some (.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parsePow
  rw [parseUnary_1div0_r]
  simp [eatOp, BashLean.Semantics.peek]
private theorem parseMul_1div0 :
    parseMul 116 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseMul
  rw [parsePow_1div0_l]
  unfold parseMul.go
  show parseMul.go 115 (.lit 1) { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 } = _
  unfold parseMul.go
  rw [show BashLean.Semantics.peek { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 } =
      some (.op "/") from rfl]
  rw [show BashLean.Semantics.advance { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 } =
      { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } from rfl]
  rw [parsePow_1div0_r]
  unfold parseMul.go
  rfl
private theorem parseAdd_1div0 :
    parseAdd 117 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseAdd
  rw [parseMul_1div0]
  unfold parseAdd.go
  rfl
private theorem parseShift_1div0 :
    parseShift 118 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseShift
  rw [parseAdd_1div0]
  unfold parseShift.go
  rfl
private theorem parseRel_1div0 :
    parseRel 119 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseRel
  rw [parseShift_1div0]
  unfold parseRel.go
  rfl
private theorem parseEq_1div0 :
    parseEq 120 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseEq
  rw [parseRel_1div0]
  unfold parseEq.go
  rfl
private theorem parseBitAnd_1div0 :
    parseBitAnd 121 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseBitAnd
  rw [parseEq_1div0]
  unfold parseBitAnd.go
  rfl
private theorem parseBitXor_1div0 :
    parseBitXor 122 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseBitXor
  rw [parseBitAnd_1div0]
  unfold parseBitXor.go
  rfl
private theorem parseBitOr_1div0 :
    parseBitOr 123 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseBitOr
  rw [parseBitXor_1div0]
  unfold parseBitOr.go
  rfl
private theorem parseLand_1div0 :
    parseLand 124 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseLand
  rw [parseBitOr_1div0]
  unfold parseLand.go
  rfl
private theorem parseLor_1div0 :
    parseLor 125 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseLor
  rw [parseLand_1div0]
  unfold parseLor.go
  rfl
private theorem parseTernary_1div0 :
    parseTernary 126 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseTernary
  rw [parseLor_1div0]
  simp [eatOp, BashLean.Semantics.peek]
private theorem parseAssign_1div0 :
    parseAssign 127 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseAssign
  rw [show BashLean.Semantics.peek { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
      some (.num "1") from rfl,
    show BashLean.Semantics.peekAt { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } 1 =
      some (.op "/") from rfl]
  exact parseTernary_1div0
private theorem parseComma_1div0 :
    parseComma 128 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.div (.lit 1) (.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  unfold parseComma
  rw [parseAssign_1div0]
  unfold parseComma.go
  rfl

theorem parseArith_1div0 : parseArith "1/0" = some (.div (.lit 1) (.lit 0)) := by
  unfold parseArith
  rw [tokenize_1div0]
  show (match parseComma (32 * [Tok.num "1", Tok.op "/", Tok.num "0"].length + 32)
      { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "1", Tok.op "/", Tok.num "0"].length && !topNegExp e) then some e else none
    | none => none) = some (.div (.lit 1) (.lit 0))
  rw [show (32 * [Tok.num "1", Tok.op "/", Tok.num "0"].length + 32 : Nat) = 128 from rfl,
    parseComma_1div0]
  decide

private theorem parseComma_x_comma_1div0 :
    parseComma 256 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
      Tok.op "/", Tok.num "0"], pos := 0 } =
    some (.comma (.assign "x" (.lit 1)) (.div (.lit 1) (.lit 0)),
      { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
        Tok.op "/", Tok.num "0"], pos := 7 }) := by
  have h_rhs1 : parseAssign 254 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
        Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } =
      some (.lit 1, { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
        Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
    unfold parseAssign parseTernary parseLor parseLand parseBitOr parseBitXor
      parseBitAnd parseEq parseRel parseShift parseAdd parseMul parsePow parseUnary parsePrimary
    simp [BashLean.Semantics.peek, BashLean.Semantics.advance, BashLean.Semantics.peekAt,
      parseNumber_one, BashLean.Semantics.eatOp, parseMul.go, parseAdd.go, parseShift.go,
      parseRel.go, parseEq.go, parseBitAnd.go, parseBitXor.go, parseBitOr.go, parseLand.go,
      parseLor.go]
  have h0 : parseAssign 255 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
        Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
      some (.assign "x" (.lit 1), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
        Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
    unfold parseAssign
    rw [show BashLean.Semantics.peek { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
          Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } = some (.name "x") from rfl,
      show BashLean.Semantics.peekAt { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
          Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } 1 = some (.op "=") from rfl,
      show BashLean.Semantics.peekAt { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
          Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } 2 = some (.num "1") from rfl]
    show (match (fun op => match op with
          | "=" => some Arith.assign
          | "+=" => some Arith.addAssign
          | "-=" => some Arith.subAssign
          | "*=" => some Arith.mulAssign
          | "/=" => some Arith.divAssign
          | "%=" => some Arith.modAssign
          | "<<=" => some Arith.shlAssign
          | ">>=" => some Arith.shrAssign
          | "&=" => some Arith.bitAndAssign
          | "^=" => some Arith.bitXorAssign
          | "|=" => some Arith.bitOrAssign
          | _ => none) "=" with
        | some f => match parseAssign 254 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
              Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } with
          | some (rhs, st2) => some (f "x" rhs, st2)
          | none => none
        | none => parseTernary 255 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
              Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 }) = _
    show (match parseAssign 254 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
          Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } with
      | some (rhs, st2) => some (Arith.assign "x" rhs, st2)
      | none => none) = _
    rw [h_rhs1]
  have h_rhs2 : parseAssign 254 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
        Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
      some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
        Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
    unfold parseAssign
    rw [show BashLean.Semantics.peek { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
          Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } = some (.num "1") from rfl,
      show BashLean.Semantics.peekAt { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
          Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } 1 = some (.op "/") from rfl]
    have h4 : parseLor 252 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
        some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
      have hp_l : parsePrimary 240 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.lit 1, { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 5 }) := by
        unfold parsePrimary
        simp [BashLean.Semantics.peek, BashLean.Semantics.advance, parseNumber_one]
      have hp_r : parsePrimary 239 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 6 } =
          some (.lit 0, { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parsePrimary
        simp [BashLean.Semantics.peek, BashLean.Semantics.advance, parseNumber_zero]
      have hu_l : parseUnary 241 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.lit 1, { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 5 }) := by
        unfold parseUnary
        rw [show BashLean.Semantics.peek { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
            some (.num "1") from rfl]
        exact hp_l
      have hu_r : parseUnary 240 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 6 } =
          some (.lit 0, { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseUnary
        rw [show BashLean.Semantics.peek { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 6 } =
            some (.num "0") from rfl]
        exact hp_r
      have hpow_l : parsePow 242 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.lit 1, { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 5 }) := by
        unfold parsePow
        rw [hu_l]
        simp [eatOp, BashLean.Semantics.peek]
      have hpow_r : parsePow 241 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 6 } =
          some (.lit 0, { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parsePow
        rw [hu_r]
        simp [eatOp, BashLean.Semantics.peek]
      have hmul : parseMul 243 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseMul
        rw [hpow_l]
        show parseMul.go 242 (.lit 1) { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 5 } = _
        unfold parseMul.go
        rw [show BashLean.Semantics.peek { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 5 } =
            some (.op "/") from rfl]
        rw [show BashLean.Semantics.advance { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 5 } =
            { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 6 } from rfl]
        rw [hpow_r]
        unfold parseMul.go
        rfl
      have hadd : parseAdd 244 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseAdd
        rw [hmul]
        unfold parseAdd.go
        rfl
      have hshift : parseShift 245 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseShift
        rw [hadd]
        unfold parseShift.go
        rfl
      have hrel : parseRel 246 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseRel
        rw [hshift]
        unfold parseRel.go
        rfl
      have heq : parseEq 247 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseEq
        rw [hrel]
        unfold parseEq.go
        rfl
      have hband : parseBitAnd 248 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseBitAnd
        rw [heq]
        unfold parseBitAnd.go
        rfl
      have hbxor : parseBitXor 249 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseBitXor
        rw [hband]
        unfold parseBitXor.go
        rfl
      have hbor : parseBitOr 250 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseBitOr
        rw [hbxor]
        unfold parseBitOr.go
        rfl
      have hland : parseLand 251 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
          some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
        unfold parseLand
        rw [hbor]
        unfold parseLand.go
        rfl
      unfold parseLor
      rw [hland]
      unfold parseLor.go
      rfl
    have h3 : parseTernary 253 { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
          Tok.num "1", Tok.op "/", Tok.num "0"], pos := 4 } =
        some (.div (.lit 1) (.lit 0), { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
          Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 }) := by
      unfold parseTernary
      rw [h4]
      show (match BashLean.Semantics.eatOp { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
            Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 } "?" with
        | none => some (Arith.div (Arith.lit 1) (Arith.lit 0),
            ({ toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
              Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 } : PState))
        | some st3 => match parseComma 252 st3 with
          | none => none
          | some (thenE, st4) => match BashLean.Semantics.eatOp st4 ":" with
            | none => none
            | some st5 => match parseTernary 252 st5 with
              | some (elseE, st6) => some (Arith.ternary (Arith.div (Arith.lit 1) (Arith.lit 0)) thenE elseE, st6)
              | none => none) = _
      rw [show BashLean.Semantics.eatOp { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
            Tok.num "1", Tok.op "/", Tok.num "0"], pos := 7 } "?" = none from rfl]
    exact h3
  unfold parseComma
  rw [h0]
  show (match some (Arith.assign "x" (.lit 1),
        ({ toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
          Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 } : PState)) with
    | none => none
    | some (lhs, st2) => parseComma.go 255 lhs st2) = _
  show parseComma.go 255 (Arith.assign "x" (.lit 1))
      ({ toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
        Tok.op "/", Tok.num "0"], pos := 3 } : PState) = _
  unfold parseComma.go
  show (match BashLean.Semantics.eatOp
      ({ toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
        Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 } : PState) "," with
    | none => some (Arith.assign "x" (.lit 1),
        ({ toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
          Tok.op "/", Tok.num "0"], pos := 3 } : PState))
    | some st2 => match parseAssign 254 st2 with
      | some (rhs, st3) => parseComma.go 254 (.comma (Arith.assign "x" (.lit 1)) rhs) st3
      | none => none) = _
  rw [show BashLean.Semantics.eatOp
      ({ toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",",
        Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 } : PState) "," =
      some ({ toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
        Tok.op "/", Tok.num "0"], pos := 4 } : PState) from rfl]
  show (match parseAssign 254
      ({ toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
        Tok.op "/", Tok.num "0"], pos := 4 } : PState) with
    | some (rhs, st3) => parseComma.go 254 (.comma (Arith.assign "x" (.lit 1)) rhs) st3
    | none => none) = _
  rw [h_rhs2]
  unfold parseComma.go
  rfl

theorem parseArith_x_comma_1div0 :
    parseArith "x=1, 1/0" = some (.comma (.assign "x" (.lit 1)) (.div (.lit 1) (.lit 0))) := by
  unfold parseArith
  rw [tokenize_x_comma_1div0]
  show (match parseComma (32 * [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
        Tok.op "/", Tok.num "0"].length + 32)
      { toks := [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
        Tok.op "/", Tok.num "0"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
        Tok.op "/", Tok.num "0"].length && !topNegExp e) then some e else none
    | none => none) = some (.comma (.assign "x" (.lit 1)) (.div (.lit 1) (.lit 0)))
  rw [show (32 * [Tok.name "x", Tok.op "=", Tok.num "1", Tok.op ",", Tok.num "1",
        Tok.op "/", Tok.num "0"].length + 32 : Nat) = 256 from rfl, parseComma_x_comma_1div0]
  decide

end BashLean.Semantics
