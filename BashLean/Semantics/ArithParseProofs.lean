import BashLean.Semantics.Conditional

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Concrete single-token arithmetic parses

The concrete `parseArith` facts the conditional numeric proofs
rest on: single-token tokenizations, single-number parses and the
parser chain down to `parsePrimary`, all proved by unfolding rather
than by computation. -/

/-- Single-token tokenizations used by the concrete `parseArith` facts below. -/
theorem tokenize_five : tokenizeChars "5".toList = some [Tok.num "5"] := by
  show tokenizeChars ['5'] = some [Tok.num "5"]
  simp [tokenizeChars, isSpaceC, isDigitC, scanNum]

theorem tokenize_05 : tokenizeChars "05".toList = some [Tok.num "05"] := by
  show tokenizeChars ['0', '5'] = some [Tok.num "05"]
  simp [tokenizeChars, isSpaceC, isDigitC, scanNum, isAlnumC, isAlphaC]

theorem tokenize_one : tokenizeChars "1".toList = some [Tok.num "1"] := by
  show tokenizeChars ['1'] = some [Tok.num "1"]
  simp [tokenizeChars, isSpaceC, isDigitC, scanNum]

theorem tokenize_hello : tokenizeChars "hello".toList = some [Tok.name "hello"] := by
  show tokenizeChars ['h', 'e', 'l', 'l', 'o'] = some [Tok.name "hello"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlphaC, scanName, isAlnumC]

/-- The arithmetic whitespace matrix: space, tab and newline are
skipped, so each renders `1 + 2` as the three tokens. A carriage
return, vertical tab or form feed is not skipped: the tokenizer
meets a character that starts no operator and rejects the whole
input. Both facts hold at the tokenizer, which is the only place
`isSpaceC` is consulted, so every sign-run and postfix caller
inherits the matrix. -/
theorem tokenize_space_1_plus_2 :
    tokenizeChars "1 + 2".toList = some [Tok.num "1", Tok.op "+", Tok.num "2"] := by
  show tokenizeChars ['1', ' ', '+', ' ', '2'] =
    some [Tok.num "1", Tok.op "+", Tok.num "2"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem tokenize_tab_1_plus_2 :
    tokenizeChars "1\t+ 2".toList = some [Tok.num "1", Tok.op "+", Tok.num "2"] := by
  show tokenizeChars ['1', '\t', '+', ' ', '2'] =
    some [Tok.num "1", Tok.op "+", Tok.num "2"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem tokenize_newline_1_plus_2 :
    tokenizeChars "1\n+ 2".toList = some [Tok.num "1", Tok.op "+", Tok.num "2"] := by
  show tokenizeChars ['1', '\n', '+', ' ', '2'] =
    some [Tok.num "1", Tok.op "+", Tok.num "2"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem tokenize_cr_1_plus_2 :
    tokenizeChars "1\r+ 2".toList = none := by
  show tokenizeChars ['1', '\r', '+', ' ', '2'] = none
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem tokenize_vt_1_plus_2 :
    tokenizeChars "1\u000B+ 2".toList = none := by
  show tokenizeChars ['1', '\u000B', '+', ' ', '2'] = none
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem tokenize_ff_1_plus_2 :
    tokenizeChars "1\u000C+ 2".toList = none := by
  show tokenizeChars ['1', '\u000C', '+', ' ', '2'] = none
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem tokenize_cr_1_plus_plus_2 :
    tokenizeChars "1\r++2".toList = none := by
  show tokenizeChars ['1', '\r', '+', '+', '2'] = none
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem tokenize_cr_leading :
    tokenizeChars "\r1".toList = none := by
  show tokenizeChars ['\r', '1'] = none
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, twoOps, oneOps]

theorem tokenize_cr_trailing :
    tokenizeChars "1\r".toList = none := by
  show tokenizeChars ['1', '\r'] = none
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem tokenize_cr_between_signs :
    tokenizeChars "1++\r2".toList = none := by
  show tokenizeChars ['1', '+', '+', '\r', '2'] = none
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, tokenizeAfterNumber,
    nextIsName, twoOps, oneOps]

theorem tokenize_empty : tokenizeChars "".toList = some ([] : List Tok) := by
  show tokenizeChars ([] : List Char) = some ([] : List Tok)
  simp only [tokenizeChars]

/-- The whitespace matrix at the evaluation entry point: space,
tab and newline between `1` and `+2` all evaluate to `3`, while
a carriage return makes the whole text unparseable, so the
expansion is rejected rather than silently yielding `3`. -/
theorem parseArith_cr_1_plus_2 : parseArith "1\r+ 2" = none := by
  unfold parseArith
  rw [tokenize_cr_1_plus_2]
theorem parseArith_vt_1_plus_2 : parseArith "1\u000B+ 2" = none := by
  unfold parseArith
  rw [tokenize_vt_1_plus_2]
theorem parseArith_ff_1_plus_2 : parseArith "1\u000C+ 2" = none := by
  unfold parseArith
  rw [tokenize_ff_1_plus_2]
theorem parseArith_cr_leading : parseArith "\r1" = none := by
  unfold parseArith
  rw [tokenize_cr_leading]
theorem parseArith_cr_trailing : parseArith "1\r" = none := by
  unfold parseArith
  rw [tokenize_cr_trailing]
theorem parseArith_cr_between_signs : parseArith "1++\r2" = none := by
  unfold parseArith
  rw [tokenize_cr_between_signs]
theorem evalArithText_cr_1_plus_2 :
    evalArithText [] "1\r+ 2" = .err [] := by
  unfold evalArithText
  rw [parseArith_cr_1_plus_2]
  show (match parseArithPrefix "1\r+ 2" with
    | some e =>
      match evalArithDefault [] e with
      | ArithResult.ok _ env' => ArithResult.err env'
      | ArithResult.err env' => ArithResult.err env'
    | none => ArithResult.err []) = ArithResult.err []
  have hp : parseArithPrefix "1\r+ 2" = some (.lit 1) := by
    show recoverByDrop ['1', '\r', '+', ' ', '2'] 5 = some (.lit 1)
    show (match parseArith (String.ofList (List.take 4 ['1', '\r', '+', ' ', '2'])) with
      | some e => match (List.drop 4 ['1', '\r', '+', ' ', '2']).dropWhile isSpaceC with
        | [] => some e
        | nxt :: _ => if prefixClosed (List.take 4 ['1', '\r', '+', ' ', '2']) nxt then some e
            else recoverByDrop ['1', '\r', '+', ' ', '2'] 4
      | none => recoverByDrop ['1', '\r', '+', ' ', '2'] 4) = some (.lit 1)
    rw [show String.ofList (List.take 4 ['1', '\r', '+', ' ', '2']) = "1\r+ " from rfl]
    have h4 : parseArith "1\r+ " = none := by
      unfold parseArith
      simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]
    rw [h4]
    show recoverByDrop ['1', '\r', '+', ' ', '2'] 4 = some (.lit 1)
    show (match parseArith (String.ofList (List.take 3 ['1', '\r', '+', ' ', '2'])) with
      | some e => match (List.drop 3 ['1', '\r', '+', ' ', '2']).dropWhile isSpaceC with
        | [] => some e
        | nxt :: _ => if prefixClosed (List.take 3 ['1', '\r', '+', ' ', '2']) nxt then some e
            else recoverByDrop ['1', '\r', '+', ' ', '2'] 3
      | none => recoverByDrop ['1', '\r', '+', ' ', '2'] 3) = some (.lit 1)
    rw [show String.ofList (List.take 3 ['1', '\r', '+', ' ', '2']) = "1\r+" from rfl]
    have h3 : parseArith "1\r+" = none := by
      unfold parseArith
      simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]
    rw [h3]
    show recoverByDrop ['1', '\r', '+', ' ', '2'] 3 = some (.lit 1)
    show (match parseArith (String.ofList (List.take 2 ['1', '\r', '+', ' ', '2'])) with
      | some e => match (List.drop 2 ['1', '\r', '+', ' ', '2']).dropWhile isSpaceC with
        | [] => some e
        | nxt :: _ => if prefixClosed (List.take 2 ['1', '\r', '+', ' ', '2']) nxt then some e
            else recoverByDrop ['1', '\r', '+', ' ', '2'] 2
      | none => recoverByDrop ['1', '\r', '+', ' ', '2'] 2) = some (.lit 1)
    rw [show String.ofList (List.take 2 ['1', '\r', '+', ' ', '2']) = "1\r" from rfl]
    have h2 : parseArith "1\r" = none := by
      unfold parseArith
      simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]
    rw [h2]
    show recoverByDrop ['1', '\r', '+', ' ', '2'] 2 = some (.lit 1)
    show (match parseArith (String.ofList (List.take 1 ['1', '\r', '+', ' ', '2'])) with
      | some e => match (List.drop 1 ['1', '\r', '+', ' ', '2']).dropWhile isSpaceC with
        | [] => some e
        | nxt :: _ => if prefixClosed (List.take 1 ['1', '\r', '+', ' ', '2']) nxt then some e
            else recoverByDrop ['1', '\r', '+', ' ', '2'] 1
      | none => recoverByDrop ['1', '\r', '+', ' ', '2'] 1) = some (.lit 1)
    rw [show String.ofList (List.take 1 ['1', '\r', '+', ' ', '2']) = "1" from rfl]
    have h1 : parseArith "1" = some (.lit 1) := by
      unfold parseArith
      rw [tokenize_one]
      show (match parseComma (32 * 1 + 32) { toks := [Tok.num "1"], pos := 0 } with
        | some (e, st) => if st.pos = 1 then some e else none
        | none => none) = some (.lit 1)
      rw [show (32 * 1 + 32) = 64 from rfl]
      have hc : parseComma 64 { toks := [Tok.num "1"], pos := 0 } =
          some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
        unfold parseComma
        have ha : parseAssign 63 { toks := [Tok.num "1"], pos := 0 } =
            some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
          unfold parseAssign
          have ht : parseTernary 62 { toks := [Tok.num "1"], pos := 0 } =
              some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
            unfold parseTernary
            have hlor : parseLor 61 { toks := [Tok.num "1"], pos := 0 } =
                some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
              unfold parseLor
              have hland : parseLand 60 { toks := [Tok.num "1"], pos := 0 } =
                  some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                unfold parseLand
                have hbo : parseBitOr 59 { toks := [Tok.num "1"], pos := 0 } =
                    some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                  unfold parseBitOr
                  have hbx : parseBitXor 58 { toks := [Tok.num "1"], pos := 0 } =
                      some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                    unfold parseBitXor
                    have hba : parseBitAnd 57 { toks := [Tok.num "1"], pos := 0 } =
                        some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                      unfold parseBitAnd
                      have heq : parseEq 56 { toks := [Tok.num "1"], pos := 0 } =
                          some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                        unfold parseEq
                        have hrel : parseRel 55 { toks := [Tok.num "1"], pos := 0 } =
                            some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                          unfold parseRel
                          have hsh : parseShift 54 { toks := [Tok.num "1"], pos := 0 } =
                              some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                            unfold parseShift
                            have hadd : parseAdd 53 { toks := [Tok.num "1"], pos := 0 } =
                                some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                              unfold parseAdd
                              have hmul : parseMul 52 { toks := [Tok.num "1"], pos := 0 } =
                                  some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                                unfold parseMul
                                have hpow : parsePow 51 { toks := [Tok.num "1"], pos := 0 } =
                                    some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                                  unfold parsePow
                                  have hun : parseUnary 50 { toks := [Tok.num "1"], pos := 0 } =
                                      some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                                    unfold parseUnary
                                    have hpr : parsePrimary 49 { toks := [Tok.num "1"], pos := 0 } =
                                        some (.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
                                      unfold parsePrimary
                                      have hp1 : BashLean.Semantics.peek
                                          ({ toks := [Tok.num "1"], pos := 0 } : PState) =
                                          some (Tok.num "1") := rfl
                                      rw [hp1]
                                      show (match parseNumber "1" with
                                        | some n => some (Arith.lit n, advance { toks := [Tok.num "1"], pos := 0 })
                                        | none => none) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                                      have hnum : parseNumber "1" = some 1 := by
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
                                        unfold parseNumber
                                        rw [hsplit]
                                        have hd : digitValue 10 '1' = some 1 := by
                                          unfold digitValue; decide
                                        have hl : digitValueList 10 0 ['1'] = some 1 := by
                                          show (match digitValue 10 '1' with
                                            | some d => if d < 10 then digitValueList 10 (0 * 10 + d) [] else none
                                            | none => none) = some 1
                                          rw [hd]
                                          show (if (1 : Int) < 10 then digitValueList 10 (0 * 10 + 1) [] else none) = some 1
                                          rw [show (0 : Int) * 10 + 1 = 1 from rfl]
                                          show (if (1 : Int) < 10 then some 1 else none) = some 1
                                          decide
                                        show (if "1".startsWith "0x" || "1".startsWith "0X" then
                                              let ds := "1".drop 2
                                              if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
                                            else if "1".length ≥ 2 && "1".startsWith "0" then
                                              (digitValueList 8 0 "1".toList).map wrap64
                                            else (digitValueList 10 0 "1".toList).map wrap64) = some 1
                                        show (digitValueList 10 0 "1".toList).map wrap64 = some 1
                                        rw [show "1".toList = ['1'] from rfl]
                                        rw [hl]
                                        show some (wrap64 1) = some 1
                                        rw [wrap64_of_range (by decide) (by decide)]
                                      rw [hnum]
                                      rfl
                                    simp only [hpr]
                                    simp [peek]
                                  simp only [hun]
                                  simp [eatOp, peek]
                                simp only [hpow]
                                simp [parseMul.go, peek]
                              simp only [hmul]
                              simp [parseAdd.go, peek]
                            simp only [hadd]
                            simp [parseShift.go, peek]
                          simp only [hsh]
                          simp [parseRel.go, peek]
                        simp only [hrel]
                        simp [parseEq.go, peek]
                      simp only [heq]
                      simp [parseBitAnd.go, peek]
                    simp only [hba]
                    simp [parseBitXor.go, peek]
                  simp only [hbx]
                  simp [parseBitOr.go, peek]
                simp only [hbo]
                simp [parseLand.go, peek]
              simp only [hland]
              simp [parseLor.go, peek]
            simp only [hlor]
            simp [eatOp, peek]
          simp only [ht]
          simp [peek, peekAt]
        simp only [ha]
        show (match eatOp ({ toks := [Tok.num "1"], pos := 1 } : PState) "," with
          | none => some (Arith.lit 1, ({ toks := [Tok.num "1"], pos := 1 } : PState))
          | some _ => none) = some (Arith.lit 1, ({ toks := [Tok.num "1"], pos := 1 } : PState))
        rfl
      simp only [hc]
      show (if (1 : Nat) = 1 then some (Arith.lit 1) else none) = some (Arith.lit 1)
      rfl
    rw [h1]
    show (if prefixClosed (List.take 1 ['1', '\r', '+', ' ', '2']) '\r' then
      some (.lit 1) else recoverByDrop ['1', '\r', '+', ' ', '2'] 1) = some (.lit 1)
    have hc : prefixClosed (List.take 1 ['1', '\r', '+', ' ', '2']) '\r' = true := by
      show prefixClosed ['1'] '\r' = true
      unfold prefixClosed
      simp [isBinaryStart, isTokenCont, isDigitC, isAlphaC]
    rw [hc]
    simp
  rw [hp]
  simp [evalArithDefault, evalArith_lit]

theorem parseNumber_five : parseNumber "5" = some 5 := by
  have hsplit : "5".splitOn "#" = ["5"] := by
    show "5".splitOnAux "#" 0 0 0 [] = ["5"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "5" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "5" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "5".splitOnAux "#" 0 (String.Pos.Raw.next "5" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["5"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "5" (String.Pos.Raw.next "5" (String.Pos.Raw.unoffsetBy 0 0)) = true from rfl]
    show [String.Pos.Raw.extract "5" 0 (String.Pos.Raw.next "5" (String.Pos.Raw.unoffsetBy 0 0))].reverse = ["5"]
    rw [show String.Pos.Raw.extract "5" 0 (String.Pos.Raw.next "5" (String.Pos.Raw.unoffsetBy 0 0)) = "5" from rfl]
    rfl
  have h1 : ("5".startsWith "0x" || "5".startsWith "0X") = false := by simp
  have h2 : ("5".length ≥ 2 && "5".startsWith "0") = false := by simp
  have hlist : "5".toList = ['5'] := rfl
  have hd : digitValue 10 '5' = some 5 := by unfold digitValue; decide
  have hl : digitValueList 10 0 ['5'] = some 5 := by
    show (match digitValue 10 '5' with
      | some d => if d < 10 then digitValueList 10 (0 * 10 + d) [] else none
      | none => none) = some 5
    rw [hd]
    show (if (5 : Int) < 10 then digitValueList 10 (0 * 10 + 5) [] else none) = some 5
    rw [show (0 : Int) * 10 + 5 = 5 from rfl]
    show (if (5 : Int) < 10 then some 5 else none) = some 5
    decide
  unfold parseNumber
  rw [hsplit]
  show (if "5".startsWith "0x" || "5".startsWith "0X" then
        let ds := "5".drop 2
        if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
      else if "5".length ≥ 2 && "5".startsWith "0" then
        (digitValueList 8 0 "5".toList).map wrap64
      else (digitValueList 10 0 "5".toList).map wrap64) = some 5
  rw [h1, h2, hlist, hl]
  show some (wrap64 5) = some 5
  rw [wrap64_of_range (by decide) (by decide)]

theorem parseNumber_05 : parseNumber "05" = some 5 := by
  have hsplit : "05".splitOn "#" = ["05"] := by
    show "05".splitOnAux "#" 0 0 0 [] = ["05"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "05" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "05" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "05".splitOnAux "#" 0 (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["05"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "05" (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy 0 0)) = false from rfl]
    rw [show (String.Pos.Raw.get "05" (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy 0 0)) == String.Pos.Raw.get "#" 0) = false from rfl]
    show "05".splitOnAux "#" 0 (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0 [] = ["05"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "05" (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = true from rfl]
    show [String.Pos.Raw.extract "05" 0 (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy 0 0)) 0))].reverse = ["05"]
    rw [show String.Pos.Raw.extract "05" 0 (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "05" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = "05" from rfl]
    rfl
  have h1 : ("05".startsWith "0x" || "05".startsWith "0X") = false := by simp
  have h2 : ("05".length ≥ 2 && "05".startsWith "0") = true := by simp [show "05".length = 2 from rfl]
  have hlist : "05".toList = ['0', '5'] := rfl
  have hd0 : digitValue 8 '0' = some 0 := by unfold digitValue; decide
  have hd5 : digitValue 8 '5' = some 5 := by unfold digitValue; decide
  have hl : digitValueList 8 0 ['0', '5'] = some 5 := by
    show (match digitValue 8 '0' with
      | some d => if d < 8 then digitValueList 8 (0 * 8 + d) ['5'] else none
      | none => none) = some 5
    rw [hd0]
    show (if (0 : Int) < 8 then digitValueList 8 (0 * 8 + 0) ['5'] else none) = some 5
    rw [show (0 : Int) * 8 + 0 = 0 from rfl]
    show (if (0 : Int) < 8 then (match digitValue 8 '5' with
      | some d => if d < 8 then digitValueList 8 (0 * 8 + d) [] else none
      | none => none) else none) = some 5
    rw [hd5]
    show (if (0 : Int) < 8 then (if (5 : Int) < 8 then digitValueList 8 (0 * 8 + 5) [] else none) else none) = some 5
    rw [show (0 : Int) * 8 + 5 = 5 from rfl]
    show (if (0 : Int) < 8 then (if (5 : Int) < 8 then some 5 else none) else none) = some 5
    decide
  unfold parseNumber
  rw [hsplit]
  show (if "05".startsWith "0x" || "05".startsWith "0X" then
        let ds := "05".drop 2
        if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
      else if "05".length ≥ 2 && "05".startsWith "0" then
        (digitValueList 8 0 "05".toList).map wrap64
      else (digitValueList 10 0 "05".toList).map wrap64) = some 5
  rw [h1, h2, hlist, hl]
  show some (wrap64 5) = some 5
  rw [wrap64_of_range (by decide) (by decide)]

theorem parseNumber_one : parseNumber "1" = some 1 := by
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

end BashLean.Semantics
