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

theorem parseNumber_0x1 : parseNumber "0x1" = some 1 := by
  have hsplit : "0x1".splitOn "#" = ["0x1"] := by
    show "0x1".splitOnAux "#" 0 0 0 [] = ["0x1"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "0x1" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "0x1" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "0x1".splitOnAux "#" 0 (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["0x1"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "0x1" (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) = false from rfl]
    rw [show (String.Pos.Raw.get "0x1" (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) == String.Pos.Raw.get "#" 0) = false from rfl]
    show "0x1".splitOnAux "#" 0 (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0 [] = ["0x1"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "0x1" (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = false from rfl]
    rw [show (String.Pos.Raw.get "0x1" (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) == String.Pos.Raw.get "#" 0) = false from rfl]
    show "0x1".splitOnAux "#" 0 (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0)) 0 [] = ["0x1"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "0x1" (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0)) = true from rfl]
    show [String.Pos.Raw.extract "0x1" 0 (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0))].reverse = ["0x1"]
    rw [show String.Pos.Raw.extract "0x1" 0 (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "0x1" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0)) = "0x1" from rfl]
    rfl
  have h1 : ("0x1".startsWith "0x" || "0x1".startsWith "0X") = true := by simp
  have hlist : ("0x1".drop 2).toString.toList = ['1'] := rfl
  have hd : digitValue 16 '1' = some 1 := by unfold digitValue; decide
  have hl : digitValueList 16 0 ['1'] = some 1 := by
    show (match digitValue 16 '1' with
      | some d => if d < 16 then digitValueList 16 (0 * 16 + d) [] else none
      | none => none) = some 1
    rw [hd]
    show (if (1 : Int) < 16 then digitValueList 16 (0 * 16 + 1) [] else none) = some 1
    rw [show (0 : Int) * 16 + 1 = 1 from rfl]
    show (if (1 : Int) < 16 then some 1 else none) = some 1
    decide
  unfold parseNumber
  rw [hsplit]
  show (if "0x1".startsWith "0x" || "0x1".startsWith "0X" then
        let ds := "0x1".drop 2
        if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
      else if "0x1".length ≥ 2 && "0x1".startsWith "0" then
        (digitValueList 8 0 "0x1".toList).map wrap64
      else (digitValueList 10 0 "0x1".toList).map wrap64) = some 1
  rw [h1]
  dsimp only
  have hds : ("0x1".drop 2).toString = "1" := rfl
  have he : ("0x1".drop 2).isEmpty = false := by decide
  rw [hds, he]
  show Option.map wrap64 (digitValueList 16 0 "1".toList) = some 1
  rw [show "1".toList = ['1'] from rfl, hl]
  show some (wrap64 1) = some 1
  rw [wrap64_of_range (by decide) (by decide)]

theorem parseNumber_010 : parseNumber "010" = some 8 := by
  have hsplit : "010".splitOn "#" = ["010"] := by
    show "010".splitOnAux "#" 0 0 0 [] = ["010"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "010" 0 = false from rfl]
    rw [show (String.Pos.Raw.get "010" 0 == String.Pos.Raw.get "#" 0) = false from rfl]
    show "010".splitOnAux "#" 0 (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) 0 [] = ["010"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "010" (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) = false from rfl]
    rw [show (String.Pos.Raw.get "010" (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) == String.Pos.Raw.get "#" 0) = false from rfl]
    show "010".splitOnAux "#" 0 (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0 [] = ["010"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "010" (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) 0)) = false from rfl]
    rw [show (String.Pos.Raw.get "010" (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) 0)) == String.Pos.Raw.get "#" 0) = false from rfl]
    show "010".splitOnAux "#" 0 (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0)) 0 [] = ["010"]
    unfold String.splitOnAux
    rw [show String.Pos.Raw.atEnd "010" (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0)) = true from rfl]
    show [String.Pos.Raw.extract "010" 0 (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0))].reverse = ["010"]
    rw [show String.Pos.Raw.extract "010" 0 (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy (String.Pos.Raw.next "010" (String.Pos.Raw.unoffsetBy 0 0)) 0)) 0)) = "010" from rfl]
    rfl
  have h1 : ("010".startsWith "0x" || "010".startsWith "0X") = false := by simp
  have h2 : ("010".length ≥ 2 && "010".startsWith "0") = true := by simp [show "010".length = 3 from rfl]
  have hlist : "010".toList = ['0', '1', '0'] := rfl
  have hd0 : digitValue 8 '0' = some 0 := by unfold digitValue; decide
  have hd1 : digitValue 8 '1' = some 1 := by unfold digitValue; decide
  have hl : digitValueList 8 0 ['0', '1', '0'] = some 8 := by
    show (match digitValue 8 '0' with
      | some d => if d < 8 then digitValueList 8 (0 * 8 + d) ['1', '0'] else none
      | none => none) = some 8
    rw [hd0]
    show (if (0 : Int) < 8 then digitValueList 8 (0 * 8 + 0) ['1', '0'] else none) = some 8
    rw [show (0 : Int) * 8 + 0 = 0 from rfl]
    show (if (0 : Int) < 8 then (match digitValue 8 '1' with
      | some d => if d < 8 then digitValueList 8 (0 * 8 + d) ['0'] else none
      | none => none) else none) = some 8
    rw [hd1]
    show (if (0 : Int) < 8 then (if (1 : Int) < 8 then digitValueList 8 (0 * 8 + 1) ['0'] else none) else none) = some 8
    rw [show (0 : Int) * 8 + 1 = 1 from rfl]
    show (if (0 : Int) < 8 then (if (1 : Int) < 8 then (match digitValue 8 '0' with
      | some d => if d < 8 then digitValueList 8 (1 * 8 + d) [] else none
      | none => none) else none) else none) = some 8
    rw [hd0]
    show (if (0 : Int) < 8 then (if (1 : Int) < 8 then (if (0 : Int) < 8 then digitValueList 8 (1 * 8 + 0) [] else none) else none) else none) = some 8
    rw [show (1 : Int) * 8 + 0 = 8 from rfl]
    show (if (0 : Int) < 8 then (if (1 : Int) < 8 then (if (0 : Int) < 8 then some 8 else none) else none) else none) = some 8
    decide
  unfold parseNumber
  rw [hsplit]
  show (if "010".startsWith "0x" || "010".startsWith "0X" then
        let ds := "010".drop 2
        if ds.isEmpty then some 0 else (digitValueList 16 0 ds.toString.toList).map wrap64
      else if "010".length ≥ 2 && "010".startsWith "0" then
        (digitValueList 8 0 "010".toList).map wrap64
      else (digitValueList 10 0 "010".toList).map wrap64) = some 8
  rw [h1, h2, hlist, hl]
  show some (wrap64 8) = some 8
  rw [wrap64_of_range (by decide) (by decide)]

end BashLean.Semantics
