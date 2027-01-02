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
      | some (e, st) => if (st.pos = toks.length) then some e else none
      | none => none) = some (Arith.lit 5)
  show (match parseComma (32 * [Tok.num "5"].length + 32) { toks := [Tok.num "5"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "5"].length) then some e else none
    | none => none) = some (Arith.lit 5)
  rw [show (32 * [Tok.num "5"].length + 32) = 64 from rfl, show [Tok.num "5"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "5"], pos := 0 } with
    | some (e, st) => if (st.pos = 1) then some e else none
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
      | some (e, st) => if (st.pos = toks.length) then some e else none
      | none => none) = some (.lit 0)
  rw [tokenize_empty]

theorem parseArith_05 : parseArith "05" = some (Arith.lit 5) := by
  unfold parseArith
  rw [tokenize_05]
  show (match some [Tok.num "05"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length) then some e else none
      | none => none) = some (Arith.lit 5)
  show (match parseComma (32 * [Tok.num "05"].length + 32) { toks := [Tok.num "05"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "05"].length) then some e else none
    | none => none) = some (Arith.lit 5)
  rw [show (32 * [Tok.num "05"].length + 32) = 64 from rfl, show [Tok.num "05"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "05"], pos := 0 } with
    | some (e, st) => if (st.pos = 1) then some e else none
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
      | some (e, st) => if (st.pos = toks.length) then some e else none
      | none => none) = some (Arith.var "hello")
  show (match parseComma (32 * [Tok.name "hello"].length + 32) { toks := [Tok.name "hello"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.name "hello"].length) then some e else none
    | none => none) = some (Arith.var "hello")
  rw [show (32 * [Tok.name "hello"].length + 32) = 64 from rfl, show [Tok.name "hello"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.name "hello"], pos := 0 } with
    | some (e, st) => if (st.pos = 1) then some e else none
    | none => none) = some (Arith.var "hello")
  rw [parseComma_hello]
  show some (Arith.var "hello") = some (Arith.var "hello")
  rfl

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

theorem tokenize_1_div_0 : tokenizeChars "1/0".toList = some [Tok.num "1", Tok.op "/", Tok.num "0"] := by
  show tokenizeChars ['1', '/', '0'] = some [Tok.num "1", Tok.op "/", Tok.num "0"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem tokenize_preInc_X : tokenizeChars "++X".toList = some [Tok.op "++", Tok.name "X"] := by
  show tokenizeChars ['+', '+', 'X'] = some [Tok.op "++", Tok.name "X"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlphaC, scanName, twoOps]

-- Generic upper-level propagation: a `go` loop stops when `peek` is none.
theorem parseAdd_of_mul {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseMul fuel st = some (e, st2)) (hp : peek st2 = none) :
    parseAdd (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseAdd
    rw [h]
    show parseAdd.go (f + 1) e st2 = some (e, st2)
    unfold parseAdd.go
    rw [hp]

theorem parseShift_of_add {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseAdd fuel st = some (e, st2)) (hp : peek st2 = none) :
    parseShift (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseShift
    rw [h]
    show parseShift.go (f + 1) e st2 = some (e, st2)
    unfold parseShift.go
    rw [hp]

theorem parseRel_of_shift {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseShift fuel st = some (e, st2)) (hp : peek st2 = none) :
    parseRel (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseRel
    rw [h]
    show parseRel.go (f + 1) e st2 = some (e, st2)
    unfold parseRel.go
    rw [hp]

theorem parseEq_of_rel {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseRel fuel st = some (e, st2)) (hp : peek st2 = none) :
    parseEq (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseEq
    rw [h]
    show parseEq.go (f + 1) e st2 = some (e, st2)
    unfold parseEq.go
    rw [hp]

theorem parseBitAnd_of_eq {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseEq fuel st = some (e, st2)) (hp : peek st2 = none) :
    parseBitAnd (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseBitAnd
    rw [h]
    show parseBitAnd.go (f + 1) e st2 = some (e, st2)
    unfold parseBitAnd.go
    rw [hp]

theorem parseBitXor_of_bitAnd {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseBitAnd fuel st = some (e, st2)) (hp : peek st2 = none) :
    parseBitXor (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseBitXor
    rw [h]
    show parseBitXor.go (f + 1) e st2 = some (e, st2)
    unfold parseBitXor.go
    rw [hp]

theorem parseBitOr_of_bitXor {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseBitXor fuel st = some (e, st2)) (hp : peek st2 = none) :
    parseBitOr (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseBitOr
    rw [h]
    show parseBitOr.go (f + 1) e st2 = some (e, st2)
    unfold parseBitOr.go
    rw [hp]

theorem parseLand_of_bitOr {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseBitOr fuel st = some (e, st2)) (hp : peek st2 = none) :
    parseLand (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseLand
    rw [h]
    show parseLand.go (f + 1) e st2 = some (e, st2)
    unfold parseLand.go
    rw [hp]

theorem parseLor_of_land {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseLand fuel st = some (e, st2)) (hp : peek st2 = none) :
    parseLor (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseLor
    rw [h]
    show parseLor.go (f + 1) e st2 = some (e, st2)
    unfold parseLor.go
    rw [hp]

theorem parseTernary_of_lor {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseLor fuel st = some (e, st2)) (he : eatOp st2 "?" = none) :
    parseTernary (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseTernary
    rw [h]
    simp only [he]

theorem parseComma_of_assign {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseAssign fuel st = some (e, st2)) (he : eatOp st2 "," = none) :
    parseComma (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parseComma
    rw [h]
    show parseComma.go (f + 1) e st2 = some (e, st2)
    unfold parseComma.go
    rw [he]

theorem parsePow_of_unary {fuel : Nat} {st st2 : PState} {e : Arith}
    (h : parseUnary fuel st = some (e, st2)) (he : eatOp st2 "**" = none) :
    parsePow (fuel + 1) st = some (e, st2) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    unfold parsePow
    rw [h]
    simp only [he]

-- Base level for "1" at pos 0 and "0" at pos 2 in the "1/0" token list.
theorem parsePrimary_1 : parsePrimary 113 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 }) := by
  have hp : peek ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } : PState) = some (Tok.num "1") := rfl
  unfold parsePrimary
  rw [hp]
  show (match parseNumber "1" with
    | some n => some (Arith.lit n, ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 } : PState))
    | none => none) = some (Arith.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 })
  rw [parseNumber_one]

theorem parsePrimary_0_at2 : parsePrimary 112 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } =
    some (Arith.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  have hp : peek ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } : PState) = some (Tok.num "0") := rfl
  unfold parsePrimary
  rw [hp]
  show (match parseNumber "0" with
    | some n => some (Arith.lit n, ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 } : PState))
    | none => none) = some (Arith.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 })
  rw [parseNumber_zero]

theorem parseUnary_1 : parseUnary 114 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 }) := by
  have hp : peek ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } : PState) = some (Tok.num "1") := rfl
  unfold parseUnary
  rw [hp]
  exact parsePrimary_1

theorem parseUnary_0_at2 : parseUnary 113 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } =
    some (Arith.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  have hp : peek ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } : PState) = some (Tok.num "0") := rfl
  unfold parseUnary
  rw [hp]
  exact parsePrimary_0_at2

theorem parsePow_1 : parsePow 115 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 }) :=
  parsePow_of_unary parseUnary_1 rfl

theorem parsePow_0_at2 : parsePow 114 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } =
    some (Arith.lit 0, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parsePow_of_unary parseUnary_0_at2 rfl

theorem parseMul_1_div_0 : parseMul 116 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  have hp : peek ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 } : PState) = some (Tok.op "/") := rfl
  have hp3 : peek ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 } : PState) = none := rfl
  unfold parseMul
  rw [parsePow_1]
  show parseMul.go 115 (Arith.lit 1) { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 })
  unfold parseMul.go
  rw [hp]
  show (match (match "/" with
      | "*" => some Arith.mul
      | "/" => some Arith.div
      | "%" => some Arith.mod
      | _ => none) with
    | some mk => match parsePow 114 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 2 } with
      | some (rhs, st2) => parseMul.go 114 (mk (Arith.lit 1) rhs) st2
      | none => none
    | none => some (Arith.lit 1, { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 1 })) =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 })
  rw [parsePow_0_at2]
  show parseMul.go 114 (Arith.div (Arith.lit 1) (Arith.lit 0)) { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 })
  unfold parseMul.go
  rw [hp3]

-- Upper levels for "1/0": each child result ends at pos 3, where `peek` is none.
theorem parseAdd_1_div_0 : parseAdd 117 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseAdd_of_mul parseMul_1_div_0 rfl
theorem parseShift_1_div_0 : parseShift 118 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseShift_of_add parseAdd_1_div_0 rfl
theorem parseRel_1_div_0 : parseRel 119 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseRel_of_shift parseShift_1_div_0 rfl
theorem parseEq_1_div_0 : parseEq 120 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseEq_of_rel parseRel_1_div_0 rfl
theorem parseBitAnd_1_div_0 : parseBitAnd 121 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseBitAnd_of_eq parseEq_1_div_0 rfl
theorem parseBitXor_1_div_0 : parseBitXor 122 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseBitXor_of_bitAnd parseBitAnd_1_div_0 rfl
theorem parseBitOr_1_div_0 : parseBitOr 123 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseBitOr_of_bitXor parseBitXor_1_div_0 rfl
theorem parseLand_1_div_0 : parseLand 124 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseLand_of_bitOr parseBitOr_1_div_0 rfl
theorem parseLor_1_div_0 : parseLor 125 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseLor_of_land parseLand_1_div_0 rfl
theorem parseTernary_1_div_0 : parseTernary 126 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseTernary_of_lor parseLor_1_div_0 rfl

theorem parseAssign_1_div_0 : parseAssign 127 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) := by
  have hp : peek ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } : PState) = some (Tok.num "1") := rfl
  have hp1 : peekAt ({ toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } : PState) 1 = some (Tok.op "/") := rfl
  unfold parseAssign
  rw [hp, hp1]
  exact parseTernary_1_div_0

theorem parseComma_1_div_0 : parseComma 128 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } =
    some (Arith.div (Arith.lit 1) (Arith.lit 0), { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 3 }) :=
  parseComma_of_assign parseAssign_1_div_0 rfl

theorem tokenize_zero : tokenizeChars "0".toList = some [Tok.num "0"] := by
  show tokenizeChars ['0'] = some [Tok.num "0"]
  simp [tokenizeChars, isSpaceC, isDigitC, isAlnumC, isAlphaC, scanNum, twoOps, oneOps]

theorem parseComma_zero : parseComma 64 { toks := [Tok.num "0"], pos := 0 } =
    some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) := by
  unfold parseComma
  rw [show parseAssign 63 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
  · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
      | none => none
      | some (lhs, st2) => parseComma.go 63 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
    show parseComma.go 63 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
    unfold parseComma.go
    show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
    rfl
  ·
    unfold parseAssign
    rw [show parseTernary 62 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
    · have hp : BashLean.Semantics.peek ( { toks := [Tok.num "0"], pos := 0 } : PState ) = some (Tok.num "0") := rfl
      have hp1 : BashLean.Semantics.peekAt ( { toks := [Tok.num "0"], pos := 0 } : PState ) 1 = none := rfl
      rw [hp, hp1]
    ·
      unfold parseTernary
      rw [show parseLor 61 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
      · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
          | none => none
          | some (cond, st2) =>
            match BashLean.Semantics.eatOp st2 "?" with
            | none => some (cond, st2)
            | some st3 => none) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
        show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
        rfl
      ·
        unfold parseLor
        rw [show parseLand 60 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
        · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
            | none => none
            | some (lhs, st2) => parseLor.go 60 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
          show parseLor.go 60 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
          unfold parseLor.go
          show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
          rfl
        ·
          unfold parseLand
          rw [show parseBitOr 59 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
          · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
              | none => none
              | some (lhs, st2) => parseLand.go 59 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
            show parseLand.go 59 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
            unfold parseLand.go
            show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
            rfl
          ·
            unfold parseBitOr
            rw [show parseBitXor 58 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
            · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
                | none => none
                | some (lhs, st2) => parseBitOr.go 58 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
              show parseBitOr.go 58 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
              unfold parseBitOr.go
              show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
              rfl
            ·
              unfold parseBitXor
              rw [show parseBitAnd 57 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
              · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
                  | none => none
                  | some (lhs, st2) => parseBitXor.go 57 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                show parseBitXor.go 57 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                unfold parseBitXor.go
                show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                rfl
              ·
                unfold parseBitAnd
                rw [show parseEq 56 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
                · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
                    | none => none
                    | some (lhs, st2) => parseBitAnd.go 56 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                  show parseBitAnd.go 56 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                  unfold parseBitAnd.go
                  show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                  rfl
                ·
                  unfold parseEq
                  rw [show parseRel 55 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
                  · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
                      | none => none
                      | some (lhs, st2) => parseEq.go 55 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                    show parseEq.go 55 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                    unfold parseEq.go
                    show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                    rfl
                  ·
                    unfold parseRel
                    rw [show parseShift 54 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
                    · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
                        | none => none
                        | some (lhs, st2) => parseRel.go 54 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                      show parseRel.go 54 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                      unfold parseRel.go
                      show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                      rfl
                    ·
                      unfold parseShift
                      rw [show parseAdd 53 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
                      · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
                          | none => none
                          | some (lhs, st2) => parseShift.go 53 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                        show parseShift.go 53 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                        unfold parseShift.go
                        show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                        rfl
                      ·
                        unfold parseAdd
                        rw [show parseMul 52 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
                        · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
                            | none => none
                            | some (lhs, st2) => parseAdd.go 52 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                          show parseAdd.go 52 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                          unfold parseAdd.go
                          show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                          rfl
                        ·
                          unfold parseMul
                          rw [show parsePow 51 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
                          · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
                              | none => none
                              | some (lhs, st2) => parseMul.go 51 lhs st2) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                            show parseMul.go 51 (Arith.lit 0) ( { toks := [Tok.num "0"], pos := 1 } : PState ) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                            unfold parseMul.go
                            show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                            rfl
                          ·
                            unfold parsePow
                            rw [show parseUnary 50 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
                            · show (match some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) with
                                | none => none
                                | some (base, st2) =>
                                  match BashLean.Semantics.eatOp st2 "**" with
                                  | some st3 => none
                                  | none => some (base, st2)) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                              show some (Arith.lit 0, ( { toks := [Tok.num "0"], pos := 1 } : PState )) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                              rfl
                            ·
                              unfold parseUnary
                              rw [show parsePrimary 49 { toks := [Tok.num "0"], pos := 0 } = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 }) from ?_]
                              · rw [show BashLean.Semantics.peek ( { toks := [Tok.num "0"], pos := 0 } : PState ) = some (Tok.num "0") from rfl]
                              ·
                                unfold parsePrimary
                                show (match BashLean.Semantics.peek ( { toks := [Tok.num "0"], pos := 0 } : PState ) with
                                  | some (Tok.num text) => match parseNumber text with
                                    | some n => some (Arith.lit n, BashLean.Semantics.advance ( { toks := [Tok.num "0"], pos := 0 } : PState ))
                                    | none => none
                                  | _ => none) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                                rw [show BashLean.Semantics.peek ( { toks := [Tok.num "0"], pos := 0 } : PState ) = some (Tok.num "0") from rfl]
                                show (match parseNumber "0" with
                                  | some n => some (Arith.lit n, ( { toks := [Tok.num "0"], pos := 1 } : PState ))
                                  | none => none) = some (Arith.lit 0, { toks := [Tok.num "0"], pos := 1 })
                                rw [parseNumber_zero]

theorem parseArith_zero : parseArith "0" = some (Arith.lit 0) := by
  unfold parseArith
  rw [tokenize_zero]
  show (match some [Tok.num "0"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length) then some e else none
      | none => none) = some (Arith.lit 0)
  show (match parseComma (32 * [Tok.num "0"].length + 32) { toks := [Tok.num "0"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "0"].length) then some e else none
    | none => none) = some (Arith.lit 0)
  rw [show (32 * [Tok.num "0"].length + 32) = 64 from rfl, show [Tok.num "0"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "0"], pos := 0 } with
    | some (e, st) => if (st.pos = 1) then some e else none
    | none => none) = some (Arith.lit 0)
  rw [parseComma_zero]
  show some (Arith.lit 0) = some (Arith.lit 0)
  rfl

theorem parseArith_one : parseArith "1" = some (Arith.lit 1) := by
  unfold parseArith
  rw [tokenize_one]
  show (match some [Tok.num "1"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length) then some e else none
      | none => none) = some (Arith.lit 1)
  show (match parseComma (32 * [Tok.num "1"].length + 32) { toks := [Tok.num "1"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "1"].length) then some e else none
    | none => none) = some (Arith.lit 1)
  rw [show (32 * [Tok.num "1"].length + 32) = 64 from rfl, show [Tok.num "1"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "1"], pos := 0 } with
    | some (e, st) => if (st.pos = 1) then some e else none
    | none => none) = some (Arith.lit 1)
  rw [parseComma_one]
  show some (Arith.lit 1) = some (Arith.lit 1)
  rfl

theorem parseArith_one_div_zero : parseArith "1/0" = some (Arith.div (Arith.lit 1) (Arith.lit 0)) := by
  unfold parseArith
  rw [tokenize_1_div_0]
  show (match some [Tok.num "1", Tok.op "/", Tok.num "0"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length) then some e else none
      | none => none) = some (Arith.div (Arith.lit 1) (Arith.lit 0))
  show (match parseComma (32 * [Tok.num "1", Tok.op "/", Tok.num "0"].length + 32) { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "1", Tok.op "/", Tok.num "0"].length) then some e else none
    | none => none) = some (Arith.div (Arith.lit 1) (Arith.lit 0))
  rw [show (32 * [Tok.num "1", Tok.op "/", Tok.num "0"].length + 32) = 128 from rfl,
      show [Tok.num "1", Tok.op "/", Tok.num "0"].length = 3 from rfl]
  show (match parseComma 128 { toks := [Tok.num "1", Tok.op "/", Tok.num "0"], pos := 0 } with
    | some (e, st) => if (st.pos = 3) then some e else none
    | none => none) = some (Arith.div (Arith.lit 1) (Arith.lit 0))
  rw [parseComma_1_div_0]
  rfl

-- "++X" base level.
theorem parseUnary_preInc_X : parseUnary 82 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) := by
  have hp : peek ({ toks := [Tok.op "++", Tok.name "X"], pos := 0 } : PState) = some (Tok.op "++") := rfl
  have hp1 : peekAt ({ toks := [Tok.op "++", Tok.name "X"], pos := 0 } : PState) 1 = some (Tok.name "X") := rfl
  have hp2 : peekAt ({ toks := [Tok.op "++", Tok.name "X"], pos := 0 } : PState) 2 = none := rfl
  unfold parseUnary
  rw [hp]
  show (match peekAt ({ toks := [Tok.op "++", Tok.name "X"], pos := 0 } : PState) 1,
             peekAt ({ toks := [Tok.op "++", Tok.name "X"], pos := 0 } : PState) 2 with
    | some (Tok.name n), some (Tok.op "[") => none
    | some (Tok.name n), _ => some (Arith.preInc n, { toks := [Tok.op "++", Tok.name "X"], pos := 2 })
    | _, _ => match parseUnary 81 { toks := [Tok.op "++", Tok.name "X"], pos := 1 } with
      | some (e, st2) => some (e, st2)
      | none => none) = some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 })
  rw [hp1, hp2]

theorem parsePow_preInc_X : parsePow 83 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parsePow_of_unary parseUnary_preInc_X rfl

theorem parseMul_preInc_X : parseMul 84 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) := by
  have hp : peek ({ toks := [Tok.op "++", Tok.name "X"], pos := 2 } : PState) = none := rfl
  unfold parseMul
  rw [parsePow_preInc_X]
  show parseMul.go 83 (Arith.preInc "X") { toks := [Tok.op "++", Tok.name "X"], pos := 2 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 })
  unfold parseMul.go
  rw [hp]

theorem parseAdd_preInc_X : parseAdd 85 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseAdd_of_mul parseMul_preInc_X rfl
theorem parseShift_preInc_X : parseShift 86 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseShift_of_add parseAdd_preInc_X rfl
theorem parseRel_preInc_X : parseRel 87 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseRel_of_shift parseShift_preInc_X rfl
theorem parseEq_preInc_X : parseEq 88 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseEq_of_rel parseRel_preInc_X rfl
theorem parseBitAnd_preInc_X : parseBitAnd 89 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseBitAnd_of_eq parseEq_preInc_X rfl
theorem parseBitXor_preInc_X : parseBitXor 90 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseBitXor_of_bitAnd parseBitAnd_preInc_X rfl
theorem parseBitOr_preInc_X : parseBitOr 91 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseBitOr_of_bitXor parseBitXor_preInc_X rfl
theorem parseLand_preInc_X : parseLand 92 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseLand_of_bitOr parseBitOr_preInc_X rfl
theorem parseLor_preInc_X : parseLor 93 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseLor_of_land parseLand_preInc_X rfl
theorem parseTernary_preInc_X : parseTernary 94 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseTernary_of_lor parseLor_preInc_X rfl

theorem parseAssign_preInc_X : parseAssign 95 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) := by
  have hp : peek ({ toks := [Tok.op "++", Tok.name "X"], pos := 0 } : PState) = some (Tok.op "++") := rfl
  have hp1 : peekAt ({ toks := [Tok.op "++", Tok.name "X"], pos := 0 } : PState) 1 = some (Tok.name "X") := rfl
  unfold parseAssign
  rw [hp, hp1]
  exact parseTernary_preInc_X

theorem parseComma_preInc_X : parseComma 96 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } =
    some (Arith.preInc "X", { toks := [Tok.op "++", Tok.name "X"], pos := 2 }) :=
  parseComma_of_assign parseAssign_preInc_X rfl

theorem parseArith_preInc_X : parseArith "++X" = some (Arith.preInc "X") := by
  unfold parseArith
  rw [tokenize_preInc_X]
  show (match some [Tok.op "++", Tok.name "X"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length) then some e else none
      | none => none) = some (Arith.preInc "X")
  show (match parseComma (32 * [Tok.op "++", Tok.name "X"].length + 32) { toks := [Tok.op "++", Tok.name "X"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.op "++", Tok.name "X"].length) then some e else none
    | none => none) = some (Arith.preInc "X")
  rw [show (32 * [Tok.op "++", Tok.name "X"].length + 32) = 96 from rfl,
      show [Tok.op "++", Tok.name "X"].length = 2 from rfl]
  show (match parseComma 96 { toks := [Tok.op "++", Tok.name "X"], pos := 0 } with
    | some (e, st) => if (st.pos = 2) then some e else none
    | none => none) = some (Arith.preInc "X")
  rw [parseComma_preInc_X]
  rfl

end BashLean.Semantics
