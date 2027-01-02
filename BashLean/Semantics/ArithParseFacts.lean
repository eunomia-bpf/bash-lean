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
