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
      | some (e, st) => if (st.pos = toks.length && !staticallyNegExp e) then some e else none
      | none => none) = some (Arith.lit 5)
  show (match parseComma (32 * [Tok.num "5"].length + 32) { toks := [Tok.num "5"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "5"].length && !staticallyNegExp e) then some e else none
    | none => none) = some (Arith.lit 5)
  rw [show (32 * [Tok.num "5"].length + 32) = 64 from rfl, show [Tok.num "5"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "5"], pos := 0 } with
    | some (e, st) => if (st.pos = 1 && !staticallyNegExp e) then some e else none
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
      | some (e, st) => if (st.pos = toks.length && !staticallyNegExp e) then some e else none
      | none => none) = some (.lit 0)
  rw [tokenize_empty]

theorem parseArith_05 : parseArith "05" = some (Arith.lit 5) := by
  unfold parseArith
  rw [tokenize_05]
  show (match some [Tok.num "05"] with
    | none => none
    | some [] => some (.lit 0)
    | some toks => match parseComma (32 * toks.length + 32) { toks := toks, pos := 0 } with
      | some (e, st) => if (st.pos = toks.length && !staticallyNegExp e) then some e else none
      | none => none) = some (Arith.lit 5)
  show (match parseComma (32 * [Tok.num "05"].length + 32) { toks := [Tok.num "05"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "05"].length && !staticallyNegExp e) then some e else none
    | none => none) = some (Arith.lit 5)
  rw [show (32 * [Tok.num "05"].length + 32) = 64 from rfl, show [Tok.num "05"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "05"], pos := 0 } with
    | some (e, st) => if (st.pos = 1 && !staticallyNegExp e) then some e else none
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
      | some (e, st) => if (st.pos = toks.length && !staticallyNegExp e) then some e else none
      | none => none) = some (Arith.var "hello")
  show (match parseComma (32 * [Tok.name "hello"].length + 32) { toks := [Tok.name "hello"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.name "hello"].length && !staticallyNegExp e) then some e else none
    | none => none) = some (Arith.var "hello")
  rw [show (32 * [Tok.name "hello"].length + 32) = 64 from rfl, show [Tok.name "hello"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.name "hello"], pos := 0 } with
    | some (e, st) => if (st.pos = 1 && !staticallyNegExp e) then some e else none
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
      | some (e, st) => if (st.pos = toks.length && !staticallyNegExp e) then some e else none
      | none => none) = some (Arith.lit 1)
  show (match parseComma (32 * [Tok.num "1"].length + 32) { toks := [Tok.num "1"], pos := 0 } with
    | some (e, st) => if (st.pos = [Tok.num "1"].length && !staticallyNegExp e) then some e else none
    | none => none) = some (Arith.lit 1)
  rw [show (32 * [Tok.num "1"].length + 32) = 64 from rfl, show [Tok.num "1"].length = 1 from rfl]
  show (match parseComma 64 { toks := [Tok.num "1"], pos := 0 } with
    | some (e, st) => if (st.pos = 1 && !staticallyNegExp e) then some e else none
    | none => none) = some (Arith.lit 1)
  rw [parseComma_one]
  show some (Arith.lit 1) = some (Arith.lit 1)
  rfl

end BashLean.Semantics
