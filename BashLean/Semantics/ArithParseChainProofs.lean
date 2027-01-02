import BashLean.Semantics.ArithParseProofs

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Single-token parser chains

The full precedence chain from `parseComma` down to `parsePrimary`
for one-token inputs, proved level by level. -/

theorem parseComma_five : parseComma 64 { toks := [Tok.num "5"], pos := 0 } =
    some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) := by
  unfold parseComma
  rw [show parseAssign 63 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
  · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
      | none => none
      | some (lhs, st2) => parseComma.go 63 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
    show parseComma.go 63 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
    unfold parseComma.go
    show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
    rfl
  ·
    unfold parseAssign
    rw [show parseTernary 62 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
    · have hp : BashLean.Semantics.peek ( { toks := [Tok.num "5"], pos := 0 } : PState ) = some (Tok.num "5") := rfl
      have hp1 : BashLean.Semantics.peekAt ( { toks := [Tok.num "5"], pos := 0 } : PState ) 1 = none := rfl
      rw [hp, hp1]
    ·
      unfold parseTernary
      rw [show parseLor 61 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
      · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
          | none => none
          | some (cond, st2) =>
            match BashLean.Semantics.eatOp st2 "?" with
            | none => some (cond, st2)
            | some st3 => none) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
        show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
        rfl
      ·
        unfold parseLor
        rw [show parseLand 60 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
        · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
            | none => none
            | some (lhs, st2) => parseLor.go 60 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
          show parseLor.go 60 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
          unfold parseLor.go
          show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
          rfl
        ·
          unfold parseLand
          rw [show parseBitOr 59 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
          · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
              | none => none
              | some (lhs, st2) => parseLand.go 59 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
            show parseLand.go 59 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
            unfold parseLand.go
            show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
            rfl
          ·
            unfold parseBitOr
            rw [show parseBitXor 58 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
            · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
                | none => none
                | some (lhs, st2) => parseBitOr.go 58 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
              show parseBitOr.go 58 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
              unfold parseBitOr.go
              show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
              rfl
            ·
              unfold parseBitXor
              rw [show parseBitAnd 57 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
              · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
                  | none => none
                  | some (lhs, st2) => parseBitXor.go 57 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                show parseBitXor.go 57 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                unfold parseBitXor.go
                show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                rfl
              ·
                unfold parseBitAnd
                rw [show parseEq 56 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
                · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
                    | none => none
                    | some (lhs, st2) => parseBitAnd.go 56 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                  show parseBitAnd.go 56 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                  unfold parseBitAnd.go
                  show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                  rfl
                ·
                  unfold parseEq
                  rw [show parseRel 55 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
                  · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
                      | none => none
                      | some (lhs, st2) => parseEq.go 55 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                    show parseEq.go 55 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                    unfold parseEq.go
                    show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                    rfl
                  ·
                    unfold parseRel
                    rw [show parseShift 54 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
                    · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
                        | none => none
                        | some (lhs, st2) => parseRel.go 54 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                      show parseRel.go 54 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                      unfold parseRel.go
                      show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                      rfl
                    ·
                      unfold parseShift
                      rw [show parseAdd 53 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
                      · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
                          | none => none
                          | some (lhs, st2) => parseShift.go 53 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                        show parseShift.go 53 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                        unfold parseShift.go
                        show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                        rfl
                      ·
                        unfold parseAdd
                        rw [show parseMul 52 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
                        · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
                            | none => none
                            | some (lhs, st2) => parseAdd.go 52 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                          show parseAdd.go 52 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                          unfold parseAdd.go
                          show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                          rfl
                        ·
                          unfold parseMul
                          rw [show parsePow 51 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
                          · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
                              | none => none
                              | some (lhs, st2) => parseMul.go 51 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                            show parseMul.go 51 (Arith.lit 5) ( { toks := [Tok.num "5"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                            unfold parseMul.go
                            show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                            rfl
                          ·
                            unfold parsePow
                            rw [show parseUnary 50 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
                            · show (match some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) with
                                | none => none
                                | some (base, st2) =>
                                  match BashLean.Semantics.eatOp st2 "**" with
                                  | some st3 => none
                                  | none => some (base, st2)) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                              show some (Arith.lit 5, ( { toks := [Tok.num "5"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                              rfl
                            ·
                              unfold parseUnary
                              rw [show parsePrimary 49 { toks := [Tok.num "5"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 }) from ?_]
                              · rw [show BashLean.Semantics.peek ( { toks := [Tok.num "5"], pos := 0 } : PState ) = some (Tok.num "5") from rfl]
                              ·
                                unfold parsePrimary
                                show (match BashLean.Semantics.peek ( { toks := [Tok.num "5"], pos := 0 } : PState ) with
                                  | some (Tok.num text) => match parseNumber text with
                                    | some n => some (Arith.lit n, BashLean.Semantics.advance ( { toks := [Tok.num "5"], pos := 0 } : PState ))
                                    | none => none
                                  | _ => none) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                                rw [show BashLean.Semantics.peek ( { toks := [Tok.num "5"], pos := 0 } : PState ) = some (Tok.num "5") from rfl]
                                show (match parseNumber "5" with
                                  | some n => some (Arith.lit n, ( { toks := [Tok.num "5"], pos := 1 } : PState ))
                                  | none => none) = some (Arith.lit 5, { toks := [Tok.num "5"], pos := 1 })
                                rw [parseNumber_five]

theorem parseComma_05 : parseComma 64 { toks := [Tok.num "05"], pos := 0 } =
    some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) := by
  unfold parseComma
  rw [show parseAssign 63 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
  · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
      | none => none
      | some (lhs, st2) => parseComma.go 63 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
    show parseComma.go 63 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
    unfold parseComma.go
    show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
    rfl
  ·
    unfold parseAssign
    rw [show parseTernary 62 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
    · have hp : BashLean.Semantics.peek ( { toks := [Tok.num "05"], pos := 0 } : PState ) = some (Tok.num "05") := rfl
      have hp1 : BashLean.Semantics.peekAt ( { toks := [Tok.num "05"], pos := 0 } : PState ) 1 = none := rfl
      rw [hp, hp1]
    ·
      unfold parseTernary
      rw [show parseLor 61 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
      · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
          | none => none
          | some (cond, st2) =>
            match BashLean.Semantics.eatOp st2 "?" with
            | none => some (cond, st2)
            | some st3 => none) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
        show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
        rfl
      ·
        unfold parseLor
        rw [show parseLand 60 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
        · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
            | none => none
            | some (lhs, st2) => parseLor.go 60 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
          show parseLor.go 60 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
          unfold parseLor.go
          show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
          rfl
        ·
          unfold parseLand
          rw [show parseBitOr 59 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
          · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
              | none => none
              | some (lhs, st2) => parseLand.go 59 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
            show parseLand.go 59 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
            unfold parseLand.go
            show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
            rfl
          ·
            unfold parseBitOr
            rw [show parseBitXor 58 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
            · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
                | none => none
                | some (lhs, st2) => parseBitOr.go 58 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
              show parseBitOr.go 58 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
              unfold parseBitOr.go
              show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
              rfl
            ·
              unfold parseBitXor
              rw [show parseBitAnd 57 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
              · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
                  | none => none
                  | some (lhs, st2) => parseBitXor.go 57 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                show parseBitXor.go 57 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                unfold parseBitXor.go
                show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                rfl
              ·
                unfold parseBitAnd
                rw [show parseEq 56 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
                · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
                    | none => none
                    | some (lhs, st2) => parseBitAnd.go 56 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                  show parseBitAnd.go 56 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                  unfold parseBitAnd.go
                  show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                  rfl
                ·
                  unfold parseEq
                  rw [show parseRel 55 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
                  · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
                      | none => none
                      | some (lhs, st2) => parseEq.go 55 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                    show parseEq.go 55 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                    unfold parseEq.go
                    show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                    rfl
                  ·
                    unfold parseRel
                    rw [show parseShift 54 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
                    · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
                        | none => none
                        | some (lhs, st2) => parseRel.go 54 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                      show parseRel.go 54 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                      unfold parseRel.go
                      show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                      rfl
                    ·
                      unfold parseShift
                      rw [show parseAdd 53 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
                      · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
                          | none => none
                          | some (lhs, st2) => parseShift.go 53 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                        show parseShift.go 53 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                        unfold parseShift.go
                        show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                        rfl
                      ·
                        unfold parseAdd
                        rw [show parseMul 52 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
                        · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
                            | none => none
                            | some (lhs, st2) => parseAdd.go 52 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                          show parseAdd.go 52 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                          unfold parseAdd.go
                          show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                          rfl
                        ·
                          unfold parseMul
                          rw [show parsePow 51 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
                          · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
                              | none => none
                              | some (lhs, st2) => parseMul.go 51 lhs st2) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                            show parseMul.go 51 (Arith.lit 5) ( { toks := [Tok.num "05"], pos := 1 } : PState ) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                            unfold parseMul.go
                            show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                            rfl
                          ·
                            unfold parsePow
                            rw [show parseUnary 50 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
                            · show (match some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) with
                                | none => none
                                | some (base, st2) =>
                                  match BashLean.Semantics.eatOp st2 "**" with
                                  | some st3 => none
                                  | none => some (base, st2)) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                              show some (Arith.lit 5, ( { toks := [Tok.num "05"], pos := 1 } : PState )) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                              rfl
                            ·
                              unfold parseUnary
                              rw [show parsePrimary 49 { toks := [Tok.num "05"], pos := 0 } = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 }) from ?_]
                              · rw [show BashLean.Semantics.peek ( { toks := [Tok.num "05"], pos := 0 } : PState ) = some (Tok.num "05") from rfl]
                              ·
                                unfold parsePrimary
                                show (match BashLean.Semantics.peek ( { toks := [Tok.num "05"], pos := 0 } : PState ) with
                                  | some (Tok.num text) => match parseNumber text with
                                    | some n => some (Arith.lit n, BashLean.Semantics.advance ( { toks := [Tok.num "05"], pos := 0 } : PState ))
                                    | none => none
                                  | _ => none) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                                rw [show BashLean.Semantics.peek ( { toks := [Tok.num "05"], pos := 0 } : PState ) = some (Tok.num "05") from rfl]
                                show (match parseNumber "05" with
                                  | some n => some (Arith.lit n, ( { toks := [Tok.num "05"], pos := 1 } : PState ))
                                  | none => none) = some (Arith.lit 5, { toks := [Tok.num "05"], pos := 1 })
                                rw [parseNumber_05]

theorem parseComma_one : parseComma 64 { toks := [Tok.num "1"], pos := 0 } =
    some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) := by
  unfold parseComma
  rw [show parseAssign 63 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
  · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
      | none => none
      | some (lhs, st2) => parseComma.go 63 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
    show parseComma.go 63 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
    unfold parseComma.go
    show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
    rfl
  ·
    unfold parseAssign
    rw [show parseTernary 62 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
    · have hp : BashLean.Semantics.peek ( { toks := [Tok.num "1"], pos := 0 } : PState ) = some (Tok.num "1") := rfl
      have hp1 : BashLean.Semantics.peekAt ( { toks := [Tok.num "1"], pos := 0 } : PState ) 1 = none := rfl
      rw [hp, hp1]
    ·
      unfold parseTernary
      rw [show parseLor 61 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
      · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
          | none => none
          | some (cond, st2) =>
            match BashLean.Semantics.eatOp st2 "?" with
            | none => some (cond, st2)
            | some st3 => none) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
        show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
        rfl
      ·
        unfold parseLor
        rw [show parseLand 60 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
        · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
            | none => none
            | some (lhs, st2) => parseLor.go 60 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
          show parseLor.go 60 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
          unfold parseLor.go
          show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
          rfl
        ·
          unfold parseLand
          rw [show parseBitOr 59 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
          · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
              | none => none
              | some (lhs, st2) => parseLand.go 59 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
            show parseLand.go 59 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
            unfold parseLand.go
            show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
            rfl
          ·
            unfold parseBitOr
            rw [show parseBitXor 58 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
            · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
                | none => none
                | some (lhs, st2) => parseBitOr.go 58 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
              show parseBitOr.go 58 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
              unfold parseBitOr.go
              show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
              rfl
            ·
              unfold parseBitXor
              rw [show parseBitAnd 57 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
              · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
                  | none => none
                  | some (lhs, st2) => parseBitXor.go 57 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                show parseBitXor.go 57 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                unfold parseBitXor.go
                show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                rfl
              ·
                unfold parseBitAnd
                rw [show parseEq 56 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
                · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
                    | none => none
                    | some (lhs, st2) => parseBitAnd.go 56 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                  show parseBitAnd.go 56 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                  unfold parseBitAnd.go
                  show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                  rfl
                ·
                  unfold parseEq
                  rw [show parseRel 55 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
                  · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
                      | none => none
                      | some (lhs, st2) => parseEq.go 55 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                    show parseEq.go 55 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                    unfold parseEq.go
                    show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                    rfl
                  ·
                    unfold parseRel
                    rw [show parseShift 54 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
                    · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
                        | none => none
                        | some (lhs, st2) => parseRel.go 54 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                      show parseRel.go 54 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                      unfold parseRel.go
                      show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                      rfl
                    ·
                      unfold parseShift
                      rw [show parseAdd 53 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
                      · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
                          | none => none
                          | some (lhs, st2) => parseShift.go 53 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                        show parseShift.go 53 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                        unfold parseShift.go
                        show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                        rfl
                      ·
                        unfold parseAdd
                        rw [show parseMul 52 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
                        · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
                            | none => none
                            | some (lhs, st2) => parseAdd.go 52 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                          show parseAdd.go 52 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                          unfold parseAdd.go
                          show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                          rfl
                        ·
                          unfold parseMul
                          rw [show parsePow 51 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
                          · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
                              | none => none
                              | some (lhs, st2) => parseMul.go 51 lhs st2) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                            show parseMul.go 51 (Arith.lit 1) ( { toks := [Tok.num "1"], pos := 1 } : PState ) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                            unfold parseMul.go
                            show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                            rfl
                          ·
                            unfold parsePow
                            rw [show parseUnary 50 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
                            · show (match some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) with
                                | none => none
                                | some (base, st2) =>
                                  match BashLean.Semantics.eatOp st2 "**" with
                                  | some st3 => none
                                  | none => some (base, st2)) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                              show some (Arith.lit 1, ( { toks := [Tok.num "1"], pos := 1 } : PState )) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                              rfl
                            ·
                              unfold parseUnary
                              rw [show parsePrimary 49 { toks := [Tok.num "1"], pos := 0 } = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 }) from ?_]
                              · rw [show BashLean.Semantics.peek ( { toks := [Tok.num "1"], pos := 0 } : PState ) = some (Tok.num "1") from rfl]
                              ·
                                unfold parsePrimary
                                show (match BashLean.Semantics.peek ( { toks := [Tok.num "1"], pos := 0 } : PState ) with
                                  | some (Tok.num text) => match parseNumber text with
                                    | some n => some (Arith.lit n, BashLean.Semantics.advance ( { toks := [Tok.num "1"], pos := 0 } : PState ))
                                    | none => none
                                  | _ => none) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                                rw [show BashLean.Semantics.peek ( { toks := [Tok.num "1"], pos := 0 } : PState ) = some (Tok.num "1") from rfl]
                                show (match parseNumber "1" with
                                  | some n => some (Arith.lit n, ( { toks := [Tok.num "1"], pos := 1 } : PState ))
                                  | none => none) = some (Arith.lit 1, { toks := [Tok.num "1"], pos := 1 })
                                rw [parseNumber_one]

theorem parseComma_hello : parseComma 64 { toks := [Tok.name "hello"], pos := 0 } =
    some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) := by
  unfold parseComma
  rw [show parseAssign 63 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
  · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
      | none => none
      | some (lhs, st2) => parseComma.go 63 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
    show parseComma.go 63 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
    unfold parseComma.go
    show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
    rfl
  ·
    unfold parseAssign
    rw [show parseTernary 62 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
    · have hp : BashLean.Semantics.peek ( { toks := [Tok.name "hello"], pos := 0 } : PState ) = some (Tok.name "hello") := rfl
      have hp1 : BashLean.Semantics.peekAt ( { toks := [Tok.name "hello"], pos := 0 } : PState ) 1 = none := rfl
      rw [hp, hp1]
    ·
      unfold parseTernary
      rw [show parseLor 61 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
      · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
          | none => none
          | some (cond, st2) =>
            match BashLean.Semantics.eatOp st2 "?" with
            | none => some (cond, st2)
            | some st3 => none) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
        show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
        rfl
      ·
        unfold parseLor
        rw [show parseLand 60 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
        · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
            | none => none
            | some (lhs, st2) => parseLor.go 60 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
          show parseLor.go 60 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
          unfold parseLor.go
          show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
          rfl
        ·
          unfold parseLand
          rw [show parseBitOr 59 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
          · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
              | none => none
              | some (lhs, st2) => parseLand.go 59 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
            show parseLand.go 59 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
            unfold parseLand.go
            show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
            rfl
          ·
            unfold parseBitOr
            rw [show parseBitXor 58 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
            · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
                | none => none
                | some (lhs, st2) => parseBitOr.go 58 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
              show parseBitOr.go 58 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
              unfold parseBitOr.go
              show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
              rfl
            ·
              unfold parseBitXor
              rw [show parseBitAnd 57 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
              · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
                  | none => none
                  | some (lhs, st2) => parseBitXor.go 57 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                show parseBitXor.go 57 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                unfold parseBitXor.go
                show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                rfl
              ·
                unfold parseBitAnd
                rw [show parseEq 56 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
                · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
                    | none => none
                    | some (lhs, st2) => parseBitAnd.go 56 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                  show parseBitAnd.go 56 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                  unfold parseBitAnd.go
                  show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                  rfl
                ·
                  unfold parseEq
                  rw [show parseRel 55 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
                  · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
                      | none => none
                      | some (lhs, st2) => parseEq.go 55 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                    show parseEq.go 55 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                    unfold parseEq.go
                    show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                    rfl
                  ·
                    unfold parseRel
                    rw [show parseShift 54 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
                    · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
                        | none => none
                        | some (lhs, st2) => parseRel.go 54 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                      show parseRel.go 54 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                      unfold parseRel.go
                      show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                      rfl
                    ·
                      unfold parseShift
                      rw [show parseAdd 53 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
                      · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
                          | none => none
                          | some (lhs, st2) => parseShift.go 53 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                        show parseShift.go 53 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                        unfold parseShift.go
                        show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                        rfl
                      ·
                        unfold parseAdd
                        rw [show parseMul 52 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
                        · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
                            | none => none
                            | some (lhs, st2) => parseAdd.go 52 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                          show parseAdd.go 52 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                          unfold parseAdd.go
                          show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                          rfl
                        ·
                          unfold parseMul
                          rw [show parsePow 51 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
                          · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
                              | none => none
                              | some (lhs, st2) => parseMul.go 51 lhs st2) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                            show parseMul.go 51 (Arith.var "hello") ( { toks := [Tok.name "hello"], pos := 1 } : PState ) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                            unfold parseMul.go
                            show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                            rfl
                          ·
                            unfold parsePow
                            rw [show parseUnary 50 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
                            · show (match some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) with
                                | none => none
                                | some (base, st2) =>
                                  match BashLean.Semantics.eatOp st2 "**" with
                                  | some st3 => none
                                  | none => some (base, st2)) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                              show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                              rfl
                            ·
                              unfold parseUnary
                              rw [show parsePrimary 49 { toks := [Tok.name "hello"], pos := 0 } = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 }) from ?_]
                              · rw [show BashLean.Semantics.peek ( { toks := [Tok.name "hello"], pos := 0 } : PState ) = some (Tok.name "hello") from rfl]
                              ·
                                unfold parsePrimary
                                show (match BashLean.Semantics.peek ( { toks := [Tok.name "hello"], pos := 0 } : PState ) with
                                  | some (Tok.name n) => match BashLean.Semantics.peekAt ( { toks := [Tok.name "hello"], pos := 0 } : PState ) 1 with
                                    | some (Tok.op "++") => some (Arith.postInc n, BashLean.Semantics.advance (BashLean.Semantics.advance ( { toks := [Tok.name "hello"], pos := 0 } : PState )))
                                    | some (Tok.op "--") => some (Arith.postDec n, BashLean.Semantics.advance (BashLean.Semantics.advance ( { toks := [Tok.name "hello"], pos := 0 } : PState )))
                                    | some Tok.openBracket => none
                                    | _ => some (Arith.var n, BashLean.Semantics.advance ( { toks := [Tok.name "hello"], pos := 0 } : PState ))
                                  | _ => none) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                                rw [show BashLean.Semantics.peek ( { toks := [Tok.name "hello"], pos := 0 } : PState ) = some (Tok.name "hello") from rfl]
                                rw [show BashLean.Semantics.peekAt ( { toks := [Tok.name "hello"], pos := 0 } : PState ) 1 = none from rfl]
                                show some (Arith.var "hello", ( { toks := [Tok.name "hello"], pos := 1 } : PState )) = some (Arith.var "hello", { toks := [Tok.name "hello"], pos := 1 })
                                rfl

end BashLean.Semantics
