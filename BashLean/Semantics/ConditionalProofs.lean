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
        ⟨⟨0, 0⟩, [.parameter (.bare (.variable "X".toUTF8 none))]⟩ = some subject)
    (hvalid : utf8Chars subject.toUTF8.toList ≠ none) :
    matchPattern env
        ⟨⟨0, 0⟩, [.parameter (.bare (.variable "X".toUTF8 none))]⟩
        ⟨⟨0, 0⟩, [.star]⟩ = some true := by
  simp only [matchPattern, hs, compileCondPattern_star]
  unfold casePatternMatchesAny
  by_cases hascii : subject.toUTF8.toList.all (· < 128) = true
  · rw [if_pos hascii, casePatternMatches_all]
  · rw [if_neg hascii]
    unfold casePatternMatchesUTF8
    cases hdec : utf8Chars subject.toUTF8.toList with
    | none => exact absurd hdec hvalid
    | some chars =>
        have hlen : subject.toUTF8.toList.length <
            [GlobTok.all].length + subject.toUTF8.toList.length + 1 := by omega
        simp only
        rw [globMatchUTF8Fuel_all subject.toUTF8.toList hlen]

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
      ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some true := by
  have h5 : arithOperand env ⟨⟨0, 0⟩, [.literal "5".toUTF8]⟩ = some (5, env) :=
    arithOperand_lit env
  have h05 : arithOperand env ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some (5, env) := by
    have h1 : staticString? env ⟨⟨0, 0⟩, [.literal "05".toUTF8]⟩ = some "05" := by
      simp [staticString?, staticWord?, expandParts, expandPart,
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
      simp [staticString?, staticWord?, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, h1]
    have hp : parseArith "hello" = some (.var "hello") := parseArith_hello
    have he : evalArithDefault env (.var "hello") = some (0, env) := by
      unfold evalArithDefault defaultFuel
      simp [evalArith, lookupArith, henv]
    simp [evalArithText, hp, he]
  have h1 : arithOperand env ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some (1, env) := by
    have hs : staticString? env ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some "1" := by
      simp [staticString?, staticWord?, expandParts, expandPart,
        fromUTF8?_toByteArray_toList]
    rw [arithOperand, hs]
    have hp : parseArith "1" = some (.lit 1) := parseArith_one
    simp [evalArithText, hp, evalArithDefault, evalArith_lit, wrap64]
  simp only [matchArith, hh, h1]
  rfl

end BashLean.Semantics
