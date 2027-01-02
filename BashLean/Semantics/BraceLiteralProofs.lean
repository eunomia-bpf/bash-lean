import BashLean.Semantics.Conditional
import BashLean.Semantics.ByteList
import BashLean.Semantics.BraceProofs

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## `[[ ... ]]` value operands keep brace and glob syntax literal

The parser reads a conditional value operand in `.conditional` mode:
`{a,b}` and `{1..1}` stay literal bytes instead of forming brace
alternatives or sequences, and `*`, `?` and `[` stay literal instead
of glob tokens. These proofs pin the expansion and pattern behaviour
that follows from that spelling. -/

/-- A brace-literal operand expands verbatim: the parser keeps
`{a,b}` and `{1..1}` as literal bytes in conditional mode, so the
static expansion is the spelling itself, not the brace expansion. -/
theorem staticString?_literal_bytes (env : Env) (s : String) :
    staticString? env ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩ = some s := by
  have h : staticWord? env ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩ = some s.toUTF8.toList := by
    rw [staticWord?_of_expandParts (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; rfl)]
    simp [expandParts, expandPart]
  rw [staticString?, h]
  simp [fromUTF8?_toByteArray_toList]

/-- A `*` written literally in a conditional value operand parses as
an escaped byte, which expands to the single byte `*`. -/
theorem staticString?_escaped_star (env : Env) :
    staticString? env ⟨⟨0, 0⟩, [.escaped 42]⟩ = some "*" := by
  have h : staticWord? env ⟨⟨0, 0⟩, [.escaped 42]⟩ = some [42] := by
    rw [staticWord?_of_expandParts (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; rfl)]
    simp [expandParts, expandPart]
  rw [staticString?, h]
  rfl

/-- Pure-literal tokens consume exactly the matching bytes: when
the token list is the literal rendering of the subject, the only
remainder is empty, and no other split exists. -/
theorem splitToks_map_lit_self (bs : List UInt8) :
    splitToks (bs.map GlobTok.lit) bs = [[]] := by
  induction bs with
  | nil => simp [splitToks]
  | cons b bs ih =>
    have h : (b == b) = true := by simp
    simp only [List.map_cons, splitToks, tokMatches, h, ih, if_true]

/-- A `.toks` part of pure literals matches exactly its own byte
string, through `splitToks` and the empty remainder. -/
theorem patMatches_toks_map_lit (bs : List UInt8) :
    patMatches [.toks (bs.map GlobTok.lit)] bs = true := by
  unfold patMatches
  have hfuel : patPartsSize [.toks (bs.map GlobTok.lit)] = bs.length + 1 := by
    simp [patPartsSize]
  rw [hfuel]
  -- The fuel is `bs.length + (bs.length + 1) + 1`, in particular
  -- positive, so the `.toks` clause applies.
  have hpos : 1 ≤ bs.length + (bs.length + 1) + 1 := by omega
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bs.length + (bs.length + 1) + 1 ≠ 0)
  rw [hf, matchPartsFuel, splitToks_map_lit_self]
  simp [matchPartsFuel]

/-- `[[ {a,b} = "{a,b}" ]]`: both sides are the literal spelling,
so the pattern matches. -/
theorem matchPattern_braces_literal (env : Env) :
    matchPattern env ⟨⟨0, 0⟩, [.literal "{a,b}".toUTF8]⟩
      ⟨⟨0, 0⟩, [.doubleQuoted [.literal "{a,b}".toUTF8]]⟩ = some true := by
  simp only [matchPattern, staticString?_literal_bytes]
  have hc : compilePatParts env [.doubleQuoted [.literal "{a,b}".toUTF8]] =
      some [.toks (("{a,b}".toUTF8.toList).map GlobTok.lit)] := by
    show compilePatPartsFuel env true _ _ = _
    rw [compilePatPartsFuel.eq_def]
    simp [compilePatSeg, compilePatSegFuel, compilePatPartsFuel, expandParts, expandPart]
  rw [hc]
  show (match some [.toks (("{a,b}".toUTF8.toList).map GlobTok.lit)] with
    | none => none
    | some parts => some (patMatches parts "{a,b}".toUTF8.toList)) = some true
  simp only [patMatches_toks_map_lit]

/-- `[[ {1..1} = 1 ]]` is false: the sequence stays literal, so the
subject is `{1..1}`, not the single expanded word `1`. -/
theorem matchPattern_sequence_not_singleton (env : Env) :
    matchPattern env ⟨⟨0, 0⟩, [.literal "{1..1}".toUTF8]⟩
      ⟨⟨0, 0⟩, [.literal "1".toUTF8]⟩ = some false := by
  simp only [matchPattern, staticString?_literal_bytes]
  have hc : compilePatParts env [.literal "1".toUTF8] = some [.toks [.lit 49]] := by
    show compilePatPartsFuel env true (64 + 64 * 1) [.literal "1".toUTF8] = _
    rw [compilePatPartsFuel.eq_def]
    simp [compilePatSeg, compilePatSegFuel, compilePatPartsFuel,
      byteArray_toList_eq_data_toList]
    rfl
  rw [hc]
  -- `splitToks` on `[.lit 49]` against a subject starting with `{`
  -- (123) leaves no remainder.
  have hbytes : ("{1..1}".toUTF8.toList : List UInt8) = [123, 49, 46, 46, 49, 125] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  have hsplit : splitToks [.lit 49] "{1..1}".toUTF8.toList = [] := by
    rw [hbytes]
    simp [splitToks, tokMatches]
  rw [hbytes] at hsplit ⊢
  show (match some [.toks [.lit 49]] with
    | none => none
    | some parts => some (patMatches parts [123, 49, 46, 46, 49, 125])) = some false
  unfold patMatches
  simp [matchPartsFuel, hsplit]

/-- `[[ * = "*" ]]`: the unquoted `*` is a value, not a pattern, so
it matches only the literal star. -/
theorem matchPattern_escaped_star (env : Env) :
    matchPattern env ⟨⟨0, 0⟩, [.escaped 42]⟩
      ⟨⟨0, 0⟩, [.doubleQuoted [.literal "*".toUTF8]]⟩ = some true := by
  simp only [matchPattern, staticString?_escaped_star]
  have hc : compilePatParts env [.doubleQuoted [.literal "*".toUTF8]] =
      some [.toks [.lit 42]] := by
    show compilePatPartsFuel env true (64 + 64 * 1)
      [.doubleQuoted [.literal "*".toUTF8]] = _
    rw [compilePatPartsFuel.eq_def]
    simp [compilePatSeg, compilePatSegFuel, compilePatPartsFuel, expandParts, expandPart,
      byteArray_toList_eq_data_toList]
    rfl
  rw [hc]
  have hstar : ("*".toUTF8.toList : List UInt8) = [42] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  show (match some [.toks [.lit 42]] with
    | none => none
    | some parts => some (patMatches parts "*".toUTF8.toList)) = some true
  rw [hstar]
  have hsplit : splitToks [.lit 42] [42] = [[]] := by
    simp [splitToks, tokMatches]
  unfold patMatches
  simp [matchPartsFuel, hsplit]


end BashLean.Semantics
