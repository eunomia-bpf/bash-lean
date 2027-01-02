import BashLean.Semantics.StaticWordProofs
import BashLean.Semantics.CaseConversion
import BashLean.Semantics.TransformQuoting

open BashLean.Syntax BashLean.Parser BashLean.OS

/-!
# Transform quoting proofs

Proofs that the `${NAME@Q}`, `${NAME@K}` and `${NAME@k}` transforms
quote a set value with the shared `quoteBytesUtf8` helper
in `BashLean.Semantics.TransformQuoting`: for a scalar, GNU Bash 5.2
prints `@K` and `@k` exactly as `@Q` does.
-/

namespace BashLean.Semantics

/-- `@Q` quotes a set value with the shared `quoteBytesUtf8` helper. -/
theorem expandTransform_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .quoted =
      some (quoteBytesUtf8 v.toByteArray.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv]

/-- `@K` quotes a set value exactly as `@Q` does, reusing the
shared `quoteBytesUtf8` helper. -/
theorem expandTransform_quotedPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs =
      some (quoteBytesUtf8 v.toByteArray.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv]

/-- `@k` quotes a set value exactly as `@Q` does, reusing the
shared `quoteBytesUtf8` helper. -/
theorem expandTransform_splitPairs {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .splitPairs =
      some (quoteBytesUtf8 v.toByteArray.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray, hv]

/-- The `@K` quoting agrees with the `@Q` quoting on set values,
since both dispatch to the same `quoteBytesUtf8` call. -/
theorem expandTransform_quotedPairs_eq_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .quotedPairs =
      expandTransform env (.variable n.toUTF8 none) .quoted := by
  rw [expandTransform_quotedPairs hv, expandTransform_quoted hv]

/-- The `@k` quoting agrees with the `@Q` quoting on set values,
since both dispatch to the same `quoteBytesUtf8` call. -/
theorem expandTransform_splitPairs_eq_quoted {env : Env} {n v : String}
    (hv : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .splitPairs =
      expandTransform env (.variable n.toUTF8 none) .quoted := by
  rw [expandTransform_splitPairs hv, expandTransform_quoted hv]

/-- A multibyte value with no control bytes quotes as a single-quoted
string printing its bytes unchanged. -/
theorem quoteBytesUtf8_latin1 (v : List UInt8) (hv : v ≠ [39]) (h : allPlainQuote v = true) :
    quoteBytesUtf8 v = plainQuoted v := by
  simp [quoteBytesUtf8, hv, h]

/-- `é` (`[195, 169]`) is accepted by `transformCaseOk` and `@U`
uppercases it through the Latin-1 pair map. -/
theorem transformCaseOk_latin1 :
    transformCaseOk [195, 169] = true ∧
    applyCase true true none [195, 169] = [195, 137] := by
  constructor <;> rfl

/-- A Greek letter (`α`, `[206, 177]`) rejects `transformCaseOk`:
its uppercase is a different three-byte form the bytewise maps
cannot show. -/
theorem transformCaseOk_greek_false : transformCaseOk [206, 177] = false := rfl

/-- A three-byte character (`€`, `[226, 130, 172]`) rejects
`transformCaseOk` even though the bytewise maps leave it
unchanged: three-byte characters have case mappings (e.g.
`ḁ` → `Ḁ`) the maps cannot show, so they fail closed. -/
theorem transformCaseOk_euro_false : transformCaseOk [226, 130, 172] = false := rfl

/-- A four-byte character (`𐐨`, `[240, 144, 144, 168]`) rejects
`transformCaseOk`: its uppercase `𐐀` is a different four-byte
form. -/
theorem transformCaseOk_deseret_false : transformCaseOk [240, 144, 144, 168] = false := rfl

/-- A two-byte character outside Latin-1 (`Ā`, `[196, 128]`)
rejects `transformCaseOk`: its lowercase `ā` is a different
two-byte form. -/
theorem transformCaseOk_latinExtended_false : transformCaseOk [196, 128] = false := rfl

/-- `µ` (`[194, 181]`) rejects `transformCaseOk`: Bash uppercases
it to `Μ` (U+039C), a three-byte form the bytewise maps cannot
show, even though the second byte lies in the Latin-1 letter
range. -/
theorem transformCaseOk_micro_false : transformCaseOk [194, 181] = false := rfl

/-- `ß` (`[195, 159]`) rejects `transformCaseOk`: its uppercase
`ẞ` is a three-byte form. -/
theorem transformCaseOk_sharpS_false : transformCaseOk [195, 159] = false := rfl

/-- `é` (`[195, 169]`) still accepts `transformCaseOk` and `@U`
uppercases it through the Latin-1 pair map. -/
theorem transformCaseOk_e_acute : transformCaseOk [195, 169] = true := rfl

/-- `À` (`[195, 128]`) still accepts `transformCaseOk` and `@L`
lowercases it through the Latin-1 pair map. -/
theorem transformCaseOk_capital_a_grave :
    transformCaseOk [195, 128] = true ∧
    applyCase false true none [195, 128] = [195, 160] := by
  constructor <;> rfl

/-- Atomic facts about the byte-level helpers, each by `rfl`,
so the quoting theorems below can unfold the well-founded
recursors once with `simp` and finish by rewriting. -/
theorem isContinuationByte_128 : isContinuationByte 128 = true := rfl
theorem isContinuationByte_133 : isContinuationByte 133 = true := rfl
theorem isContinuationByte_168 : isContinuationByte 168 = true := rfl
theorem isContinuationByte_184 : isContinuationByte 184 = true := rfl
theorem isContinuationByte_191 : isContinuationByte 191 = true := rfl
theorem isContinuationByte_181 : isContinuationByte 181 = true := rfl
theorem charLen?_a : charLen? [97, 39, 9] = 1 := by simp [charLen?, charLength]
theorem charLen?_q : charLen? [39, 9] = 1 := by simp [charLen?, charLength]
theorem charLen?_t : charLen? [9] = 1 := by simp [charLen?, charLength]
theorem charLen?_bs : charLen? [92, 9] = 1 := by simp [charLen?, charLength]
theorem charLen?_c1 : charLen? [194, 133] = 2 := by simp [charLen?, charLength, isContinuationByte_133]
theorem charLen?_ls : charLen? [226, 128, 168] = 3 := by simp [charLen?, charLength, isContinuationByte_128, isContinuationByte_168]
theorem charLen?_gr : charLen? [205, 184] = 2 := by simp [charLen?, charLength, isContinuationByte_184]
theorem charLen?_nc : charLen? [239, 191, 191] = 3 := by simp [charLen?, charLength, isContinuationByte_191]
theorem charLen?_a2 : charLen? [97, 9, 194, 181, 98] = 1 := by simp [charLen?, charLength]
theorem charLen?_t2 : charLen? [9, 194, 181, 98] = 1 := by simp [charLen?, charLength]
theorem charLen?_mu : charLen? [194, 181, 98] = 2 := by simp [charLen?, charLength, isContinuationByte_181]
theorem charLen?_b : charLen? [98] = 1 := by simp [charLen?, charLength]
theorem cp_c1 : codePointOf [194, 133] = 133 := rfl
theorem cp_ls : codePointOf [226, 128, 168] = 0x2028 := rfl
theorem cp_gr : codePointOf [205, 184] = 0x378 := rfl
theorem cp_nc : codePointOf [239, 191, 191] = 0xFFFF := rfl
theorem cp_mu : codePointOf [194, 181] = 181 := rfl
theorem ipc_133 : isPrintableCode 133 = false := rfl
theorem ipc_ls : isPrintableCode 0x2028 = false := rfl
theorem ipc_gr : isPrintableCode 0x378 = false := rfl
theorem ipc_nc : isPrintableCode 0xFFFF = false := rfl
theorem ipc_mu : isPrintableCode 181 = true := rfl
theorem qb_39 : quoteByteAnsi 39 = [92, 39] := rfl
theorem qb_9 : quoteByteAnsi 9 = [92, 116] := rfl
theorem qb_92 : quoteByteAnsi 92 = [92, 92] := rfl
theorem qb_194 : quoteByteAnsi 194 = [92, 51, 48, 50] := rfl
theorem qb_133 : quoteByteAnsi 133 = [92, 50, 48, 53] := rfl
theorem qb_226 : quoteByteAnsi 226 = [92, 51, 52, 50] := rfl
theorem qb_128 : quoteByteAnsi 128 = [92, 50, 48, 48] := rfl
theorem qb_168 : quoteByteAnsi 168 = [92, 50, 53, 48] := rfl
theorem qb_205 : quoteByteAnsi 205 = [92, 51, 49, 53] := rfl
theorem qb_184 : quoteByteAnsi 184 = [92, 50, 55, 48] := rfl
theorem qb_239 : quoteByteAnsi 239 = [92, 51, 53, 55] := rfl
theorem qb_191 : quoteByteAnsi 191 = [92, 50, 55, 55] := rfl
theorem take2_c1 : List.take 2 [194, 133] = [194, 133] := rfl
theorem take3_ls : List.take 3 [226, 128, 168] = [226, 128, 168] := rfl
theorem take2_gr : List.take 2 [205, 184] = [205, 184] := rfl
theorem take3_nc : List.take 3 [239, 191, 191] = [239, 191, 191] := rfl
theorem take2_mu : List.take 2 [194, 181, 98] = [194, 181] := rfl
theorem drop2_c1 : List.drop 2 [194, 133] = [] := rfl
theorem drop3_ls : List.drop 3 [226, 128, 168] = [] := rfl
theorem drop2_gr : List.drop 2 [205, 184] = [] := rfl
theorem drop3_nc : List.drop 3 [239, 191, 191] = [] := rfl
theorem drop2_mu : List.drop 2 [194, 181, 98] = [98] := rfl

theorem isPrintableByte_98 : isPrintableByte 98 = true := rfl
theorem isPrintableByte_97 : isPrintableByte 97 = true := rfl
theorem isPrintableByte_39 : isPrintableByte 39 = true := rfl
theorem isPrintableByte_9 : isPrintableByte 9 = false := rfl
theorem isPrintableByte_92 : isPrintableByte 92 = true := rfl

theorem allPlainQuote_quote_tab : allPlainQuote [97, 39, 9] = false := by
  simp [allPlainQuote, charLen?_a, charLen?_q, charLen?_t]

theorem ansiQuoteBytes_quote_tab : ansiQuoteBytes [97, 39, 9] = [97, 92, 39, 92, 116] := by
  simp [ansiQuoteBytes, charLen?_a, charLen?_q, charLen?_t, qb_39, qb_9, isPrintableByte_97, isPrintableByte_9]

theorem quoteBytesUtf8_quote_tab : quoteBytesUtf8 [97, 39, 9] = [36, 39, 97, 92, 39, 92, 116, 39] := by
  simp [quoteBytesUtf8, allPlainQuote, ansiQuoteBytes, charLen?_a, charLen?_q, charLen?_t, qb_39, qb_9, isPrintableByte_97, isPrintableByte_9]

theorem quoteBytesUtf8_c1_control : quoteBytesUtf8 [194, 133] = [36, 39, 92, 51, 48, 50, 92, 50, 48, 53, 39] := by
  simp [quoteBytesUtf8, allPlainQuote, ansiQuoteBytes, charLen?_c1, cp_c1, ipc_133,
        drop2_c1, qb_194, qb_133]

theorem quoteBytesUtf8_line_separator : quoteBytesUtf8 [226, 128, 168] = [36, 39, 92, 51, 52, 50, 92, 50, 48, 48, 92, 50, 53, 48, 39] := by
  simp [quoteBytesUtf8, allPlainQuote, ansiQuoteBytes, charLen?_ls, cp_ls, ipc_ls,
        drop3_ls, qb_226, qb_128, qb_168]

theorem quoteBytesUtf8_unassigned_greek : quoteBytesUtf8 [205, 184] = [36, 39, 92, 51, 49, 53, 92, 50, 55, 48, 39] := by
  simp [quoteBytesUtf8, allPlainQuote, ansiQuoteBytes, charLen?_gr, cp_gr, ipc_gr,
        drop2_gr, qb_205, qb_184]

theorem quoteBytesUtf8_noncharacter : quoteBytesUtf8 [239, 191, 191] = [36, 39, 92, 51, 53, 55, 92, 50, 55, 55, 92, 50, 55, 55, 39] := by
  simp [quoteBytesUtf8, allPlainQuote, ansiQuoteBytes, charLen?_nc, cp_nc, ipc_nc,
        drop3_nc, qb_239, qb_191]

theorem quoteBytesUtf8_printable_multibyte_in_ansi : quoteBytesUtf8 [97, 9, 194, 181, 98] = [36, 39, 97, 92, 116, 194, 181, 98, 39] := by
  simp [quoteBytesUtf8, allPlainQuote, ansiQuoteBytes, charLen?_a2, charLen?_t2, charLen?_mu,
        charLen?_b, take2_mu, cp_mu, ipc_mu, drop2_mu, qb_9, isPrintableByte_97, isPrintableByte_9, isPrintableByte_98]

theorem quoteBytesUtf8_backslash_tab : quoteBytesUtf8 [92, 9] = [36, 39, 92, 92, 92, 116, 39] := by
  simp [quoteBytesUtf8, allPlainQuote, ansiQuoteBytes, charLen?_bs, charLen?_t, qb_92, qb_9, isPrintableByte_92, isPrintableByte_9]

end BashLean.Semantics
