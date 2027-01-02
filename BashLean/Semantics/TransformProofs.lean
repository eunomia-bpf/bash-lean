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
`transformCaseOk`: many three-byte characters have a case of a
different length, so the bytewise maps are not sound for them. -/
theorem transformCaseOk_euro_false : transformCaseOk [226, 130, 172] = false := rfl

/-- `µ` (`[194, 181]`) rejects `transformCaseOk` even though its
second byte lies in the Latin-1 pair range: its uppercase is the
three-byte `Μ` (U+039C), outside the pair fragment. -/
theorem transformCaseOk_micro_false : transformCaseOk [194, 181] = false := rfl

/-- A four-byte character (U+10428, `[240, 144, 144, 168]`) rejects
`transformCaseOk`: its uppercase is a different four-byte form
(U+10400) the bytewise maps cannot show. -/
theorem transformCaseOk_deseret_false :
    transformCaseOk [240, 144, 144, 168] = false := rfl

/-- An unassigned code point (`\u0378`, `[205, 184]`) quotes as
byte-wise octal in the `$'…'` form, not as a raw character. -/
theorem quoteBytesUtf8_unassigned :
    quoteBytesUtf8 [205, 184] = [36, 39, 92, 51, 49, 53, 92, 50, 55, 48, 39] := by
  have h : allPlainQuote [205, 184] = false := by
    have h2 : charLen? [205, 184] = 2 := by decide
    have hp : plainPair? 205 184 = false := by decide
    unfold allPlainQuote
    rw [h2]
    simp [hp]
  have h2 : charLen? [205, 184] = 2 := by decide
  have hp2 : plainPair? 205 ([184].getD 0 0) = false := by decide
  unfold quoteBytesUtf8
  rw [h]
  unfold ansiQuoteBytes
  rw [h2]
  rw [hp2]
  simp only [Bool.false_eq_true, ite_false]
  show (36 :: 39 :: (quoteByteAnsi 205 ++ quoteByteAnsi ([184].getD 0 0) ++ ansiQuoteBytes (List.drop 2 [205, 184])) ++ [39]) = _
  change (36 :: 39 :: (quoteByteAnsi 205 ++ quoteByteAnsi 184 ++ ansiQuoteBytes [])) ++ [39] = _
  unfold ansiQuoteBytes
  show (36 :: 39 :: (92 :: octal3 205 ++ 92 :: octal3 184) ++ [39]) = _
  simp [octal3, octDigit]

/-- A value mixing a single quote and a control byte quotes with
both escaped in the `$'…'` form, so the result is valid shell
syntax. -/
theorem quoteBytesUtf8_quote_and_tab :
    quoteBytesUtf8 [97, 39, 9] = [36, 39, 97, 92, 39, 92, 116, 39] := by
  have h9 : allPlainQuote [9] = false := by
    have h2 : charLen? [9] = 1 := by decide
    unfold allPlainQuote
    rw [h2]
    decide
  have h39 : allPlainQuote [39, 9] = false := by
    have h2 : charLen? [39, 9] = 1 := by decide
    unfold allPlainQuote
    rw [h2]
    simp [h9]
  have h : allPlainQuote [97, 39, 9] = false := by
    have h2 : charLen? [97, 39, 9] = 1 := by decide
    unfold allPlainQuote
    rw [h2]
    simp [h39]
  unfold quoteBytesUtf8
  rw [h]
  show (36 :: 39 :: (ansiQuoteBytes [97, 39, 9] ++ [39])) = _
  have ha : ansiQuoteBytes [97, 39, 9] = [97, 92, 39, 92, 116] := by
    have h2 : charLen? [97, 39, 9] = 1 := by decide
    have h2' : charLen? [39, 9] = 1 := by decide
    have h2'' : charLen? [9] = 1 := by decide
    unfold ansiQuoteBytes
    rw [h2]
    show ([97] ++ ansiQuoteBytes [39, 9]) = _
    unfold ansiQuoteBytes
    rw [h2']
    show ([97] ++ (quoteByteAnsi 39 ++ ansiQuoteBytes [9])) = _
    unfold ansiQuoteBytes
    rw [h2'']
    show ([97] ++ (quoteByteAnsi 39 ++ (if isPrintableByte 9 = true then [9] else [92, 116]) ++ ansiQuoteBytes [])) = _
    have hi : isPrintableByte 9 = false := by decide
    rw [hi]
    show ([97] ++ (quoteByteAnsi 39 ++ [92, 116] ++ ansiQuoteBytes [])) = _
    rw [show ansiQuoteBytes [] = [] from by rw [ansiQuoteBytes.eq_def]]
    simp [quoteByteAnsi]
  rw [ha]
  rfl

/-- A backslash in a value taking the `$'…'` form escapes as `\\`,
not as a bare backslash. -/
theorem quoteBytesUtf8_backslash_and_tab :
    quoteBytesUtf8 [97, 92, 98, 9] = [36, 39, 97, 92, 92, 98, 92, 116, 39] := by
  have h9 : allPlainQuote [9] = false := by
    have h2 : charLen? [9] = 1 := by decide
    unfold allPlainQuote
    rw [h2]
    decide
  have h98 : allPlainQuote [98, 9] = false := by
    have h2 : charLen? [98, 9] = 1 := by decide
    unfold allPlainQuote
    rw [h2]
    simp [h9]
  have h92 : allPlainQuote [92, 98, 9] = false := by
    have h2 : charLen? [92, 98, 9] = 1 := by decide
    unfold allPlainQuote
    rw [h2]
    simp [h98]
  have h : allPlainQuote [97, 92, 98, 9] = false := by
    have h2 : charLen? [97, 92, 98, 9] = 1 := by decide
    unfold allPlainQuote
    rw [h2]
    simp [h92]
  unfold quoteBytesUtf8
  rw [h]
  show (36 :: 39 :: (ansiQuoteBytes [97, 92, 98, 9] ++ [39])) = _
  have ha : ansiQuoteBytes [97, 92, 98, 9] = [97, 92, 92, 98, 92, 116] := by
    have h2 : charLen? [97, 92, 98, 9] = 1 := by decide
    have h2' : charLen? [92, 98, 9] = 1 := by decide
    have h2'' : charLen? [98, 9] = 1 := by decide
    have h2''' : charLen? [9] = 1 := by decide
    unfold ansiQuoteBytes
    rw [h2]
    show ([97] ++ ansiQuoteBytes [92, 98, 9]) = _
    unfold ansiQuoteBytes
    rw [h2']
    show ([97] ++ (quoteByteAnsi 92 ++ ansiQuoteBytes [98, 9])) = _
    unfold ansiQuoteBytes
    rw [h2'']
    show ([97] ++ (quoteByteAnsi 92 ++ ([98] ++ ansiQuoteBytes [9]))) = _
    unfold ansiQuoteBytes
    rw [h2''']
    show ([97] ++ (quoteByteAnsi 92 ++ ([98] ++ (if isPrintableByte 9 = true then [9] else [92, 116]) ++ ansiQuoteBytes []))) = _
    have hi : isPrintableByte 9 = false := by decide
    rw [hi]
    show ([97] ++ (quoteByteAnsi 92 ++ ([98] ++ [92, 116] ++ ansiQuoteBytes []))) = _
    rw [show ansiQuoteBytes [] = [] from by rw [ansiQuoteBytes.eq_def]]
    simp [quoteByteAnsi]
  rw [ha]
  rfl

end BashLean.Semantics
