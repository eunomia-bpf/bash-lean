import BashLean.Semantics.Quote

/-!
# Proofs for bytewise quoting and `@E` decoding

`quoteBytes` on printable ASCII values is the single-quoted form, and
on any other byte list it is the `$'…'` form. `ansiQuoted` passes a
well-formed UTF-8 character through unescaped, and escapes every
other byte. `decodeEscapes` truncates at a decoded NUL, including a
`\u`/`\U` escape whose value is zero.
-/

namespace BashLean.Semantics

/-- A lone single quote quotes as `\'`, not the close-escape-reopen
form. -/
theorem quoteBytes_singleQuote : quoteBytes [39] = [92, 39] := by
  decide

/-- A value of only printable bytes takes the single-quoted form,
except the lone single quote. -/
theorem quoteBytes_printable (bs : List UInt8) (h : allPrintableUtf8 bs = true)
    (hne : bs ≠ [39]) :
    quoteBytes bs = plainQuoted bs := by
  simp [quoteBytes, h, hne]

/-- A value containing a non-printable byte takes the `$'…'` form. -/
theorem quoteBytes_nonPrintable (bs : List UInt8) (h : allPrintableUtf8 bs = false) :
    quoteBytes bs = ansiQuoted bs := by
  have hne : bs ≠ [39] := by
    rintro rfl
    simp [allPrintableUtf8, isPrintableByte] at h
  simp [quoteBytes, h, hne]

/-- `ansiQuoted` escapes a lone control byte and keeps printable
ASCII bytes unescaped. -/
theorem ansiQuoted_control :
    ansiQuoted [97, 1, 98] = [36, 39, 97, 92, 48, 48, 49, 98, 39] := by
  decide

/-- `ansiQuoted` passes a well-formed UTF-8 character through
unescaped, escaping only the non-printable byte beside it. -/
theorem ansiQuoted_utf8_passthrough :
    ansiQuoted [195, 169, 1] = [36, 39, 195, 169, 92, 48, 48, 49, 39] := by
  decide

/-- `ansiQuoted` escapes an isolated high byte, which does not start a
UTF-8 character. -/
theorem ansiQuoted_isolated_high_byte :
    ansiQuoted [97, 128, 98] = [36, 39, 97, 92, 50, 48, 48, 98, 39] := by
  decide

/-- A `\u` escape whose value is zero ends the value, as a NUL byte
does, and everything after it is dropped. -/
theorem decodeEscapes_unicode_zero :
    decodeEscapes [92, 117, 48, 48, 48, 48, 97, 98, 99] = [] := by
  have h : digitValueOf.go 16 4 [48, 48, 48, 48, 97, 98, 99] 0 = 0 := by decide
  simp [decodeEscapes, escapeByteE, digitCount, digitValueOf, hexValue, h]

/-- A `\U` escape whose value is zero also ends the value. -/
theorem decodeEscapes_unicode_zero_capital :
    decodeEscapes [92, 85, 48, 48, 48, 48, 48, 48, 48, 48, 97] = [] := by
  have h : digitValueOf.go 16 8 [48, 48, 48, 48, 48, 48, 48, 48, 97] 0 = 0 := by decide
  simp [decodeEscapes, escapeByteE, digitCount, digitValueOf, hexValue, h]

/-- A non-zero `\u` escape encodes as UTF-8 and decoding continues
after it. -/
theorem decodeEscapes_unicode_continues :
    decodeEscapes [92, 117, 48, 48, 52, 49, 97] = [65, 97] := by
  have h : digitValueOf.go 16 4 [48, 48, 52, 49, 97] 0 = 65 := by decide
  simp [decodeEscapes, escapeByteE, digitCount, digitValueOf, hexValue, utf8OfCode, h]

end BashLean.Semantics
