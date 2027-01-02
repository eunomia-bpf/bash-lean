import BashLean.Semantics.StaticWord

/-!
# Proofs for the parameter transforms

Characterising theorems for `${NAME@E}` and the re-quoting transforms
`${NAME@Q}`, `${NAME@K}`, `${NAME@k}` and `${NAME@A}`, plus the
decode and quoting primitives they reuse. The case transforms keep
their proofs in `BashLean.Semantics.CaseConversionProofs`.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Decoding a string's UTF-8 bytes returns the string. -/
theorem fromUTF8?_toUTF8' (n : String) : String.fromUTF8? n.toUTF8 = some n := by
  unfold String.fromUTF8?
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  apply congrArg some
  exact (String.append_left_inj n).mp rfl

theorem fromUTF8?_toByteArray' (n : String) :
    String.fromUTF8? n.toByteArray = some n :=
  fromUTF8?_toUTF8' n

/-- `\n` decodes to a newline. -/
theorem decodeEscape_newline : decodeEscape [92, 110] = [10] := rfl

/-- `\t` decodes to a tab. -/
theorem decodeEscape_tab : decodeEscape [92, 116] = [9] := rfl

/-- `\e` decodes to the escape byte. -/
theorem decodeEscape_escape : decodeEscape [92, 101] = [27] := rfl

/-- `\cX` decodes to `X` masked to control range. -/
theorem decodeEscape_control (c : UInt8) (h : c ≠ 63) :
    decodeEscape [92, 99, c] = [(c.toNat % 32).toUInt8] := by
  simp [decodeEscape, decodeEscapeFuel, escapeAfter, h]

/-- `\c?` decodes to the delete byte. -/
theorem decodeEscape_control_question : decodeEscape [92, 99, 63] = [127] := rfl

/-- `\x41` decodes to `A`. -/
theorem decodeEscape_hex : decodeEscape [92, 120, 52, 49] = [65] := rfl

/-- `\x4` decodes one hex digit. -/
theorem decodeEscape_hex_short : decodeEscape [92, 120, 52] = [4] := rfl

/-- `\x` with no digit stays literal. -/
theorem decodeEscape_hex_nodigit : decodeEscape [92, 120] = [92, 120] := rfl

/-- `\777` decodes three octal digits. -/
theorem decodeEscape_octal : decodeEscape [92, 55, 55, 55] = [255] := rfl

/-- `\77` decodes two octal digits. -/
theorem decodeEscape_octal_short : decodeEscape [92, 55, 55] = [63] := rfl

/-- `\0` decodes to NUL and ends the result. -/
theorem decodeEscape_nul_ends : decodeEscape [92, 48, 97] = [] := rfl

/-- `\x00` decodes to NUL and ends the result. -/
theorem decodeEscape_hex_nul_ends : decodeEscape [92, 120, 48, 48, 97] = [] := rfl

/-- `\u0041` decodes to `A`. -/
theorem decodeEscape_unicode : decodeEscape [92, 117, 48, 48, 52, 49] = [65] := rfl

/-- `\u00e9` decodes to the two-byte UTF-8 form of `é`. -/
theorem decodeEscape_unicode_two : decodeEscape [92, 117, 48, 48, 101, 57]
    = [195, 169] := rfl

/-- `\U0001F600` decodes to the four-byte UTF-8 form. -/
theorem decodeEscape_unicode_four :
    decodeEscape [92, 85, 48, 48, 48, 49, 70, 54, 48, 48] = [240, 159, 152, 128] := rfl

/-- An unknown escape keeps the backslash and the letter. -/
theorem decodeEscape_unknown : decodeEscape [92, 113] = [92, 113] := rfl

/-- A lone trailing backslash stays literal. -/
theorem decodeEscape_trailing_backslash : decodeEscape [92] = [92] := rfl

/-- A backslash before a non-escape byte stays literal. -/
theorem decodeEscape_non_escape : decodeEscape [92, 122] = [92, 122] := rfl

/-- Plain bytes pass through unchanged. -/
theorem decodeEscape_plain : decodeEscape [97, 98, 99] = [97, 98, 99] := rfl

/-- A decoded escape followed by plain bytes. -/
theorem decodeEscape_mixed : decodeEscape [97, 92, 110, 98] = [97, 10, 98] := rfl

/-- `${NAME@E}` decodes ANSI-C escapes in the value. -/
theorem expandTransform_escaped {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .escaped =
      some (decodeEscape v.toUTF8.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray', h]

/-- `${NAME@E}` on an unset variable is empty. -/
theorem expandTransform_escaped_unset {env : Env} {n : String}
    (h : Env.lookup env n = none) :
    expandTransform env (.variable n.toUTF8 none) .escaped = some [] := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray', h]

/-- `@Q`, `@K` and `@k` all re-quote the value's bytes. -/
theorem expandTransform_quoting {env : Env} {n v : String} {t : Transform}
    (h : Env.lookup env n = some v)
    (ht : t = .quoted ∨ t = .quotedPairs ∨ t = .splitPairs) :
    expandTransform env (.variable n.toUTF8 none) t =
      some (quoteBytes v.toUTF8.toList) := by
  rcases ht with rfl | rfl | rfl <;>
    simp [expandTransform, varName?, fromUTF8?_toByteArray', h]

/-- `@A` prefixes the re-quoting with `NAME=`. -/
theorem expandTransform_assignment {env : Env} {n v : String}
    (h : Env.lookup env n = some v) :
    expandTransform env (.variable n.toUTF8 none) .assignment =
      some (n.toUTF8.toList ++ 61 :: quoteBytes v.toUTF8.toList) := by
  simp [expandTransform, varName?, fromUTF8?_toByteArray', h]

/-- `@Q`, `@K`, `@k` and `@A` on an unset variable are empty. -/
theorem expandTransform_quoting_unset {env : Env} {n : String} {t : Transform}
    (h : Env.lookup env n = none)
    (ht : t = .quoted ∨ t = .quotedPairs ∨ t = .splitPairs ∨ t = .assignment) :
    expandTransform env (.variable n.toUTF8 none) t = some [] := by
  rcases ht with rfl | rfl | rfl | rfl <;>
    simp [expandTransform, varName?, fromUTF8?_toByteArray', h]

/-- A printable ASCII value quotes in single quotes. -/
theorem quoteBytes_printable : quoteBytes [104, 105] = [39, 104, 105, 39] := rfl

/-- An embedded quote closes, escapes and reopens. -/
theorem quoteBytes_embedded_quote :
    quoteBytes [97, 39, 98] = [39, 97, 39, 92, 39, 39, 98, 39] := rfl

/-- A value that is exactly one single quote quotes as `\'`. -/
theorem quoteBytes_single_quote : quoteBytes [39] = [92, 39] := rfl

/-- A non-printable byte switches to `$'…'` with a named escape. -/
theorem quoteBytes_tab : quoteBytes [97, 9, 98] = [36, 39, 97, 92, 116, 98, 39] := rfl

/-- A non-printable byte without a named escape uses octal. -/
theorem quoteBytes_octal : quoteBytes [97, 1, 98] = [36, 39, 97, 92, 48, 48, 49, 98, 39] := rfl

/-- A valid printable UTF-8 value quotes in single quotes. -/
theorem quoteBytes_utf8 : quoteBytes [104, 195, 169, 108, 108, 111] =
    [39, 104, 195, 169, 108, 108, 111, 39] := rfl

/-- A C1 control in UTF-8 switches to `$'…'`. -/
theorem quoteBytes_c1 : quoteBytes [194, 128] =
    [36, 39, 92, 51, 48, 50, 92, 50, 48, 48, 39] := rfl

/-- An invalid UTF-8 byte switches to `$'…'`. -/
theorem quoteBytes_invalid : quoteBytes [97, 128, 98] = [36, 39, 97, 92, 50, 48, 48, 98, 39] := rfl

/-- An empty value quotes as `''`. -/
theorem quoteBytes_empty : quoteBytes [] = [39, 39] := rfl

end BashLean.Semantics
