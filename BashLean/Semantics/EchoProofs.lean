import BashLean.Semantics.Echo
import BashLean.Semantics.Redirection

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- Option parsing: a leading cluster of `n`/`e`/`E` is an option,
and the last of `e`/`E` wins. -/
theorem parseEchoArgs_e_then_E :
    parseEchoArgs ["-e", "-E", "hi"] = ({ noNewline := false, escapes := false }, ["hi"]) := by
  decide

theorem parseEchoArgs_E_then_e :
    parseEchoArgs ["-E", "-e", "hi"] = ({ noNewline := false, escapes := true }, ["hi"]) := by
  decide

theorem parseEchoArgs_cluster :
    parseEchoArgs ["-en", "hi"] = ({ noNewline := true, escapes := true }, ["hi"]) := by
  decide

theorem parseEchoArgs_first_nonoption_stops :
    parseEchoArgs ["hi", "-n"] = ({}, ["hi", "-n"]) := by
  decide

/-- `--` is an operand, not an option terminator, so it ends option
parsing as the first non-option argument. -/
theorem parseEchoArgs_double_dash_is_operand :
    parseEchoArgs ["--", "-n"] = ({}, ["--", "-n"]) := by
  decide

/-- A cluster with a foreign letter is an operand. -/
theorem parseEchoArgs_foreign_letter_is_operand :
    parseEchoArgs ["-x", "hi"] = ({}, ["-x", "hi"]) := by
  decide

/-- No arguments render as a bare newline. -/
theorem renderEcho_nil :
    renderEcho {} [] = [10] := by decide

theorem renderEcho_nil_noNewline :
    renderEcho { noNewline := true } [] = [] := by decide

/-- Operands join with single spaces and a terminating newline. -/
theorem renderEcho_join :
    renderEcho {} ["a", "b"] = [97, 32, 98, 10] := by decide +kernel

/-- `-n` suppresses the newline. -/
theorem renderEcho_noNewline :
    renderEcho { noNewline := true } ["a", "b"] = [97, 32, 98] := by decide +kernel

/-- Under `-e`, the named escapes render as single bytes. -/
theorem renderEcho_escape_tab :
    renderEcho { escapes := true } ["a\\tb"] = [97, 9, 98, 10] := by decide

/-- Under `-e`, `\c` stops all output: later operands and the
newline are dropped. -/
theorem renderEcho_escape_stop :
    renderEcho { escapes := true } ["a\\cb", "later"] = [97] := by decide

/-- Under `-e`, `\0` followed by three octal digits wraps modulo 256. -/
theorem renderEcho_octal_wrap :
    renderEcho { escapes := true } ["\\0400"] = [0, 10] := by decide

/-- Under `-e`, `\x` takes one or two hex digits. -/
theorem renderEcho_hex_two :
    renderEcho { escapes := true } ["\\x41"] = [65, 10] := by decide

theorem renderEcho_hex_one :
    renderEcho { escapes := true } ["\\x4"] = [4, 10] := by decide

/-- Under `-e`, `\u` and `\U` emit UTF-8 bytes. -/
theorem renderEcho_unicode :
    renderEcho { escapes := true } ["\\u0041"] = [65, 10] := by decide

/-- Under `-e`, a `\u` value above `U+10FFFF` emits the replacement
character. -/
theorem renderEcho_unicode_replacement :
    renderEcho { escapes := true } ["\\uD800"] = [237, 160, 128, 10] := by decide

/-- With escapes off, backslashes stay literal. -/
theorem renderEcho_no_escape_literal :
    renderEcho {} ["a\\tb"] = [97, 92, 116, 98, 10] := by decide +kernel

/-- Empty output skips the syscall entirely: the world is returned
unchanged with status `0`, whatever the world is. -/
theorem runEcho_empty {w : World} :
    runEcho w ["-n"] = (0, w) := by
  have hp : parseEchoArgs ["-n"] = ({ noNewline := true }, []) := by decide
  have hb : renderEcho { noNewline := true } ([] : List String) = [] := rfl
  simp [runEcho, hp, hb]

/-- A write accepting every byte reports `0` and returns the world
the write produced. -/
theorem runEcho_full_write {w w' : World}
    (h : w.syscall (.write 1 [104, 105, 10]) = (.ok (.okNat 3), w')) :
    runEcho w ["hi"] = (0, w') := by
  have hp : parseEchoArgs ["hi"] = ({}, ["hi"]) := by decide
  have hb : renderEcho {} ["hi"] = [104, 105, 10] := by decide +kernel
  simp [runEcho, hp, hb, h]

/-- A write accepting fewer bytes than rendered reports `1`, not
success. -/
theorem runEcho_short_write {w w' : World} {n : Nat} (hn : n ≠ 3)
    (h : w.syscall (.write 1 [104, 105, 10]) = (.ok (.okNat n), w')) :
    runEcho w ["hi"] = (1, w') := by
  have hp : parseEchoArgs ["hi"] = ({}, ["hi"]) := by decide
  have hb : renderEcho {} ["hi"] = [104, 105, 10] := by decide +kernel
  simp [runEcho, hp, hb, h, hn]

/-- A write failure reports `1` and returns the world the write
produced. -/
theorem runEcho_write_error {w w' : World} {e : Errno}
    (h : w.syscall (.write 1 [104, 105, 10]) = (.error e, w')) :
    runEcho w ["hi"] = (1, w') := by
  have hp : parseEchoArgs ["hi"] = ({}, ["hi"]) := by decide
  have hb : renderEcho {} ["hi"] = [104, 105, 10] := by decide +kernel
  simp [runEcho, hp, hb, h]

/-- An unsupported write reports `1`. -/
theorem runEcho_write_unsupported {w w' : World} {why : String}
    (h : w.syscall (.write 1 [104, 105, 10]) = (.unsupported why, w')) :
    runEcho w ["hi"] = (1, w') := by
  have hp : parseEchoArgs ["hi"] = ({}, ["hi"]) := by decide
  have hb : renderEcho {} ["hi"] = [104, 105, 10] := by decide +kernel
  simp [runEcho, hp, hb, h]

end BashLean.Semantics
