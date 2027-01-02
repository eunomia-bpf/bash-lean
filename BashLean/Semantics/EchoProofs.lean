import BashLean.Semantics.Echo
import BashLean.Semantics.ByteList

/-! # Proofs for the `echo` builtin

The byte-rendering laws are proved by unfolding `echoBytes` on
concrete inputs Bash 5.2 fixes, reducing the option split, and
rewriting each operand's UTF-8 bytes with
`byteArray_toList_eq_data_toList`. The syscall boundary is pinned
at the same shape as `runPwd` and `runCd`: a complete write
reports `0` and returns the world the write produced, a failed or
partial write reports `1` without touching the world, empty
output makes no syscall at all, and a blocked or unsupported
write fails closed. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- `echo` with no operands prints a single newline. -/
theorem echoBytes_nil : echoBytes [] = [10] := by
  have hsplit : echoSplit ([] : List String) = ({}, []) := rfl
  unfold echoBytes
  rw [hsplit]
  rfl

/-- `echo` joins operands with single spaces and terminates the
line with a newline. -/
theorem echoBytes_join :
    echoBytes ["a", "b c", ""] = [97, 32, 98, 32, 99, 32, 10] := by
  have hsplit : echoSplit ["a", "b c", ""] = ({}, ["a", "b c", ""]) := by
    simp [echoSplit, echoIsOption]
  unfold echoBytes
  rw [hsplit]
  show echoJoin (List.map (fun s => s.toUTF8.toList) ["a", "b c", ""]) ++ [10] = _
  simp only [List.map_cons, List.map_nil]
  have h0 : ("a".toUTF8.toList : List UInt8) = [97] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  have h1 : ("b c".toUTF8.toList : List UInt8) = [98, 32, 99] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  have h2 : ((String.ofList []).toUTF8.toList : List UInt8) = [] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0, h1, h2]
  rfl

/-- `-n` suppresses the newline: `echo -n a` prints just `a`. -/
theorem echoBytes_noNewline :
    echoBytes ["-n", "a"] = [97] := by
  have hsplit : echoSplit ["-n", "a"] = ({ noNewline := true, interpret := false }, ["a"]) := by
    simp [echoSplit, echoIsOption, echoApplyOpts]
  unfold echoBytes
  rw [hsplit]
  simp [echoRender, echoJoin]
  have h1 : ("a".toByteArray.toList : List UInt8) = [97] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h1]

/-- A `--` is an operand, not a terminator: the first non-option
argument ends option parsing. -/
theorem echoBytes_dashDash :
    echoBytes ["--", "-n"] = [45, 45, 32, 45, 110, 10] := by
  have hsplit : echoSplit ["--", "-n"] = ({}, ["--", "-n"]) := by
    simp [echoSplit, echoIsOption]
  unfold echoBytes
  rw [hsplit]
  show echoJoin (List.map (fun s => s.toUTF8.toList) ["--", "-n"]) ++ [10] = _
  simp only [List.map_cons, List.map_nil]
  have h0 : ("--".toUTF8.toList : List UInt8) = [45, 45] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  have h1 : ("-n".toUTF8.toList : List UInt8) = [45, 110] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0, h1]
  rfl

/-- A `-` alone is an operand too. -/
theorem echoBytes_dash : echoBytes ["-"] = [45, 10] := by
  have hsplit : echoSplit ["-"] = ({}, ["-"]) := by
    simp [echoSplit, echoIsOption]
  unfold echoBytes
  rw [hsplit]
  show echoJoin (List.map (fun s => s.toUTF8.toList) ["-"]) ++ [10] = _
  simp only [List.map_cons, List.map_nil]
  have h0 : ("-".toUTF8.toList : List UInt8) = [45] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0]
  rfl

/-- A non-option first argument stops option parsing: a later `-n`
prints verbatim. -/
theorem echoBytes_lateOption :
    echoBytes ["a", "-n", "b"] = [97, 32, 45, 110, 32, 98, 10] := by
  have hsplit : echoSplit ["a", "-n", "b"] = ({}, ["a", "-n", "b"]) := by
    simp [echoSplit, echoIsOption]
  unfold echoBytes
  rw [hsplit]
  show echoJoin (List.map (fun s => s.toUTF8.toList) ["a", "-n", "b"]) ++ [10] = _
  simp only [List.map_cons, List.map_nil]
  have h0 : ("a".toUTF8.toList : List UInt8) = [97] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  have h1 : ("-n".toUTF8.toList : List UInt8) = [45, 110] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  have h2 : ("b".toUTF8.toList : List UInt8) = [98] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0, h1, h2]
  rfl

/-- A cluster with a foreign letter is an operand. -/
theorem echoBytes_badCluster :
    echoBytes ["-x", "hi"] = [45, 120, 32, 104, 105, 10] := by
  have hsplit : echoSplit ["-x", "hi"] = ({}, ["-x", "hi"]) := by
    simp [echoSplit, echoIsOption]
  unfold echoBytes
  rw [hsplit]
  show echoJoin (List.map (fun s => s.toUTF8.toList) ["-x", "hi"]) ++ [10] = _
  simp only [List.map_cons, List.map_nil]
  have h0 : ("-x".toUTF8.toList : List UInt8) = [45, 120] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  have h1 : ("hi".toUTF8.toList : List UInt8) = [104, 105] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0, h1]
  rfl

/-- Under `-e` the named escapes decode and `\\` yields one
backslash. -/
theorem echoBytes_namedEscapes :
    echoBytes ["-e", "a\\tb\\n\\\\"] = [97, 9, 98, 10, 92, 10] := by
  have hsplit : echoSplit ["-e", "a\\tb\\n\\\\"] =
      ({ noNewline := false, interpret := true }, ["a\\tb\\n\\\\"]) := by
    simp [echoSplit, echoIsOption, echoApplyOpts]
  unfold echoBytes
  rw [hsplit]
  simp only
  have h0 : ("a\\tb\\n\\\\".toUTF8.toList : List UInt8) = [97, 92, 116, 98, 92, 110, 92, 92] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0]
  rfl

/-- `\E` and `\e` both emit the escape byte. -/
theorem echoBytes_escapeByte :
    echoBytes ["-e", "\\E\\e"] = [27, 27, 10] := by
  have hsplit : echoSplit ["-e", "\\E\\e"] =
      ({ noNewline := false, interpret := true }, ["\\E\\e"]) := by
    simp [echoSplit, echoIsOption, echoApplyOpts]
  unfold echoBytes
  rw [hsplit]
  simp only
  have h0 : ("\\E\\e".toUTF8.toList : List UInt8) = [92, 69, 92, 101] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0]
  rfl

/-- `\c` stops all output, including later operands and the
newline. -/
theorem echoBytes_cStop :
    echoBytes ["-e", "a\\cb", "later"] = [97] := by
  have hsplit : echoSplit ["-e", "a\\cb", "later"] =
      ({ noNewline := false, interpret := true }, ["a\\cb", "later"]) := by
    simp [echoSplit, echoIsOption, echoApplyOpts]
  unfold echoBytes
  rw [hsplit]
  simp only
  have h0 : ("a\\cb".toUTF8.toList : List UInt8) = [97, 92, 99, 98] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0]
  rfl

/-- An escape that would produce a surrogate becomes the Unicode
replacement character. -/
theorem echoBytes_surrogate :
    echoBytes ["-ne", "\\uD800"] = [239, 191, 189] := by
  have hsplit : echoSplit ["-ne", "\\uD800"] =
      ({ noNewline := true, interpret := true }, ["\\uD800"]) := by
    simp [echoSplit, echoIsOption, echoApplyOpts]
  unfold echoBytes
  rw [hsplit]
  simp only
  have h0 : ("\\uD800".toUTF8.toList : List UInt8) = [92, 117, 68, 56, 48, 48] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0]
  rfl

/-- `\x` with no hexadecimal digit stays literal. -/
theorem echoBytes_bareHex :
    echoBytes ["-ne", "\\x"] = [92, 120] := by
  have hsplit : echoSplit ["-ne", "\\x"] =
      ({ noNewline := true, interpret := true }, ["\\x"]) := by
    simp [echoSplit, echoIsOption, echoApplyOpts]
  unfold echoBytes
  rw [hsplit]
  simp only
  have h0 : ("\\x".toUTF8.toList : List UInt8) = [92, 120] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0]
  rfl

/-- An octal escape above `255` keeps its low byte: `\0400` is a
NUL, and the leading `0` opens the escape. -/
theorem echoBytes_octalWrap :
    echoBytes ["-ne", "\\0400"] = [0] := by
  have hsplit : echoSplit ["-ne", "\\0400"] =
      ({ noNewline := true, interpret := true }, ["\\0400"]) := by
    simp [echoSplit, echoIsOption, echoApplyOpts]
  unfold echoBytes
  rw [hsplit]
  simp only
  have h0 : ("\\0400".toUTF8.toList : List UInt8) = [92, 48, 52, 48, 48] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0]
  rfl

/-- A `\U` code point above the Unicode range becomes the
replacement character. -/
theorem echoBytes_outOfRange :
    echoBytes ["-ne", "\\U00110000"] = [239, 191, 189] := by
  have hsplit : echoSplit ["-ne", "\\U00110000"] =
      ({ noNewline := true, interpret := true }, ["\\U00110000"]) := by
    simp [echoSplit, echoIsOption, echoApplyOpts]
  unfold echoBytes
  rw [hsplit]
  simp only
  have h0 : ("\\U00110000".toUTF8.toList : List UInt8) = [92, 85, 48, 48, 49, 49, 48, 48, 48, 48] := by
    rw [byteArray_toList_eq_data_toList]; rfl
  rw [h0]
  rfl

/-- A complete write reports `0` and returns the world the write
produced. -/
theorem runEcho_ok {w : World} {args : List String} {bytes : List UInt8}
    {w' : World} (hbytes : echoBytes args = bytes) (hne : bytes ≠ [])
    (h : w.syscall (.write 1 bytes) = (.ok (.okNat bytes.length), w')) :
    runEcho w args = some (0, w') := by
  simp [runEcho, hbytes, hne, h]

/-- A write that accepts fewer bytes than asked reports `1` and
leaves the world unchanged. -/
theorem runEcho_partial {w : World} {args : List String} {bytes : List UInt8}
    {w' : World} (hbytes : echoBytes args = bytes) (hne : bytes ≠ [])
    (h : w.syscall (.write 1 bytes) = (.ok (.okNat (bytes.length - 1)), w')) :
    runEcho w args = some (1, w) := by
  have hlt : bytes.length - 1 ≠ bytes.length := by
    cases bytes with
    | nil => exact absurd rfl hne
    | cons b bs => simp
  simp [runEcho, hbytes, hne, h, hlt]

/-- A failed write reports `1` and leaves the world unchanged. -/
theorem runEcho_error {w : World} {args : List String} {bytes : List UInt8}
    {e : Errno} (hbytes : echoBytes args = bytes) (hne : bytes ≠ [])
    (h : w.syscall (.write 1 bytes) = (.error e, w)) :
    runEcho w args = some (1, w) := by
  simp [runEcho, hbytes, hne, h]

/-- Empty output makes no syscall and reports `0`, even when
descriptor `1` is closed. -/
theorem runEcho_empty (w : World) (args : List String)
    (hbytes : echoBytes args = []) :
    runEcho w args = some (0, w) := by
  simp [runEcho, hbytes]

/-- A blocked write fails closed instead of reporting a status. -/
theorem runEcho_blocked {w : World} {args : List String} {bytes : List UInt8}
    {w' : World} (hbytes : echoBytes args = bytes) (hne : bytes ≠ [])
    (h : w.syscall (.write 1 bytes) = (.blocked, w')) :
    runEcho w args = none := by
  simp [runEcho, hbytes, hne, h]

/-- An unsupported write fails closed instead of reporting a
status. -/
theorem runEcho_unsupported {w : World} {args : List String}
    {bytes : List UInt8} {why : String} {w' : World}
    (hbytes : echoBytes args = bytes) (hne : bytes ≠ [])
    (h : w.syscall (.write 1 bytes) = (.unsupported why, w')) :
    runEcho w args = none := by
  simp [runEcho, hbytes, hne, h]

end BashLean.Semantics
