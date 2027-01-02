import BashLean.Semantics.ControlFlow
import BashLean.Parser.Parser

/-! # `bashlean-eval` entry point

Runs a parsed script through `BashLean.Semantics.evalScript` from
the default shell state (`({}, [])`, the same initial state the
evaluator tests use) and reports the outcome on stdout:

* `status\t<N>` — the exit status Bash 5.2 would report;
* `unsupported` — the script parsed but uses a construct the
  evaluator fails closed on (`evalScript` returned `none`);
* `error\t<offset>\t<message>` — the script did not parse.

The process exit code is the reported status for a successful
evaluation (so scripts whose modelled fragment decides the status
compose in a shell), `3` for an unsupported construct and `2` for a
parse error. `--fuel <n>` sets the evaluator fuel (default `1024`);
`-c <source>` evaluates a string, a file operand reads a script
file, and no operand reads stdin. Parse options (`--posix`,
`--extglob`, `--locale C|UTF-8`) match `bashlean-parse`.

With `--inspect`, a successful evaluation additionally prints, after
the `status` line, the final shell environment (`env\t<name>\t<value>`
per variable, in `Env` order) and the filesystem entries below the
root, sorted bytewise by path: `dir\t<path>` for directories,
`symlink\t<path>\t<target>` for symlinks, and
`file\t<path>\t<bytes>` for regular files. Values, file bytes, paths
and symlink targets are rendered with `escapeBytes`: a backslash
becomes `\\`, a tab `\t` and a newline `\n`, and any other byte
outside printable ASCII becomes `\xNN`, so no field can emit a raw
tab, newline or backslash. Unsupported
and parse-error runs print no state. Without `--inspect` the output
is exactly the single `status` line, as before. -/

open BashLean.Semantics BashLean.Parser BashLean.Syntax BashLean.OS BashLean.PosixFS

namespace BashLean.EvalMain

/-- Evaluator fuel used when `--fuel` is not given. -/
def defaultFuel : Nat := 1024

/-- Two-digit lowercase hexadecimal rendering of a byte. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

/-- Two-digit lowercase hexadecimal rendering of a byte. -/
def hexByte (b : UInt8) : String :=
  String.ofList [hexDigit (b / 16).toNat, hexDigit (b % 16).toNat]

/-- Render a byte string as printable text: printable ASCII except
backslash passes through; a backslash becomes `\\`, a tab `\t` and
a newline `\n`; every other byte becomes `\xNN`. The rendering is
injective and emits no raw tab, newline or backslash, so a field
can never forge a delimiter or a line break. -/
def escapeBytes (bs : List UInt8) : String :=
  bs.foldl (fun acc b =>
    if b == 92 then acc ++ "\\\\"
    else if b >= 32 && b < 127 then acc ++ String.ofList [Char.ofNat b.toNat]
    else if b == 9 then acc ++ "\\t"
    else if b == 10 then acc ++ "\\n"
    else acc ++ "\\x" ++ hexByte b) ""

/-- Render a string's UTF-8 bytes with `escapeBytes`. -/
def escapeString (s : String) : String := escapeBytes s.toUTF8.toList

/-- One inspection line per filesystem entry below the root of `fs`,
sorted bytewise by path. The walk is fuel-bounded by the inode
table size, which bounds the number of entries reachable from the
root. -/
partial def inspectFs (fs : FSState) (fuel : Nat) (path : String) (ino : InodeId) :
    List String :=
  match fuel, fs.inodes.get ino with
  | 0, _ => []
  | _, none => []
  | fuel + 1, some node =>
    match node.data with
    | .file bytes => [s!"file\t{escapeString path}\t{escapeBytes bytes}"]
    | .symlink target => [s!"symlink\t{escapeString path}\t{escapeString target}"]
    | .dir _ entries =>
      let childEntries := entries.mergeSort fun a b => a.1 ≤ b.1
      let children := childEntries.flatMap fun (name, child) =>
        inspectFs fs fuel (path ++ "/" ++ name) child
      if path == "" then children else s!"dir\t{escapeString path}" :: children

/-- Inspection lines for the whole filesystem below the root. -/
def inspectFsLines (fs : FSState) : List String :=
  inspectFs fs (fs.inodes.length + 1) "" 0

/-- Environment inspection lines: `env\t<name>\t<value>` per entry,
in `Env` order, with values rendered by `escapeBytes`. -/
def inspectEnvLines (env : Env) : List String :=
  env.map fun (name, value) => s!"env\t{name}\t{escapeString value}"

/-- Run one byte string through the parser and the evaluator,
printing the outcome. When `inspect` is set, a successful run also
prints the final environment and filesystem entries. -/
def report (ctx : ParseCtx) (fuel : Nat) (bytes : ByteArray)
    (inspect : Bool := false) : IO UInt32 := do
  match parseScript ctx bytes with
  | .failed d =>
    IO.println s!"error\t{d.offset}\t{d.message}"
    return if d.kind == .unsupported then 3 else 2
  | .parsed script _ =>
    match evalScript fuel ({}, []) script with
    | some (flow, (w, env)) =>
      IO.println s!"status\t{flowStatus flow}"
      if inspect then
        for line in inspectEnvLines env do
          IO.println line
        for line in inspectFsLines w.fs do
          IO.println line
      return (flowStatus flow).toNat.toUInt32
    | none =>
      IO.println "unsupported"
      return 3

/-- Read all of `input`, capped at `size` bytes when given. -/
def readBytes (input : IO.FS.Stream) (size : Option Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  repeat
    let n := (size.map (· - bytes.size)).getD 65536
    if n == 0 then break
    let part ← input.read (min 65536 n).toUSize
    if part.size == 0 then
      if size.isSome then throw (IO.userError "truncated input frame")
      break
    bytes := bytes ++ part
  return bytes

/-- Consume parse, fuel and inspection options; return the remaining
operands. -/
def options (ctx : ParseCtx) (fuel : Nat) (inspect : Bool) :
    List String → ParseCtx × Nat × Bool × List String
  | "--posix" :: rest => options { ctx with posix := true } fuel inspect rest
  | "--extglob" :: rest => options { ctx with extglob := true } fuel inspect rest
  | "--inspect" :: rest => options ctx fuel true rest
  | "--locale" :: name :: rest =>
      match localeKind? name with
      | some locale => options { ctx with locale } fuel inspect rest
      | none => (ctx, fuel, inspect, "--locale" :: name :: rest)
  | "--fuel" :: n :: rest =>
      match n.toNat? with
      | some fuel => options ctx fuel inspect rest
      | none => (ctx, fuel, inspect, "--fuel" :: n :: rest)
  | rest => (ctx, fuel, inspect, rest)

end BashLean.EvalMain

def main (args : List String) : IO UInt32 := do
  let (ctx, fuel, inspect, operands) :=
    BashLean.EvalMain.options {} BashLean.EvalMain.defaultFuel false args
  let input ← IO.getStdin
  match operands with
  | [] | ["-"] => BashLean.EvalMain.report ctx fuel (← BashLean.EvalMain.readBytes input none) inspect
  | ["-c", src] => BashLean.EvalMain.report ctx fuel src.toUTF8 inspect
  | [file] | ["--", file] => BashLean.EvalMain.report ctx fuel (← IO.FS.readBinFile file) inspect
  | _ =>
    IO.eprintln "usage: bashlean-eval [--posix] [--extglob] [--locale C|UTF-8] [--fuel N] [--inspect] [FILE | -c SOURCE]"
    return 1
