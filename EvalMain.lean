import BashLean.Semantics.ControlFlow
import BashLean.Parser.Parser

/-! # `bashlean-eval` entry point

Runs a parsed script through `BashLean.Semantics.evalScript` from
the default shell state (`({}, [], [])`, the same initial state the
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
`--extglob`, `--locale C|UTF-8`) match `bashlean-parse`. -/

open BashLean.Semantics BashLean.Parser BashLean.Syntax BashLean.OS

namespace BashLean.EvalMain

/-- Evaluator fuel used when `--fuel` is not given. -/
def defaultFuel : Nat := 1024

/-- Run one byte string through the parser and the evaluator,
printing the outcome. -/
def report (ctx : ParseCtx) (fuel : Nat) (bytes : ByteArray) : IO UInt32 := do
  match parseScript ctx bytes with
  | .failed d =>
    IO.println s!"error\t{d.offset}\t{d.message}"
    return if d.kind == .unsupported then 3 else 2
  | .parsed script _ =>
    match evalScript fuel ({}, [], []) script with
    | some (flow, _) =>
      IO.println s!"status\t{flowStatus flow}"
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

/-- Consume parse and fuel options; return the remaining operands. -/
def options (ctx : ParseCtx) (fuel : Nat) : List String → ParseCtx × Nat × List String
  | "--posix" :: rest => options { ctx with posix := true } fuel rest
  | "--extglob" :: rest => options { ctx with extglob := true } fuel rest
  | "--locale" :: name :: rest =>
      match localeKind? name with
      | some locale => options { ctx with locale } fuel rest
      | none => (ctx, fuel, "--locale" :: name :: rest)
  | "--fuel" :: n :: rest =>
      match n.toNat? with
      | some fuel => options ctx fuel rest
      | none => (ctx, fuel, "--fuel" :: n :: rest)
  | rest => (ctx, fuel, rest)

end BashLean.EvalMain

def main (args : List String) : IO UInt32 := do
  let (ctx, fuel, operands) := BashLean.EvalMain.options {} BashLean.EvalMain.defaultFuel args
  let input ← IO.getStdin
  match operands with
  | [] | ["-"] => BashLean.EvalMain.report ctx fuel (← BashLean.EvalMain.readBytes input none)
  | ["-c", src] => BashLean.EvalMain.report ctx fuel src.toUTF8
  | [file] | ["--", file] => BashLean.EvalMain.report ctx fuel (← IO.FS.readBinFile file)
  | _ =>
    IO.eprintln "usage: bashlean-eval [--posix] [--extglob] [--locale C|UTF-8] [--fuel N] [FILE | -c SOURCE]"
    return 1
