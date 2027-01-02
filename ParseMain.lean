import BashLean.Parser.Parser

open BashLean.Parser

private def report (ctx : ParseCtx) (bytes : ByteArray) : IO UInt32 := do
  match parseScript ctx bytes with
  | .parsed script _ =>
    IO.println s!"parsed\t{script.source.size}\t{script.body.commands.length}"
    return 0
  | .failed d =>
    let kind := if d.kind == .unsupported then "unsupported" else "error"
    IO.println s!"{kind}\t{d.offset}\t{d.message}"
    return if d.kind == .unsupported then 3 else 2

private def readBytes (input : IO.FS.Stream) (size : Option Nat) : IO ByteArray := do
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

private def options (ctx : ParseCtx) : List String → ParseCtx × List String
  | "--posix" :: rest => options { ctx with posix := true } rest
  | "--extglob" :: rest => options { ctx with extglob := true } rest
  | "--locale" :: name :: rest =>
      match ansiCLocaleOfName name with
      | some loc => options { ctx with ansiLocale := loc } rest
      | none => (ctx, "--locale" :: name :: rest)
  | rest => (ctx, rest)

def main (args : List String) : IO UInt32 := do
  let input ← IO.getStdin
  let (ctx, operands) := options {} args
  match operands with
  | ["--batch"] =>
    repeat
      let header ← input.getLine
      if header.isEmpty then break
      unless header.endsWith "\n" do throw (IO.userError "truncated frame header")
      let some size := (header.dropEnd 1).toString.toNat? | throw (IO.userError "invalid frame size")
      discard <| report ctx (← readBytes input (some size))
    return 0
  | [] | ["-"] => report ctx (← readBytes input none)
  | ["-c", src] => report ctx src.toUTF8
  | [file] | ["--", file] => report ctx (← IO.FS.readBinFile file)
  | _ =>
    IO.eprintln "usage: bashlean-parse [--posix] [--extglob] [--locale NAME] [FILE | -c SOURCE | --batch]"
    return 1
