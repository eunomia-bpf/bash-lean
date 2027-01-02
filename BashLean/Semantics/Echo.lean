import BashLean.Semantics.Redirection

/-! # The `echo` builtin

`echo` prints its operands to descriptor `1` through the same OS
write path every other output uses, so a redirection such as
`echo hi > file` captures its output. Only the forms whose Bash 5.2
meaning is determined by the expanded operands are modelled; the
`xpg_echo` shopt and locale-dependent `\0` handling are not tracked,
so no environment lookup is involved.

Options are the leading arguments that are a `-` followed by one or
more of `n`, `e` and `E`; the first argument that is not such a
cluster — including `--` and a bare `-` — is the first operand.
`n` suppresses the terminating newline, and the last of `e` / `E`
decides whether backslash escapes are interpreted. Under `-e`,
`\c` stops all output at once, including later operands and the
newline; the other escapes follow `decodeEscapes` except that a
zero byte is ordinary output and an escape that would produce a
surrogate or an out-of-range code point becomes the Unicode
replacement character, as in Bash 5.2. Without `-e`, operands print
verbatim. Empty output writes nothing and reports `0`; a write that
does not complete in full reports `1`, as in Bash 5.2, and a
redirection that installed a closed descriptor still reports `0`
when there is nothing to write. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- The state `echo` options select: whether the newline is
suppressed and whether escapes are interpreted. -/
structure EchoOpts where
  noNewline : Bool := false
  interpret : Bool := false
deriving DecidableEq, Repr

/-- Is `s` a leading option cluster: a `-` followed by one or more
of `n`, `e` and `E`? -/
def echoIsOption (s : String) : Bool :=
  match s.toList with
  | '-' :: cs => !cs.isEmpty && cs.all fun c => c == 'n' || c == 'e' || c == 'E'
  | _ => false

/-- Apply one option cluster: `n` suppresses the newline, and each
`e` or `E` sets escape interpretation to its own value, so the last
of the two in the cluster wins. -/
def echoApplyOpts (opts : EchoOpts) (s : String) : EchoOpts :=
  s.toList.foldl (fun o c =>
    if c == 'n' then { o with noNewline := true }
    else if c == 'e' then { o with interpret := true }
    else if c == 'E' then { o with interpret := false }
    else o) opts

/-- Split leading option clusters from the operands. The first
non-cluster argument is an operand even when it is `--` or `-`. -/
def echoSplit : List String → EchoOpts × List String
  | [] => ({}, [])
  | a :: rest =>
    if echoIsOption a then
      let (opts, operands) := echoSplit rest
      (echoApplyOpts opts a, operands)
    else ({}, a :: rest)

/-- Is `c` a hexadecimal digit byte, and its value if so? -/
def hexDigit? (c : UInt8) : Option Nat :=
  if 48 ≤ c.toNat && c.toNat ≤ 57 then some (c.toNat - 48)
  else if 65 ≤ c.toNat && c.toNat ≤ 70 then some (c.toNat - 65 + 10)
  else if 97 ≤ c.toNat && c.toNat ≤ 102 then some (c.toNat - 97 + 10)
  else none

/-- The value of the first `limit` hexadecimal digits of `bs`,
reading most-significant first, and how many digits were consumed. -/
def hexDigits (limit : Nat) : List UInt8 → Nat × Nat
  | [] => (0, 0)
  | c :: cs =>
    match hexDigit? c with
    | none => (0, 0)
    | some d =>
      if limit ≤ 1 then (d, 1)
      else let (v, k) := hexDigits (limit - 1) cs
        (d * 16 ^ k + v, k + 1)

/-- The value of the first `limit` octal digits of `bs`, reading
most-significant first, and how many digits were consumed. -/
def octDigits (limit : Nat) : List UInt8 → Nat × Nat
  | [] => (0, 0)
  | c :: cs =>
    if c.toNat < 48 || 56 < c.toNat then (0, 0)
    else if limit ≤ 1 then (c.toNat - 48, 1)
    else let (v, k) := octDigits (limit - 1) cs
      ((c.toNat - 48) * 8 ^ k + v, k + 1)

/-- Whether `n` is a code point Bash 5.2 prints as the Unicode
replacement character: a surrogate, or above `0x10FFFF`. -/
def echoInvalidCode (n : Nat) : Bool :=
  (0xD800 ≤ n && n ≤ 0xDFFF) || 0x10FFFF < n

/-- Encode a code point as UTF-8 bytes. An invalid code point
encodes as the replacement character, as in Bash 5.2; a valid one
uses the short form, never the five- or six-byte forms of
`utf8OfCode`. -/
def echoUtf8OfCode (n : Nat) : List UInt8 :=
  if echoInvalidCode n then [239, 191, 189]
  else if n < 128 then [n.toUInt8]
  else if n < 2048 then [(192 + n / 64).toUInt8, (128 + n % 64).toUInt8]
  else if n < 65536 then
    [(224 + n / 4096).toUInt8, (128 + (n / 64) % 64).toUInt8,
     (128 + n % 64).toUInt8]
  else
    [(240 + n / 262144).toUInt8, (128 + (n / 4096) % 64).toUInt8,
     (128 + (n / 64) % 64).toUInt8, (128 + n % 64).toUInt8]

/-- Decode one escape at `c :: cs` for `echo -e`, returning the
bytes to emit and the remaining bytes. The first component is `none`
when `\c` stops all output. A bare `\x`, `\u` or `\U` with no
hexadecimal digit stays literal; `\0` takes up to three octal
digits, `\x` up to two hexadecimal digits, `\u` up to four and `\U`
up to eight, and a value above `255` keeps its low byte. Every
other byte after a backslash stays literal. -/
def echoEscape : UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 99, _ => none
  | 97, cs => some ([7], cs)
  | 98, cs => some ([8], cs)
  | 101, cs => some ([27], cs)
  | 69, cs => some ([27], cs)
  | 102, cs => some ([12], cs)
  | 110, cs => some ([10], cs)
  | 114, cs => some ([13], cs)
  | 116, cs => some ([9], cs)
  | 118, cs => some ([11], cs)
  | 92, cs => some ([92], cs)
  | 48, cs =>
      -- The leading `0` opens the escape; up to three more octal
      -- digits follow it, so `\0400` is `256`, keeping low byte `0`.
      let (v, k) := octDigits 3 cs
      some ([(v % 256).toUInt8], cs.drop k)
  | 120, cs =>
      let (v, k) := hexDigits 2 cs
      if k == 0 then some ([92, 120], cs)
      else some ([(v % 256).toUInt8], cs.drop k)
  | 117, cs =>
      let (v, k) := hexDigits 4 cs
      if k == 0 then some ([92, 117], cs)
      else some (echoUtf8OfCode v, cs.drop k)
  | 85, cs =>
      let (v, k) := hexDigits 8 cs
      if k == 0 then some ([92, 85], cs)
      else some (echoUtf8OfCode v, cs.drop k)
  | _, cs => some ([92], cs)

/-- Decode the bytes of one operand under `-e`, stopping at `\c`,
with one unit of fuel per input byte: a decoded tail is a suffix
of the remaining input, so it is strictly shorter than the input
and fuel `bs.length` always suffices. -/
def echoDecodeFuel : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: bs =>
    if b != 92 then b :: echoDecodeFuel fuel bs
    else match bs with
      | [] => [92]
      | c :: cs =>
        match echoEscape c cs with
        | none => []
        | some (out, rest) => out ++ echoDecodeFuel fuel rest

/-- Decode the bytes of one operand under `-e`, stopping at `\c`. -/
def echoDecodeE (bs : List UInt8) : List UInt8 := echoDecodeFuel bs.length bs

/-- The bytes `echo` prints for one operand under the current
options: the operand's UTF-8 bytes, decoded when `-e` is in effect. -/
def echoRender (opts : EchoOpts) (s : String) : List UInt8 :=
  if opts.interpret then echoDecodeE s.toUTF8.toList else s.toUTF8.toList

/-- The bytes `echo` prints for the operands before `s` and `s`
itself, joined by single spaces. -/
def echoJoin : List (List UInt8) → List UInt8
  | [] => []
  | [b] => b
  | b :: bs => b ++ [32] ++ echoJoin bs

/-- Whether `bs` contains a `\c` escape, scanning past consumed
escapes so a `\\c` pair does not count. -/
def hasCStop : List UInt8 → Bool
  | [] => false
  | [92] => false
  | 92 :: c :: cs => c == 99 || hasCStop cs
  | _ :: cs => hasCStop cs

/-- The bytes `echo` prints for `args`: operands joined by single
spaces, with a terminating newline unless `-n`, and with escapes
interpreted when `-e` is in effect. A `\c` escape under `-e` stops
all output, including later operands and the newline. -/
def echoBytes (args : List String) : List UInt8 :=
  let (opts, operands) := echoSplit args
  if opts.interpret then
    match operands with
    | [] => if opts.noNewline then [] else [10]
    | first :: rest =>
      if hasCStop first.toUTF8.toList then
        echoDecodeE first.toUTF8.toList
      else
        let firstBytes := echoDecodeE first.toUTF8.toList
        match rest with
        | [] =>
          if opts.noNewline then firstBytes else firstBytes ++ [10]
        | _ =>
          let joined := echoJoin (firstBytes :: rest.map (echoRender opts))
          if opts.noNewline then joined else joined ++ [10]
  else
    let joined := echoJoin (operands.map (echoRender opts))
    if opts.noNewline then joined else joined ++ [10]

/-- Run `echo` with expanded operands: write its bytes to descriptor
`1`. Empty output writes nothing and reports `0`; a complete write
reports `0` and a failed or partial write reports `1`. -/
def runEcho (w : World) (args : List String) : Option (UInt8 × World) :=
  let bytes := echoBytes args
  if bytes.isEmpty then some (0, w)
  else match w.syscall (.write 1 bytes) with
    | (.ok (.okNat n), w') => if n == bytes.length then some (0, w') else some (1, w)
    | (.ok _, _) => some (1, w)
    | (.error _, _) => some (1, w)
    | (.blocked, _) => none
    | (.unsupported _, _) => none

end BashLean.Semantics
