import BashLean.Semantics.Redirection

/-! # The `echo` builtin

Bash 5.2 runs `echo` as a builtin, before any `PATH` search, and
reports the exit status of the write itself. This module models
the observable part of that builtin over the same `World.syscall`
write path every other descriptor operation uses: no `PATH` lookup,
no image load, no new process.

The arguments have already been expanded by the caller, so what
remains is option parsing and rendering:

* Only leading clusters whose letters are all `n`, `e` or `E` are
  options. The first argument that is not such a cluster — including
  `--`, which Bash treats as an operand here — ends option parsing.
  The last of `e` / `E` wins.
* Operands are joined with single spaces. A newline terminates the
  output unless `-n` was given.
* With escape interpretation on (`-e` last), `\c` stops all output
  at once, including the separator, later operands and the newline;
  `\\`, `\a`, `\b`, `\c`, `\e`, `\E`, `\f`, `\n`, `\r`, `\t`, `\v`,
  * `\0ooo` (one to three octal digits after the `0`, value taken
  modulo 256), `\xHH` (one or two hexadecimal digits), `\uHHHH`
  (up to four digits) and `\UHHHHHHHH` (up to eight digits) are
  interpreted; `\u` and `\U` emit the UTF-8 encoding of the code
  point, or the replacement character `U+FFFD` above `U+10FFFF`.
  Any
  other escape, and a trailing `\`, stay literal. With interpretation
  off (`-E` last, or no option), backslashes are literal.

The rendered bytes are written on descriptor 1 of the world the
caller has already set up with redirections. Empty output skips the
syscall entirely. A write that does not accept every byte — a short
write, a closed descriptor or any other failure — reports `1`; the
caller restores the pre-command process-local view, keeping the
filesystem effects of the write. The shell environment is never
touched. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- The flags `echo` has parsed so far. -/
structure EchoFlags where
  noNewline : Bool := false
  escapes : Bool := false
deriving DecidableEq, Repr

/-- Is this a leading option cluster: `-` followed by one or more
letters, every one of which is `n`, `e` or `E`? -/
def isEchoOption (s : String) : Bool :=
  match s.toList with
  | '-' :: rest =>
    !rest.isEmpty && rest.all fun c => c == 'n' || c == 'e' || c == 'E'
  | _ => false

/-- Apply one option cluster to the flags, in order: `n` sets
`noNewline`, `e` turns escape interpretation on and `E` turns it
off, so the last of `e` / `E` wins. -/
def applyEchoOption (f : EchoFlags) (s : String) : EchoFlags :=
  s.toList.foldl (fun f c =>
    if c == 'n' then { f with noNewline := true }
    else if c == 'e' then { f with escapes := true }
    else if c == 'E' then { f with escapes := false }
    else f) f

/-- Consume leading option clusters, folding each one onto the
flags accumulated so far, so the last of `e` / `E` wins. The first
argument that is not an option cluster — including `--` — is an
operand and ends parsing. -/
def parseEchoArgsAux (f : EchoFlags) : List String → EchoFlags × List String
  | [] => (f, [])
  | s :: rest =>
    if isEchoOption s then parseEchoArgsAux (applyEchoOption f s) rest
    else (f, s :: rest)

def parseEchoArgs (args : List String) : EchoFlags × List String :=
  parseEchoArgsAux {} args

/-- The byte for an escape letter, when the letter names one. -/
def echoEscapeByte : Char → Option UInt8
  | 'a' => some 7
  | 'b' => some 8
  | 'e' => some 27
  | 'E' => some 27
  | 'f' => some 12
  | 'n' => some 10
  | 'r' => some 13
  | 't' => some 9
  | 'v' => some 11
  | _ => none

/-- Value of a hexadecimal digit, or `none` for any other char. -/
def hexValue? : Char → Option Nat
  | c => if c ≥ '0' && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if c ≥ 'a' && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if c ≥ 'A' && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none

/-- Value of an octal digit, or `none` for any other char. -/
def octValue? : Char → Option Nat
  | c => if c ≥ '0' && c ≤ '7' then some (c.toNat - '0'.toNat) else none

/-- UTF-8 encoding of a code point as bytes. Surrogates encode as
their three-byte form, as Bash emits them; values above
`U+10FFFF` emit the replacement character `U+FFFD`. -/
def echoUtf8Bytes : Nat → List UInt8
  | n => if n < 0x80 then [n.toUInt8]
    else if n < 0x800 then
      [0xC0.toUInt8 ||| (n / 0x40).toUInt8, 0x80.toUInt8 ||| (n % 0x40).toUInt8]
    else if n < 0x10000 then
      [0xE0.toUInt8 ||| (n / 0x1000).toUInt8,
        0x80.toUInt8 ||| ((n / 0x40) % 0x40).toUInt8,
        0x80.toUInt8 ||| (n % 0x40).toUInt8]
    else if n ≤ 0x10FFFF then
      [0xF0.toUInt8 ||| (n / 0x40000).toUInt8,
        0x80.toUInt8 ||| ((n / 0x1000) % 0x40).toUInt8,
        0x80.toUInt8 ||| ((n / 0x40) % 0x40).toUInt8,
        0x80.toUInt8 ||| (n % 0x40).toUInt8]
    else [0xEF, 0xBF, 0xBD]

/-- Take up to `k` hexadecimal digits, folding their value onto
`acc` (each new digit shifts the accumulator one place). Stops at
the first non-hexadecimal character or at `k` digits. -/
def takeHexAux : Nat → List Char → Nat → Nat × List Char
  | 0, cs, acc => (acc, cs)
  | _ + 1, [], acc => (acc, [])
  | k + 1, c :: rest, acc =>
    match hexValue? c with
    | some v => takeHexAux k rest (acc * 16 + v)
    | none => (acc, c :: rest)

def takeHex (cs : List Char) (k : Nat) : Nat × List Char := takeHexAux k cs 0

/-- Take up to `k` octal digits, folding their value onto `acc`
(each new digit shifts the accumulator one place). Stops at the
first non-octal character or at `k` digits. -/
def takeOctAux : Nat → List Char → Nat → Nat × List Char
  | 0, cs, acc => (acc, cs)
  | _ + 1, [], acc => (acc, [])
  | k + 1, c :: rest, acc =>
    match octValue? c with
    | some v => takeOctAux k rest (acc * 8 + v)
    | none => (acc, c :: rest)

def takeOct (cs : List Char) (k : Nat) : Nat × List Char := takeOctAux k cs 0

/-- Render one operand when escape interpretation is on, returning
its bytes and whether `\c` stopped the rest of the output. A
backslash before a character that names no escape stays literal:
the backslash and the character are both emitted. -/
def renderEchoEscapes : Nat → List Char → List UInt8 × Bool
  | 0, _ => ([], false)
  | _ + 1, [] => ([], false)
  | _ + 1, ['\\'] => ([92], false)
  | fuel + 1, '\\' :: c :: rest =>
    match c with
    | 'c' => ([], true)
    | '\\' =>
      let (bytes, stopped) := renderEchoEscapes fuel rest
      (92 :: bytes, stopped)
    | _ =>
      match echoEscapeByte c with
      | some b =>
        let (bytes, stopped) := renderEchoEscapes fuel rest
        (b :: bytes, stopped)
      | none =>
        match c with
        | '0' =>
          let (v, rest') := takeOct rest 3
          let (bytes, stopped) := renderEchoEscapes fuel rest'
          ((v % 256).toUInt8 :: bytes, stopped)
        | 'x' =>
          match hexValue? (rest.head?.getD 'g') with
          | some _ =>
            let (v, rest') := takeHex rest 2
            let (bytes, stopped) := renderEchoEscapes fuel rest'
            (v.toUInt8 :: bytes, stopped)
          | none =>
            let (bytes, stopped) := renderEchoEscapes fuel rest
            (92 :: 120 :: bytes, stopped)
        | 'u' =>
          match hexValue? (rest.head?.getD 'g') with
          | some _ =>
            let (v, rest') := takeHex rest 4
            let (bytes, stopped) := renderEchoEscapes fuel rest'
            (echoUtf8Bytes v ++ bytes, stopped)
          | none =>
            let (bytes, stopped) := renderEchoEscapes fuel rest
            (92 :: 117 :: bytes, stopped)
        | 'U' =>
          match hexValue? (rest.head?.getD 'g') with
          | some _ =>
            let (v, rest') := takeHex rest 8
            let (bytes, stopped) := renderEchoEscapes fuel rest'
            (echoUtf8Bytes v ++ bytes, stopped)
          | none =>
            let (bytes, stopped) := renderEchoEscapes fuel rest
            (92 :: 85 :: bytes, stopped)
        | _ =>
          let (bytes, stopped) := renderEchoEscapes fuel rest
          (92 :: c.toNat.toUInt8 :: bytes, stopped)
  | fuel + 1, c :: rest =>
    let (bytes, stopped) := renderEchoEscapes fuel rest
    (c.toNat.toUInt8 :: bytes, stopped)

/-- Render one operand under the given flags. The fuel is the
operand's length plus one: every recursive call drops at least one
character, so the fuel never runs out mid-render. -/
def renderEchoOperand (escapes : Bool) (s : String) : List UInt8 × Bool :=
  if escapes then renderEchoEscapes (s.toList.length + 1) s.toList
  else (s.toUTF8.toList, false)

/-- Render the operands: joined by single spaces, terminated by a
newline unless `-n`, stopping entirely at `\c` under `-e`. -/
def renderEcho (f : EchoFlags) : List String → List UInt8
  | [] => if f.noNewline then [] else [10]
  | [s] =>
    let (bytes, stopped) := renderEchoOperand f.escapes s
    if stopped then bytes else if f.noNewline then bytes else bytes ++ [10]
  | s :: rest =>
    let (bytes, stopped) := renderEchoOperand f.escapes s
    if stopped then bytes
    else bytes ++ 32 :: renderEcho f rest

/-- Write the rendered output on descriptor 1 of `w`, skipping the
syscall for empty output. Reports `0` only when every byte was
accepted; any other outcome — a short write, a closed descriptor
or another failure — reports `1`. The world returned is the one
the write produced. -/
def runEcho (w : World) (args : List String) : UInt8 × World :=
  let (flags, operands) := parseEchoArgs args
  let bytes := renderEcho flags operands
  match bytes with
  | [] => (0, w)
  | _ :: _ =>
    match w.syscall (.write 1 bytes) with
    | (.ok (.okNat n), w') => if n = bytes.length then (0, w') else (1, w')
    | (.ok _, w') => (1, w')
    | (.error _, w') => (1, w')
    | (.blocked, w') => (1, w')
    | (.unsupported _, w') => (1, w')

end BashLean.Semantics
