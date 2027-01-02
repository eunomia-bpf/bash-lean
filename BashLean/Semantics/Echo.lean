import BashLean.OS.Step
import BashLean.OS.Vfs

/-! # The `echo` builtin

`echo` is a pure form of descriptor `1` the evaluator already
carries: it writes its arguments, joined by single spaces and
terminated by a newline unless `-n`, to descriptor `1` through the
same `World.syscall (.write 1 ...)` path every other command uses,
so a redirection such as `echo hi > file` captures the output.
Only forms whose Bash 5.2 meaning is already determined by that
state are modelled; the `xpg_echo` shopt, which would reinterpret
leading dashes, is not modelled, so every option cluster is read
the way Bash 5.2 reads it with `xpg_echo` off.

Option parsing follows Bash 5.2: only leading arguments that are
option clusters made of `n`, `e` and `E` are options, the last of
`e`/`E` wins, `--` ends option parsing, and the first non-option
argument ends it. An argument that is `-` alone, or starts with
`-` but contains another letter, is an operand.

Under `-e`, escapes are interpreted in one left-to-right pass:
`\\`, `\a`, `\b`, `\e`, `\f`, `\n`, `\r`, `\t`, `\v`, `\0ooo`
(up to three octal digits, truncated at 255), `\xHH` (one or two
hex digits; a bare `\x` stays literal), `\uHHHH` and `\UHHHHHHHH`
(hex digits consumed greedily; a bare `\u`/`\U` stays literal;
encoded as UTF-8), and `\c`, which stops all output, including
later arguments and the newline. Any other `\X` stays literal, as
does a trailing backslash. Without `-e`, arguments are written
verbatim.

An empty byte string writes nothing and reports `0`: Bash does not
attempt the write when there is nothing to write, so `echo -n`
succeeds even with descriptor `1` closed. A write that fails or
does not deliver every byte reports `1` with the world the
redirections produced, as in Bash 5.2. The environment is never
changed. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- The `echo` options Bash 5.2 accepts in a leading cluster. -/
structure EchoOpts where
  newline : Bool := true
  escapes : Bool := false
deriving DecidableEq, Repr

/-- Is `c` an option letter of a leading `echo` cluster? -/
def isEchoOptChar (c : Char) : Bool :=
  c == 'n' || c == 'e' || c == 'E'

/-- Is `s` a leading option cluster: `-` followed by one or more
option letters? `-` alone is an operand. -/
def isEchoOption (s : String) : Bool :=
  match s.toList with
  | '-' :: cs => !cs.isEmpty && cs.all isEchoOptChar
  | _ => false

/-- Apply one leading option cluster, in order, so the last of
`e`/`E` wins. -/
def applyEchoCluster (opts : EchoOpts) (s : String) : EchoOpts :=
  match s.toList with
  | '-' :: cs =>
    cs.foldl (fun o c =>
      if c == 'n' then { o with newline := false }
      else if c == 'e' then { o with escapes := true }
      else if c == 'E' then { o with escapes := false }
      else o) opts
  | _ => opts

/-- Split leading `echo` arguments into the options they set and
the operands that remain: clusters apply in order, `--` ends
option parsing and is dropped, and the first non-cluster argument
ends it too. -/
def echoSplit : List String → EchoOpts × List String
  | [] => ({}, [])
  | "--" :: rest => ({}, rest)
  | s :: rest =>
    if isEchoOption s then
      let (opts, operands) := echoSplit rest
      (applyEchoCluster opts s, operands)
    else
      ({}, s :: rest)

/-- The value of a hex digit, or `none` when `c` is not one. -/
def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The value of an octal digit, or `none` when `c` is not one. -/
def octVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '7' then some (c.toNat - '0'.toNat) else none

/-- Consume up to `max` hex digits from the front of `cs`,
returning the value accumulated and the remaining characters.
Zero digits consumed gives `none`. -/
def takeHexAux : Nat → Option Nat → Nat → List Char → Option Nat × List Char
  | _, acc, _, [] => (acc, [])
  | 0, acc, _, cs => (acc, cs)
  | fuel + 1, acc, _, c :: cs =>
    match hexVal? c with
    | none => (acc, c :: cs)
    | some v =>
      takeHexAux fuel (match acc with | none => some v | some a => some (a * 16 + v)) 0 cs

/-- Consume up to `max` hex digits from the front of `cs`,
returning the value accumulated and the remaining characters.
Zero digits consumed gives `none`. -/
def takeHex (max : Nat) (cs : List Char) : Option Nat × List Char :=
  takeHexAux max none 1 cs

/-- Consume up to `max` octal digits from the front of `cs`,
returning the value accumulated and the remaining characters.
Zero digits consumed gives `none`. -/
def takeOctAux : Nat → Option Nat → Nat → List Char → Option Nat × List Char
  | _, acc, _, [] => (acc, [])
  | 0, acc, _, cs => (acc, cs)
  | fuel + 1, acc, _, c :: cs =>
    match octVal? c with
    | none => (acc, c :: cs)
    | some v =>
      takeOctAux fuel (match acc with | none => some v | some a => some (a * 8 + v)) 0 cs

/-- Consume up to `max` octal digits from the front of `cs`,
returning the value accumulated and the remaining characters.
Zero digits consumed gives `none`. -/
def takeOct (max : Nat) (cs : List Char) : Option Nat × List Char :=
  takeOctAux max none 1 cs

/-- The UTF-8 bytes of code point `n`, or `none` when `n` is
outside the Unicode range. Surrogates are encoded as their
three-byte form, as Bash 5.2 writes them. -/
def utf8Bytes? (n : Nat) : Option (List UInt8) :=
  if n < 128 then some [n.toUInt8]
  else if n < 2048 then some [192 + (n >>> 6) |>.toUInt8,
    128 + (n &&& 63) |>.toUInt8]
  else if n < 65536 then some [224 + (n >>> 12) |>.toUInt8,
    128 + ((n >>> 6) &&& 63) |>.toUInt8, 128 + (n &&& 63) |>.toUInt8]
  else if n < 1114112 then some [240 + (n >>> 18) |>.toUInt8,
    128 + ((n >>> 12) &&& 63) |>.toUInt8, 128 + ((n >>> 6) &&& 63) |>.toUInt8,
    128 + (n &&& 63) |>.toUInt8]
  else none

/-- Decode one escape after the backslash in `cs`, returning the
bytes it produces and the remaining characters, or `none` when
no escape matches so the backslash stays literal. `\c` is
handled by the caller, which stops on it. -/
def echoDecodeEscape : List Char → Option (List UInt8 × List Char)
  | [] => none
  | 'a' :: cs => some ([7], cs)
  | 'b' :: cs => some ([8], cs)
  | 'e' :: cs => some ([27], cs)
  | 'f' :: cs => some ([12], cs)
  | 'n' :: cs => some ([10], cs)
  | 'r' :: cs => some ([13], cs)
  | 't' :: cs => some ([9], cs)
  | 'v' :: cs => some ([11], cs)
  | '\\' :: cs => some ([92], cs)
  | '0' :: cs =>
    let (v, rem) := takeOct 3 cs
    match v with
    | none => some ([0], cs)
    | some n => some ([n % 256 |>.toUInt8], rem)
  | 'x' :: cs =>
    let (v, rem) := takeHex 2 cs
    match v with
    | none => none
    | some n => some ([n.toUInt8], rem)
  | 'u' :: cs =>
    let (v, rem) := takeHex 4 cs
    match v with
    | none => none
    | some n => (utf8Bytes? n).map fun bs => (bs, rem)
  | 'U' :: cs =>
    let (v, rem) := takeHex 8 cs
    match v with
    | none => none
    | some n => (utf8Bytes? n).map fun bs => (bs, rem)
  | _ => none

/-- Interpret escapes in one operand, with fuel. The result is
`none` when `\c` is met: output stops there, including the rest
of this operand, later operands and the newline. -/
def echoDecodeEscapesFuel : Nat → List Char → Option (List UInt8)
  | 0, _ => none
  | _fuel + 1, [] => some []
  | fuel + 1, '\\' :: cs =>
    match cs with
    | 'c' :: _ => none
    | _ =>
      match echoDecodeEscape cs with
      | none => (echoDecodeEscapesFuel fuel cs).map fun rest => 92 :: rest
      | some (bs, rem) => (echoDecodeEscapesFuel fuel rem).map fun rest => bs ++ rest
  | fuel + 1, c :: cs => (echoDecodeEscapesFuel fuel cs).map fun rest => c.toNat.toUInt8 :: rest

/-- Interpret escapes in one operand. The result is `none` when
`\c` is met: output stops there, including the rest of this
operand, later operands and the newline. -/
def echoDecodeEscapes (cs : List Char) : Option (List UInt8) :=
  echoDecodeEscapesFuel (cs.length + 1) cs

/-- The bytes one operand contributes, with escapes interpreted
when `escapes` is set and verbatim otherwise. -/
def echoOperandBytes (escapes : Bool) (s : String) : Option (List UInt8) :=
  if escapes then echoDecodeEscapes s.toList
  else some s.toUTF8.toList

/-- The prefix of one operand's decoded bytes before a `\c`
escape, with fuel. -/
def echoOperandPrefixFuel : Nat → List Char → List UInt8
  | 0, _ => []
  | _fuel + 1, [] => []
  | fuel + 1, '\\' :: cs =>
    match cs with
    | 'c' :: _ => []
    | _ =>
      match echoDecodeEscape cs with
      | none => 92 :: echoOperandPrefixFuel fuel cs
      | some (bs, rem) => bs ++ echoOperandPrefixFuel fuel rem
  | fuel + 1, c :: cs => c.toNat.toUInt8 :: echoOperandPrefixFuel fuel cs

def echoOperandPrefix (escapes : Bool) (s : String) : List UInt8 :=
  if !escapes then s.toUTF8.toList
  else echoOperandPrefixFuel (s.toList.length + 1) s.toList

/-- The bytes `echo` writes for one operand together with
whether a `\c` escape stopped the operand early. -/
def echoOperandFull (escapes : Bool) (s : String) : List UInt8 × Bool :=
  match echoOperandBytes escapes s with
  | some bs => (bs, false)
  | none => (echoOperandPrefix escapes s, true)

/-- The bytes `echo` writes, keeping the prefix produced before
a `\c` escape. Returns `(bytes, stopped)`: when `stopped` is
true the output ends at the `\c`, with no newline, and later
operands are dropped. -/
def echoOutput (opts : EchoOpts) (args : List String) : List UInt8 × Bool :=
  let rec go (bs : List UInt8) : List String → List UInt8 × Bool
    | [] => (bs, false)
    | [a] =>
      let (b, stopped) := echoOperandFull opts.escapes a
      (bs ++ b, stopped)
    | a :: rest =>
      let (b, stopped) := echoOperandFull opts.escapes a
      if stopped then (bs ++ b, true) else go (bs ++ b ++ [32]) rest
  let (bs, stopped) := go [] args
  (bs ++ if stopped || !opts.newline then [] else [10], stopped)

/-- `echo`'s status and world after writing its output to
descriptor `1` in the world `wSetup` produced by the command's
redirections. An empty output writes nothing and reports `0`;
a failed or short write reports `1` with `wSetup` unchanged. -/
def runEcho (wSetup : World) (args : List String) : Option (UInt8 × World) :=
  let (opts, operands) := echoSplit args
  let (bytes, _stopped) := echoOutput opts operands
  if bytes.isEmpty then some (0, wSetup)
  else
    match wSetup.syscall (.write 1 bytes) with
    | (.ok (.okNat n), w') => if n = bytes.length then some (0, w') else some (1, wSetup)
    | (.error _, _) => some (1, wSetup)
    | _ => none

end BashLean.Semantics
