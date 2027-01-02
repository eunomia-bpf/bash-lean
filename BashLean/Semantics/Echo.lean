import BashLean.Semantics.Redirection

/-! # The `echo` builtin

The bytes `echo` writes, as Bash 5.2 produces them. Option
clusters of `n`, `e` and `E` are recognised only before the first
operand; `--` is an ordinary operand. With `-e` in effect, escape
sequences are decoded per operand, and a `\c` cuts the whole
output, including the trailing newline. The evaluator writes the
result on descriptor 1 through the OS `write` syscall, so this
module stays a pure function of the arguments. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- The value of a hex digit, or `none` when `c` is not one. -/
def hexDigitValue? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- Up to `n` leading hex digits of `cs`. -/
def hexPrefixDigits (n : Nat) (cs : List Char) : List Char :=
  (cs.take n).takeWhile fun c => (hexDigitValue? c).isSome

/-- The value of a nonempty list of hex digits. -/
def echoHexValue (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 16 + (hexDigitValue? c).getD 0) 0

/-- The UTF-8 bytes of a code point, or `none` when `v` is a
surrogate or above the Unicode range. -/
def utf8Bytes? (v : Nat) : Option (List UInt8) :=
  if v ≤ 0x7F then some [v.toUInt8]
  else if v ≤ 0x7FF then some [0xC0.toUInt8 ||| (v / 64).toUInt8,
    0x80.toUInt8 ||| (v % 64).toUInt8]
  else if 0xD800 ≤ v ∧ v ≤ 0xDFFF then none
  else if v ≤ 0xFFFF then some [0xE0.toUInt8 ||| (v / 4096).toUInt8,
    0x80.toUInt8 ||| ((v / 64) % 64).toUInt8,
    0x80.toUInt8 ||| (v % 64).toUInt8]
  else if v ≤ 0x10FFFF then some [0xF0.toUInt8 ||| (v / 262144).toUInt8,
    0x80.toUInt8 ||| ((v / 4096) % 64).toUInt8,
    0x80.toUInt8 ||| ((v / 64) % 64).toUInt8,
    0x80.toUInt8 ||| (v % 64).toUInt8]
  else none

/-- Decode one `-e` escape after the backslash. Returns the bytes to
emit and the remaining characters, or `none` to stop all output
(`\c`). `\0` takes up to two more octal digits (three in all), so
`\0` alone is a NUL byte; `\x`, `\u` and `\U` take one to two, four
or eight hex digits. A malformed escape keeps the backslash and the
introducer, and re-reads the rest as ordinary characters. -/
def decodeEchoEscape (c : Char) (rest : List Char) :
    Option (List UInt8 × List Char) :=
  match c with
  | 'a' => some ([7], rest)
  | 'b' => some ([8], rest)
  | 'c' => none
  | 'e' => some ([27], rest)
  | 'f' => some ([12], rest)
  | 'n' => some ([10], rest)
  | 'r' => some ([13], rest)
  | 't' => some ([9], rest)
  | 'v' => some ([11], rest)
  | '\\' => some ([92], rest)
  | '0' =>
    -- Up to three octal digits in all, and the value must fit a
    -- byte: `\377` and `\378` stay literal.
    let ds := (rest.take 2).takeWhile fun d => 48 ≤ d.toNat ∧ d.toNat ≤ 55
    let v : Nat := ds.foldl (fun acc d => acc * 8 + (d.toNat - 48)) 0
    if v ≤ 255 then some ([v.toUInt8], rest.drop ds.length)
    else some ([92, 48], rest)
  | '1' | '2' | '3' | '4' | '5' | '6' | '7' =>
    -- A digit-led octal escape takes up to two more octal digits
    -- and must fit a byte: `\377` stays literal, `\077` is `?`.
    let ds := (rest.take 2).takeWhile fun d => 48 ≤ d.toNat ∧ d.toNat ≤ 55
    let v : Nat := ds.foldl (fun acc d => acc * 8 + (d.toNat - 48)) (c.toNat - 48)
    if v ≤ 255 then some ([v.toUInt8], rest.drop ds.length)
    else some ([92, c.toNat.toUInt8], rest)
  | 'x' =>
    let ds := hexPrefixDigits 2 rest
    match ds with
    | [] => some ([92, 120], rest)
    | _ =>
      let v := echoHexValue ds
      if v ≤ 255 then some ([v.toUInt8], rest.drop ds.length)
      else some ([92, 120], rest)
  | 'u' | 'U' =>
    let ds := hexPrefixDigits (if c == 'u' then 4 else 8) rest
    match ds with
    | [] => some ([92, if c == 'u' then 117 else 85], rest)
    | _ => match utf8Bytes? (echoHexValue ds) with
      | some bs => some (bs, rest.drop ds.length)
      | none => some ([239, 191, 189], rest.drop ds.length)
  | _ => some ([92, c.toNat.toUInt8], rest)

/-- Decode a `-e` operand into its bytes and whether a `\c` cut
the rest of the operand. A lone trailing backslash stays literal.
Fuel bounds the recursion: every step consumes at least one
character, so the length of the operand always suffices. -/
def echoEscapeBytes : Nat → List Char → List UInt8 × Bool
  | _, [] => ([], false)
  | 0, _ :: _ => ([], false)
  | fuel + 1, c :: cs =>
    if c != '\\' then
      let (bs, cut) := echoEscapeBytes fuel cs
      (c.toNat.toUInt8 :: bs, cut)
    else match cs with
      | [] => ([92], false)
      | d :: rest =>
        match decodeEchoEscape d rest with
        | none => ([], true)
        | some (bs, rest') =>
          let (bs', cut) := echoEscapeBytes fuel rest'
          (bs ++ bs', cut)

/-- Read the leading option cluster of an `echo` argument: a `-`
followed only by `n`, `e` or `E` letters. `-` alone is not an
option; a cluster with any other letter is an operand. The last of
`e`/`E` in the cluster decides whether escapes are enabled. -/
def echoOption? (s : String) : Option (Bool × Option Bool) :=
  match s.toList with
  | '-' :: cs =>
    if cs.isEmpty then none
    else if cs.all fun c => c == 'n' || c == 'e' || c == 'E' then
      let escapes := cs.foldl (fun acc c =>
        if c == 'e' then some true else if c == 'E' then some false else acc) none
      some (cs.any (· == 'n'), escapes)
    else none
  | _ => none

/-- Split `echo`'s arguments into the no-newline flag, whether
escapes are enabled (the last of `-e`/`-E` wins), and the operands
to print. Option clusters are recognised only before the first
operand; `--` is an ordinary operand, as Bash treats it. -/
def echoOperands : List String → Bool → Bool → List String → Bool × Bool × List String
  | [], noNl, escapes, ops => (noNl, escapes, ops)
  | a :: rest, noNl, escapes, ops =>
    if ops.isEmpty then
      match echoOption? a with
      | some (n, e) => echoOperands rest (noNl || n) (e.getD escapes) ops
      | none => echoOperands rest noNl escapes (ops ++ [a])
    else echoOperands rest noNl escapes (ops ++ [a])

/-- Join the decoded operands with single spaces, appending the
trailing newline unless `noNl` is set. A cut operand ends the
output at its decoded bytes, dropping the newline and later
operands. -/
def echoJoin (noNl : Bool) :
    List (List UInt8 × Bool) → List UInt8 → Bool → List UInt8
  | [], acc, _ => acc ++ (if noNl then [] else [10])
  | (p, cut) :: rest, acc, first =>
      if cut then (if first then p else acc ++ [32] ++ p)
      else echoJoin noNl rest (if first then p else acc ++ [32] ++ p) false

/-- The bytes of one `-e` operand, with whether a `\c` cut it. -/
def echoArgBytes (s : String) : List UInt8 × Bool :=
  echoEscapeBytes s.toList.length s.toList

/-- The bytes `echo` writes. -/
def echoBytes (args : List String) : List UInt8 :=
  let (noNl, escapes, ops) := echoOperands args false false []
  echoJoin noNl
    (ops.map (fun s => if escapes then echoArgBytes s else (s.toUTF8.toList, false))) [] true

/-- Seed the standard descriptors of the calling process. A
read-only stdin on the root directory, and writable stdout and
stderr on a fresh anonymous file, so a bare `echo` succeeds:
Bash runs with `0`, `1` and `2` open, and the model's `write`
rejects a directory but accepts a regular file. The inode is
private to the seed and unreachable by name, so it is a sink
rather than observable state. -/
def seedStandardFds (w : World) : World :=
  let sink : Inode :=
    { kind := .file, mode := 0o600, uid := 0, gid := 0, data := .file [] }
  let s0 := { w.fs.setInode w.fs.nextIno sink with nextIno := w.fs.nextIno + 1 }
  let ofd : OpenFileDesc :=
    { ino := w.fs.nextIno, offset := 0, canRead := true, canWrite := true, append := false }
  let s1 := s0.setOfd 0 ofd
  let s2 := s1.setOfd 1 { ofd with canRead := false }
  let s3 := s2.setOfd 2 { ofd with canRead := false }
  match s3.procs.get w.pid with
  | none => w
  | some proc =>
    let fds : AssocMap Fd FdEntry :=
      proc.fds.set 0 ⟨0, false⟩ |>.set 1 ⟨1, false⟩ |>.set 2 ⟨2, false⟩
    { w with fs := s3.setProc w.pid { proc with fds } }

end BashLean.Semantics
