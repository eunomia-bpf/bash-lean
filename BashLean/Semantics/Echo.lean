import BashLean.Semantics.Redirection

/-! # The `echo` builtin

`echo` is a pure form of descriptor `1`: the evaluator joins its
arguments with single spaces and writes them through
`writeAll w 1`, the same `World.syscall (.write 1 …)` path
heredocs use, so redirections set up before the builtin capture
the output and a closed descriptor `1` reports `1`, as in
Bash 5.2. Nothing here is specific to a trace or a command name:
the same functions run any `echo` invocation.

Option parsing follows Bash 5.2: only leading clusters made of
`n`, `e` and `E` are options (`-`, `--x`, `-nx` and the like are
arguments), the last of `e`/`E` wins, and the first argument
that is not an option, such as `--`, ends option parsing, so it
and later option-shaped arguments stay literal. Under `-e`, a
backslash introduces an escape and `\c` stops all output,
including later arguments and the newline. Without `-e`,
backslashes are literal.

The escape set is the one Bash 5.2's `echo -e` accepts: `\\`,
`\a`, `\b`, `\c`, `\e`, `\E`, `\f`, `\n`, `\r`, `\t`, `\v`, a `\0`
followed by up to three octal digits (up to four octal digits
in total, taken modulo 256; a digit `8` or `9` after the
digits stays literal, and `\0` alone is a NUL byte), and `\x`
followed by one or two hexadecimal digits (when there is no
hex digit, the `\x` stays literal). `\u` and `\U` take up to
four and eight hexadecimal digits; the bytes for a character
outside ASCII depend on the locale, which is not modelled, so
they are rejected. Only a leading `0` starts
an octal escape, so `\4` and `\377` stay literal. Any other
`\X` stays literal as `\X`, and a trailing backslash stays
literal.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- `echo`'s options after parsing: whether to suppress the
trailing newline and whether to interpret escapes. -/
structure EchoOpts where
  noNewline : Bool := false
  escapes : Bool := false
deriving DecidableEq, Repr

/-- Parse one leading option cluster: nonempty, starting with
`-`, and every remaining character `n`, `e` or `E`. The
accumulated options gain `n`, or the last of `e`/`E` sets
`escapes` (so a later `E` turns interpretation off again). -/
def parseEchoCluster (opts : EchoOpts) (s : String) : Option EchoOpts :=
  match s.toList with
  | '-' :: rest =>
    if rest.isEmpty then none
    else if rest.all (fun c => c == 'n' || c == 'e' || c == 'E') then
      some (rest.foldl (fun o c =>
        if c == 'n' then { o with noNewline := true }
        else { o with escapes := (c == 'e') }) opts)
    else none
  | _ => none

/-- Split leading `echo` options from its arguments. The first
word that is not a valid cluster ends parsing and stays an
argument. Bash's `echo` does not treat `--` specially. -/
def parseEchoArgs (opts : EchoOpts) : List String → EchoOpts × List String
  | [] => (opts, [])
  | s :: rest =>
    match parseEchoCluster opts s with
    | some opts' => parseEchoArgs opts' rest
    | none => (opts, s :: rest)

/-- The byte for an octal digit character, or `none`. -/
def octalValue? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 55 then some (c.toNat - 48) else none

/-- The byte for a hexadecimal digit character, or `none`. -/
def hexValue? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- Read up to `n` digits from the front of `cs`, returning how
many were read and the value they form after `acc`. -/
def takeDigits (value? : Char → Option Nat) (base : Nat) :
    Nat → List Char → Nat → Nat × Nat
  | n + 1, c :: cs, acc =>
    match value? c with
    | some v =>
      let (count, total) := takeDigits value? base n cs (acc * base + v)
      (count + 1, total)
    | none => (0, acc)
  | _, _, acc => (0, acc)

/-- The value of a simple one-character escape. -/
def simpleEscapeByte? : Char → Option UInt8
  | '\\' => some 92
  | 'a' => some 7
  | 'b' => some 8
  | 'e' | 'E' => some 27
  | 'f' => some 12
  | 'n' => some 10
  | 'r' => some 13
  | 't' => some 9
  | 'v' => some 11
  | _ => none

/-- How many hexadecimal digits an escape can take. -/
def hexEscapeDigits : Char → Nat
  | 'x' => 2
  | 'u' => 4
  | 'U' => 8
  | _ => 0

/-- Expand escapes in `cs`, appending bytes to `acc` and
returning the output plus whether `\c` stopped the expansion.
Unknown `\X` sequences and a trailing backslash stay literal.
`\c` consumes the rest of the current argument and signals the
stop; the caller drops later arguments and the newline. A `\u`
or `\U` outside ASCII gives `none`. `fuel` bounds the recursion
by the input length, as with the other fuel-bounded evaluators
in this layer. -/
def expandEscapes (fuel : Nat) (cs : List Char) (acc : List UInt8) :
    Option (List UInt8 × Bool) :=
  match fuel with
  | 0 => some (acc, false)
  | fuel + 1 =>
    match cs with
    | [] => some (acc, false)
    | '\\' :: c :: rest =>
      if c == 'c' then some (acc, true)
      else if c == '0' then
        let (count, v) := takeDigits octalValue? 8 3 rest 0
        expandEscapes fuel (rest.drop count) (acc ++ [v.toUInt8])
      else
        let (count, v) := takeDigits hexValue? 16 (hexEscapeDigits c) rest 0
        if count != 0 then
          if c != 'x' && v ≥ 128 then none
          else expandEscapes fuel (rest.drop count) (acc ++ [v.toUInt8])
        else match simpleEscapeByte? c with
        | some b => expandEscapes fuel rest (acc ++ [b])
        | none => expandEscapes fuel rest (acc ++ 92 :: String.utf8EncodeChar c)
    | c :: rest => expandEscapes fuel rest (acc ++ String.utf8EncodeChar c)

/-- The separator written before `s`: a space when a previous
argument already contributed, and none before the first. -/
def echoSep (seen : Bool) : List UInt8 := if seen then [32] else []

/-- Render `echo`'s arguments to the bytes Bash 5.2 writes,
including the terminating newline unless `-n` or `\c` stops
the output. Under `-e`, escapes are expanded argument by
argument; without `-e`, arguments are written literally. -/
def echoBytes (opts : EchoOpts) (args : List String) : Option (List UInt8) :=
  let rec go : List String → List UInt8 → Bool → Option (List UInt8)
    | [], acc, _ => some (if opts.noNewline then acc else acc ++ [10])
    | s :: rest, acc, seen =>
      let acc := acc ++ echoSep seen
      if opts.escapes then
        match expandEscapes s.toList.length s.toList acc with
        | some (out, true) => some out
        | some (out, false) => go rest out true
        | none => none
      else go rest (acc ++ s.toList.flatMap String.utf8EncodeChar) true
  go args [] false

/-- Run `echo` in `w`: parse its options, render the bytes and
write them to descriptor `1` with `writeAll`. Empty output is
not written, so it succeeds even if descriptor `1` is closed. A
failed write reports `1` and keeps the world `writeAll` left; a
successful write reports `0`. `blocked` and `unsupported`
outcomes fail closed with `none`, as `runRedirs` does. -/
def runEcho (w : World) (args : List String) : Option (UInt8 × World) :=
  let (opts, rest) := parseEchoArgs {} args
  match echoBytes opts rest with
  | none => none
  | some [] => some (0, w)
  | some bytes =>
    match writeAll w 1 bytes with
    | (.ok (), w') => some (0, w')
    | (.error _, w') => some (1, w')
    | _ => none

end BashLean.Semantics
