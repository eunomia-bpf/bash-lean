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
arguments), the last of `e`/`E` wins, `--` ends option parsing
and is consumed, and the first non-option argument ends it, so
later option-shaped arguments stay literal. Under `-e`, a
backslash introduces an escape and `\c` stops all output,
including later arguments and the newline. Without `-e`,
backslashes are literal.

The escape set is the one Bash 5.2's `echo -e` accepts: `\\`,
`\a`, `\b`, `\c`, `\e`, `\f`, `\n`, `\r`, `\t`, `\v`, a `\0`
followed by up to three octal digits (up to four octal digits
in total, taken modulo 256; a digit `8` or `9` after the
digits stays literal, and `\0` alone is a NUL byte), and `\x`
followed by one or two hexadecimal digits (when there is no
hex digit, the `\x` stays literal). Only a leading `0` starts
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

/-- Split leading `echo` options from its arguments. `--` is
consumed and ends parsing; the first word that is not a valid
cluster ends it and stays an argument. -/
def parseEchoArgs (opts : EchoOpts) : List String → EchoOpts × List String
  | [] => (opts, [])
  | "--" :: rest => (opts, rest)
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

/-- Read up to three octal digits from the front of `rest`,
returning the digits consumed and the value they form. The
leading `0` of a `\0` escape is consumed by the caller, so
together an escape takes at most four octal digits. -/
def takeOctal : List Char → List Char × Nat
  | [] => ([], 0)
  | c :: rest =>
    match octalValue? c with
    | some v =>
      match rest with
      | [] => ([c], v)
      | c' :: rest' =>
        match octalValue? c' with
        | some v' =>
          match rest' with
          | [] => ([c, c'], v * 8 + v')
          | c'' :: rest'' =>
            match octalValue? c'' with
            | some v'' => ([c, c', c''], (v * 8 + v') * 8 + v'')
            | none => ([c, c'], v * 8 + v')
        | none => ([c], v)
    | none => ([], 0)

/-- Read one or two hexadecimal digits from the front of
`rest`, returning the digits consumed and the value they form.
No hex digit means no escape: the `\x` stays literal. -/
def takeHex : List Char → List Char × Nat
  | [] => ([], 0)
  | c :: rest =>
    match hexValue? c with
    | some v =>
      match rest with
      | [] => ([c], v)
      | c' :: rest' =>
        match hexValue? c' with
        | some v' => ([c, c'], v * 16 + v')
        | none => ([c], v)
    | none => ([], 0)

/-- Whether `cs` starts an escape sequence: a backslash followed
by a character that names one. -/
def isEscapeStart (cs : List Char) : Bool :=
  match cs with
  | '\\' :: c :: _ =>
    c == '\\' || c == 'a' || c == 'b' || c == 'c' || c == 'e' ||
      c == 'f' || c == 'n' || c == 'r' || c == 't' || c == 'v' ||
      c == '0' || c == 'x'
  | _ => false

/-- The value of a simple one-character escape. -/
def simpleEscapeByte : Char → UInt8
  | '\\' => 92
  | 'a' => 7
  | 'b' => 8
  | 'e' => 27
  | 'f' => 12
  | 'n' => 10
  | 'r' => 13
  | 't' => 9
  | 'v' => 11
  | _ => 0

/-- Expand escapes in `cs`, appending bytes to `acc` and
returning the output plus whether `\c` stopped the expansion.
Unknown `\X` sequences and a trailing backslash stay literal.
`\c` consumes the rest of the current argument and signals the
stop; the caller drops later arguments and the newline. `fuel`
bounds the recursion by the input length, as with the other
fuel-bounded evaluators in this layer. -/
def expandEscapes (fuel : Nat) (cs : List Char) (acc : List UInt8) :
    List UInt8 × Bool :=
  match fuel with
  | 0 => (acc, false)
  | fuel + 1 =>
    match cs with
    | [] => (acc, false)
    | '\\' :: c :: rest =>
      if c == 'c' then (acc, true)
      else if c == '0' then
        let (digits, v) := takeOctal rest
        expandEscapes fuel (rest.drop digits.length) (acc ++ [v.toUInt8])
      else if c == 'x' then
        let (digits, v) := takeHex rest
        if digits.isEmpty then expandEscapes fuel rest (acc ++ [92, 120])
        else expandEscapes fuel (rest.drop digits.length) (acc ++ [v.toUInt8])
      else if isEscapeStart ('\\' :: c :: rest) then
        expandEscapes fuel rest (acc ++ [simpleEscapeByte c])
      else expandEscapes fuel rest (acc ++ [92, c.toNat.toUInt8])
    | '\\' :: [] => (acc ++ [92], false)
    | c :: rest => expandEscapes fuel rest (acc ++ [c.toNat.toUInt8])

/-- The separator written before `s`: a space when a previous
argument already contributed, and none before the first. -/
def echoSep (seen : Bool) : List UInt8 := if seen then [32] else []

/-- Render `echo`'s arguments to the bytes Bash 5.2 writes,
including the terminating newline unless `-n` or `\c` stops
the output. Under `-e`, escapes are expanded argument by
argument; without `-e`, arguments are written literally. -/
def echoBytes (opts : EchoOpts) (args : List String) : List UInt8 :=
  let rec go : Nat → List String → List UInt8 → Bool → Bool → List UInt8
    | 0, _, acc, stop, _ => if stop || opts.noNewline then acc else acc ++ [10]
    | fuel + 1, [], acc, stop, _ => if stop || opts.noNewline then acc else acc ++ [10]
    | fuel + 1, s :: rest, acc, stop, seen =>
      if stop then acc
      else if opts.escapes then
        let (out, stopped) := expandEscapes s.toList.length s.toList (acc ++ echoSep seen)
        go fuel rest out stopped true
      else go fuel rest (acc ++ echoSep seen
        ++ s.toList.map fun c => c.toNat.toUInt8) false true
  go (args.length + 1) args [] false false

/-- Run `echo` in `w`: parse its options, render the bytes and
write them to descriptor `1` with `writeAll`. A failed write
reports `1` and keeps the world `writeAll` left; a successful
write reports `0`. `blocked` and `unsupported` outcomes fail
closed with `none`, as `runRedirs` does. -/
def runEcho (w : World) (args : List String) : Option (UInt8 × World) :=
  let (opts, rest) := parseEchoArgs {} args
  match writeAll w 1 (echoBytes opts rest) with
  | (.ok (), w') => some (0, w')
  | (.error _, w') => some (1, w')
  | _ => none

end BashLean.Semantics
