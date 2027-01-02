import BashLean.Semantics.Redirection

/-! # The `umask` builtin

`umask` is a pure form of the current process's mask: the evaluator
already carries that mask in `ProcState.umask` and runs it through
the `umask` syscall, so setting the mask goes through the same
`World.syscall` path as every other process operation and later file
creation sees the new mask through `applyUmask`.

Argument handling follows GNU Bash 5.2, as probed against it:

- With no mode argument, `umask` prints the current mask: four
  octal digits, or `u=...,g=...,o=...` under `-S`. `-p` prints an
  assignment line instead (`umask 0022` or `umask -S u=...,g=...,o=...`).
- An octal mode is accepted only when every character is an octal
  digit and the value is at most `0o777` (leading zeros allowed);
  anything else reports status `1` and leaves the mask unchanged.
- A symbolic mode is parsed as comma-separated `who op perms`
  clauses. `who` is any combination of `u`, `g`, `o` and `a`
  (an empty `who` means all three, as does `a`); `op` is `=`, `+`
  or `-`; `perms` is any combination of `r`, `w` and `x` (empty is
  allowed). `=` sets the named classes and leaves unnamed classes
  unchanged; `+` and `-` add or clear bits in the named classes
  only. An invalid clause reports status `1` and leaves the mask
  unchanged. A non-octal argument is parsed symbolically even
  without `-S`.
- Options `-p` and `-S` may be clustered (`-pS`, `-Sp`) and
  repeated; a lone `-` is a non-option argument that ends option
  parsing, and `--` ends option parsing and is consumed. An unknown
  option reports status `2`.
- Extra arguments after the first mode are ignored.

The mask itself is always kept within the nine permission bits, as
the `umask` syscall masks it with `Mode.RWX_MASK`. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- The options `umask` has parsed so far: whether to print an
assignment line and whether to use the symbolic form. -/
structure UmaskOpts where
  printAssign : Bool := false
  symbolic : Bool := false
deriving DecidableEq, Repr

/-- Parse one leading option cluster: nonempty, starting with `-`,
and every remaining character `p` or `S`. The accumulated options
gain `printAssign` or `symbolic` accordingly. -/
def parseUmaskCluster (opts : UmaskOpts) (s : String) : Option UmaskOpts :=
  match s.toList with
  | '-' :: rest =>
    if rest.isEmpty then none
    else if rest.all (fun c => c == 'p' || c == 'S') then
      some (rest.foldl (fun o c =>
        if c == 'p' then { o with printAssign := true }
        else { o with symbolic := true }) opts)
    else none
  | _ => none

/-- Split leading `umask` options from its arguments. `--` is
consumed and ends parsing; the first word that is not a valid
cluster (a lone `-` included) ends it and stays an argument. An
invalid option-shaped word (starting with `-`, longer than one
character, and not a valid cluster) is a usage error, reported
with `none`. -/
def parseUmaskArgs (opts : UmaskOpts) : List String → Option (UmaskOpts × List String)
  | [] => some (opts, [])
  | "--" :: rest => some (opts, rest)
  | s :: rest =>
    match parseUmaskCluster opts s with
    | some opts' => parseUmaskArgs opts' rest
    | none =>
      if s.length > 1 && s.startsWith "-" then none
      else some (opts, s :: rest)

/-- The value of an octal digit character, or `none`. -/
def octalDigit? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 55 then some (c.toNat - 48) else none

/-- Fold octal digits into a value, or `none` on a non-digit. -/
def octalValue (cs : List Char) (acc : Nat) : Option Nat :=
  match cs with
  | [] => some acc
  | c :: rest =>
    match octalDigit? c with
    | some d => octalValue rest (acc * 8 + d)
    | none => none

/-- Read a mode as octal: nonempty, every character an octal
digit, and the value at most `0o777`. -/
def octalMode? : String → Option UInt32
  | "" => none
  | s =>
    match octalValue s.toList 0 with
    | some v => if v ≤ 511 then some v.toUInt32 else none
    | none => none

/-- Whether the who letters of a clause name the given class. An
empty who names all three classes, as does `a`. -/
def whoNames (who : List Char) (cls : Char) : Bool :=
  who.isEmpty || who.contains 'a' || who.contains cls

/-- The bit pattern of one class's permissions: `r` is `0o4`,
`w` is `0o2`, `x` is `0o1`. -/
def permBits : List Char → Nat
  | [] => 0
  | c :: rest => (if c == 'r' then 4 else if c == 'w' then 2 else 1) + permBits rest

/-- Apply one symbolic clause to the mask, returning `none` when
the clause is malformed: a who letter other than `u`, `g`, `o`
or `a`; no operator; an operator other than `=`, `+` or `-`; or
a permission letter other than `r`, `w` or `x`. `=` sets the
named classes and leaves unnamed ones unchanged; `+` and `-`
add or clear bits in the named classes only. -/
def applySymbolicClause (mask : Nat) (clause : String) : Option Nat :=
  if !clause.toList.all (fun c => c == 'u' || c == 'g' || c == 'o' || c == 'a'
      || c == '=' || c == '+' || c == '-' || c == 'r' || c == 'w' || c == 'x') then
    none
  else
    let (who, afterWho) := clause.toList.span (fun c => c == 'u' || c == 'g' || c == 'o' || c == 'a')
    match afterWho with
    | [] => none
    | op :: perms =>
      if op != '=' && op != '+' && op != '-' then none
      else if !perms.all (fun c => c == 'r' || c == 'w' || c == 'x') then none
      else
        let bits := permBits perms
        -- The clause names the allowed permissions of its classes;
        -- the mask holds the complement, so `=` sets the class's
        -- mask bits to `7 - bits`, `+` clears the named mask
        -- bits, and `-` sets them.
        let setClass (shift : Nat) (value : Nat) : Nat :=
          if whoNames who (if shift == 6 then 'u' else if shift == 3 then 'g' else 'o') then
            if op == '=' then (value &&& (511 - (7 * 2 ^ shift))) ||| ((7 - bits) * 2 ^ shift)
            else if op == '+' then value &&& (511 - (bits * 2 ^ shift))
            else value ||| (bits * 2 ^ shift)
          else value
        some (setClass 6 (setClass 3 (setClass 0 mask)))

/-- Apply every clause of a symbolic mode in order, returning
`none` when any clause is malformed. -/
def symbolicMode? (mask : Nat) : List String → Option Nat
  | [] => some mask
  | clause :: rest =>
    match applySymbolicClause mask clause with
    | some m => symbolicMode? m rest
    | none => none

/-- The current mask of the calling process, or `none` when the
process table has no entry for it. -/
def currentUmask? (w : World) : Option UInt32 :=
  match lookupProc w.fs w.pid with
  | .ok proc => some proc.umask
  | .error _ => none

/-- The four-octal-digit form of a mask, most significant digit
first, each digit the corresponding three bits. -/
def octalDigits (mask : UInt32) : List UInt8 :=
  [((mask >>> 9) &&& 7).toNat.toUInt8 + 48,
   ((mask >>> 6) &&& 7).toNat.toUInt8 + 48,
   ((mask >>> 3) &&& 7).toNat.toUInt8 + 48,
   (mask &&& 7).toNat.toUInt8 + 48]

/-- The permission letters of one class's three bits, in `r`,
`w`, `x` order, omitting unset bits. -/
def classLetters (bits : UInt32) : List UInt8 :=
  let cs : List Char :=
    (if bits &&& 4 != 0 then ['r'] else []) ++
    (if bits &&& 2 != 0 then ['w'] else []) ++
    (if bits &&& 1 != 0 then ['x'] else [])
  cs.map fun c => c.toNat.toUInt8

/-- The symbolic form of a mask: `u=...,g=...,o=...` in order,
each class's letters following its `=`. -/
def symbolicText (mask : UInt32) : List UInt8 :=
  ([117, 61] : List UInt8) ++ classLetters ((mask >>> 6) &&& 7) ++ ([44] : List UInt8) ++
  ([103, 61] : List UInt8) ++ classLetters ((mask >>> 3) &&& 7) ++ ([44] : List UInt8) ++
  ([111, 61] : List UInt8) ++ classLetters (mask &&& 7)

/-- The bytes `umask` prints for a query: the assignment prefix
when `-p` was given, then the octal or symbolic form, then a
newline. -/
def umaskQueryBytes (opts : UmaskOpts) (mask : UInt32) : List UInt8 :=
  (if opts.printAssign then ([117, 109, 97, 115, 107, 32] : List UInt8) else []) ++
  (if opts.symbolic then
    (if opts.printAssign then ([45, 83, 32] : List UInt8) else []) ++ symbolicText mask
  else octalDigits mask) ++ ([10] : List UInt8)

/-- The `umask` syscall applied to `w`, returning the new mask
and the world it left. A missing process reports status `1`
and keeps the world unchanged; `blocked` and `unsupported`
outcomes fail closed with `none`, as `runRedirs` does. -/
def setUmask (w : World) (mask : UInt32) : Option (UInt8 × World) :=
  match w.syscall (.umask mask) with
  | (.ok _, w') => some (0, w')
  | (.error _, _) => some (1, w)
  | _ => none

/-- Run `umask` in `w`: parse its options and set the mask,
printing the previous mask when there is no mode argument.
Setting goes through the `umask` syscall on the current
process; a missing process reports `1` and leaves the world
unchanged, as `runOp` handles it. A successful set reports `0`
and keeps the world the syscall produced. `blocked` and
`unsupported` outcomes fail closed with `none`, as `runRedirs`
does. -/
def runUmask (w : World) (args : List String) : Option (UInt8 × World) :=
  match parseUmaskArgs {} args with
  | none => some (2, w)
  | some (opts, []) =>
    match currentUmask? w with
    | none => some (1, w)
    | some mask =>
      match writeAll w 1 (umaskQueryBytes opts mask) with
      | (.ok (), w') => some (0, w')
      | (.error _, w') => some (1, w')
      | _ => none
  | some (_opts, mode :: _) =>
    match octalMode? mode with
    | some m => setUmask w m
    | none =>
      match currentUmask? w with
      | none => some (1, w)
      | some mask =>
        match symbolicMode? mask.toNat (mode.splitOn ",") with
        | none => some (1, w)
        | some m => setUmask w m.toUInt32

end BashLean.Semantics
