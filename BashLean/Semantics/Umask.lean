import BashLean.Semantics.Redirection

/-! # The `umask` builtin

`umask` reads and changes the active process's mask, the nine
permission bits the OS model masks newly created files with. A set
goes through `World.syscall (.umask …)`, the same syscall the
filesystem evaluator implements, and a query reads the active
process's entry in the world table, so later file creation sees the
new mask through `applyUmask`. Query output goes to descriptor `1`
with `writeAll`, as `echo` does, so a redirection captures it and a
closed descriptor `1` reports `1`.

Option parsing follows Bash 5.2: leading clusters of `p` and `S`
only, repeated and mixed freely; `--` ends parsing and is consumed;
a lone `-` is a non-option argument that ends parsing, as is the
first word that is not a cluster; `--x` is an invalid option, as is
any other cluster character. An invalid option reports `2`.

A mode argument is read as octal when every character is an octal
digit and the value is at most `0o7777` (the value the syscall
masks to `0o777`); anything else is read symbolically. Extra
arguments after the first mode are ignored. A symbolic mode is a
comma-separated list of clauses applied in order to the allowed
bits, `0o777` XOR the current mask. Each clause is a run of `who`
characters (`u`, `g`, `o`, `a`; empty means all three) followed by
one or more `op perms` operations: `op` is `=`, `+` or `-`, and
`perms` is a run of `r`, `w` and `x` (empty allowed). `=` sets the
named classes and leaves unnamed classes unchanged, `+` adds bits
and `-` clears them; only the first operator may be `=`. The whole
mode is validated before anything is set: an invalid clause reports
`1` and leaves the mask unchanged.

With `-S`, a query prints `u=…,g=…,o=…`; `-p` prints an assignment
line (`umask 0022` or, combined with `-S`, `umask -S …`). With an
operand, `-S` prints the new symbolic mode after setting it; `-p`
prints nothing, as in Bash 5.2.
-/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- `umask`'s options after parsing: whether to print an assignment
line, and whether to use symbolic form. -/
structure UmaskOpts where
  printAssign : Bool := false
  symbolic : Bool := false
deriving DecidableEq, Repr

/-- Parse one leading option cluster: nonempty, starting with `-`,
and every remaining character `p` or `S`. -/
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

/-- The outcome of scanning leading `umask` options. -/
inductive UmaskScan where
  /-- Options parsed; the rest begins with the first non-option. -/
  | args (opts : UmaskOpts) (rest : List String)
  /-- An invalid option cluster was seen. -/
  | badOption
deriving DecidableEq, Repr

/-- Split leading `umask` options from their arguments, accumulating
the options parsed so far. `--` is consumed and ends parsing; a
word starting with `-` followed by another character that is not
a valid cluster is an invalid option; any other word ends parsing
and stays an argument. -/
def parseUmaskOpts (opts : UmaskOpts) : List String → UmaskScan
  | [] => .args opts []
  | "--" :: rest => .args opts rest
  | s :: rest =>
    match parseUmaskCluster opts s with
    | some opts' => parseUmaskOpts opts' rest
    | none =>
      match s.toList with
      | '-' :: _ :: _ => .badOption
      | _ => .args opts (s :: rest)

/-- The value of an octal digit character, or `none`. -/
def octalDigitValue? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 55 then some (c.toNat - 48) else none

/-- Read a nonempty string of octal digits, accumulating the value,
or `none` when a character is not an octal digit. -/
def octalValue (cs : List Char) (acc : Nat) : Option Nat :=
  match cs with
  | [] => some acc
  | c :: rest =>
    match octalDigitValue? c with
    | none => none
    | some v => octalValue rest (acc * 8 + v)

/-- Split `cs` at the first comma, returning the clause before it
and the rest after it. -/
def splitClause : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if c == ',' then ([], c :: rest) else
      let (head, tail) := splitClause rest
      (c :: head, tail)

/-- Parse a `perms` run: a maximal run of `r`, `w` and `x`,
returning the bits named and the unconsumed tail. -/
def parsePermRun : List Char → (Bool × Bool × Bool) × List Char
  | [] => ((false, false, false), [])
  | c :: rest =>
    if c == 'r' || c == 'w' || c == 'x' then
      let (perms, tail) := parsePermRun rest
      ((perms.1 || (c == 'r'), perms.2.1 || (c == 'w'),
        perms.2.2 || (c == 'x')), tail)
    else ((false, false, false), c :: rest)

/-- Parse the tail of a clause after its `who` run: one or more
`op perms` operations. Only the first operator may be `=`; later
operators must be `+` or `-`. -/
def parseClauseOps (fuel : Nat) (cs : List Char) (first : Bool) :
    Option (List (Char × Bool × Bool × Bool)) :=
  match fuel, cs with
  | 0, _ => none
  | fuel + 1, [] => none
  | fuel + 1, c :: rest =>
    if c == '=' || c == '+' || c == '-' then
      if !first && c == '=' then none
      else
        let (perms, tail) := parsePermRun rest
        match tail with
        | [] => some [(c, perms.1, perms.2.1, perms.2.2)]
        | d :: _ =>
          if d == '+' || d == '-' then
            match parseClauseOps fuel tail false with
            | none => none
            | some ops => some ((c, perms.1, perms.2.1, perms.2.2) :: ops)
          else none
    else none

/-- Parse one clause: a maximal run of `who` characters, then one
or more `op perms` operations. The `who` result is `false` for a
class not named; an empty run leaves all three `false` here and
`applyClauseOps` treats an all-`false` `who` as naming all three
classes, as Bash does for an empty `who`. -/
def parseClause : List Char → Option ((Bool × Bool × Bool) × List (Char × Bool × Bool × Bool))
  | [] => none
  | c :: rest =>
    if c == 'u' || c == 'g' || c == 'o' || c == 'a' then
      match parseClause rest with
      | none => none
      | some (who, ops) =>
        some ((who.1 || (c == 'u'), (who.2.1 || (c == 'g'), who.2.2 || (c == 'o'))), ops)
    else
      match parseClauseOps ((c :: rest).length + 1) (c :: rest) true with
      | none => none
      | some ops => some ((false, false, false), ops)

/-- Apply one `op perms` operation to one class's bits. `=`
sets the class to `perms`; `+` adds the bits and `-` clears
them. -/
def applyClassBits (named : Bool) (cur : Nat) (op : Char)
    (p : Bool × Bool × Bool) : Nat :=
  let f (pBit : Bool) (cur' : Bool) : Bool :=
    if !named then cur'
    else if op == '=' then pBit
    else if op == '+' then cur' || pBit
    else cur' && !pBit
  (if f p.1 (cur &&& 4 != 0) then 4 else 0) +
    (if f p.2.1 (cur &&& 2 != 0) then 2 else 0) +
    (if f p.2.2 (cur &&& 1 != 0) then 1 else 0)

/-- Apply one `op perms` operation to the allowed bits
`(owner, group, other)`, in `rwx` order within each class. An
all-`false` `who` names all three classes. -/
def applyOp (allowed : Nat × Nat × Nat) (who : Bool × Bool × Bool)
    (op : Char) (perms : Bool × Bool × Bool) : Nat × Nat × Nat :=
  let all := !who.1 && !who.2.1 && !who.2.2
  (applyClassBits (all || who.1) allowed.1 op perms,
    applyClassBits (all || who.2.1) allowed.2.1 op perms,
    applyClassBits (all || who.2.2) allowed.2.2 op perms)

/-- Apply one clause's operations in order. -/
def applyClauseOps (allowed : Nat × Nat × Nat) (who : Bool × Bool × Bool)
    (ops : List (Char × Bool × Bool × Bool)) : Nat × Nat × Nat :=
  ops.foldl (fun acc op => applyOp acc who op.1 (op.2.1, op.2.2.1, op.2.2.2)) allowed

/-- Parse a symbolic mode: comma-separated clauses, each applied
in order to `allowed`. `none` when the mode is empty, ends with a
comma, or any clause is invalid. -/
def applySymbolicMode (allowed : Nat × Nat × Nat) (mode : String) : Option (Nat × Nat × Nat) :=
  match mode.toList with
  | [] => none
  | _ :: _ => go (mode.toList.length + 1) mode.toList allowed
where
  go : Nat → List Char → Nat × Nat × Nat → Option (Nat × Nat × Nat)
    | 0, _, _ => none
    | fuel + 1, [], acc => some acc
    | fuel + 1, c :: rest, acc =>
      let (clause, tail) := splitClause (c :: rest)
      match parseClause clause with
      | none => none
      | some (who, ops) =>
        let acc' := applyClauseOps acc who ops
        match tail with
        | [] => some acc'
        | ',' :: tail' =>
          match tail' with
          | [] => none
          | _ :: _ => go fuel tail' acc'
        | _ => none

/-- The three classes of a mask, in `rwx` order, as the allowed
bits `0o777` XOR the mask. -/
def allowedOf (mask : UInt32) : Nat × Nat × Nat :=
  let allowed := 0o777 ^^^ mask.toNat
  (allowed >>> 6 &&& 7, allowed >>> 3 &&& 7, allowed &&& 7)

/-- The mask whose allowed bits are the given classes. -/
def maskOf (allowed : Nat × Nat × Nat) : UInt32 :=
  (0o777 ^^^ ((allowed.1 <<< 6) ||| (allowed.2.1 <<< 3) ||| allowed.2.2)).toUInt32

/-- The four octal digits of a mask below `0o10000`, most
significant first. -/
def octalDigits (mask : UInt32) : List UInt8 :=
  let n := mask.toNat
  [((n >>> 9) % 8).toUInt8 + 48, ((n >>> 6) % 8).toUInt8 + 48,
    ((n >>> 3) % 8).toUInt8 + 48, (n % 8).toUInt8 + 48]

/-- The bytes of the symbolic form `u=…,g=…,o=…` of a mask. -/
def symbolicBytes (mask : UInt32) : List UInt8 :=
  let (u, g, o) := allowedOf mask
  let cls (bits : Nat) : List UInt8 :=
    (if bits &&& 4 != 0 then [114] else []) ++
      (if bits &&& 2 != 0 then [119] else []) ++
      (if bits &&& 1 != 0 then [120] else [])
  [117, 61] ++ cls u ++ [44, 103, 61] ++ cls g ++ [44, 111, 61] ++ cls o

/-- The query line for the given options and mask. -/
def umaskQueryBytes (opts : UmaskOpts) (mask : UInt32) : List UInt8 :=
  if opts.symbolic then
    (if opts.printAssign then "umask -S ".toList.map (·.toNat.toUInt8) else []) ++
      symbolicBytes mask ++ [10]
  else if opts.printAssign then
    "umask ".toList.map (·.toNat.toUInt8) ++ octalDigits mask ++ [10]
  else octalDigits mask ++ [10]

/-- A mode argument that is entirely octal digits and at most
`0o7777`, with its value, or `none`. -/
def octalMode? (s : String) : Option UInt32 :=
  match s.toList with
  | [] => none
  | _ :: _ =>
    match octalValue s.toList 0 with
    | some v => if v ≤ 0o7777 then some v.toUInt32 else none
    | none => none

/-- The current mask of the active process, or `none` when the
world has no entry for it. -/
def activeMask (w : World) : Option UInt32 :=
  (w.fs.procs.get w.pid).map (·.umask)

/-- Write the symbolic form of the mask in `w` to descriptor `1`;
the status is `0` on a successful write and `1` on a failed one.
`blocked` and `unsupported` outcomes fail closed with `none`. -/
def writeSymbolic (w : World) : Option (UInt8 × World) :=
  match activeMask w with
  | none => some (1, w)
  | some mask =>
    match writeAll w 1 (symbolicBytes mask ++ [10]) with
    | (.ok (), w') => some (0, w')
    | (.error _, w') => some (1, w')
    | _ => none

/-- Run `umask` in `w`: parse its options, then query or set the
mask and write any output to descriptor `1` with `writeAll`. A
set goes through `World.syscall (.umask …)`, so a missing process
reports `1` with the world unchanged, and a failed `-S` output
write reports `1` after the new mask has taken effect. An invalid
option reports `2` and an invalid mode `1`, both leaving the
world unchanged. `blocked` and `unsupported` outcomes fail closed
with `none`, as `runRedirs` does. -/
def runUmask (w : World) (args : List String) : Option (UInt8 × World) :=
  match parseUmaskOpts {} args with
  | .badOption => some (2, w)
  | .args opts rest =>
    match rest with
    | [] =>
      match activeMask w with
      | none => some (1, w)
      | some mask =>
        match writeAll w 1 (umaskQueryBytes opts mask) with
        | (.ok (), w') => some (0, w')
        | (.error _, w') => some (1, w')
        | _ => none
    | mode :: _ =>
      match octalMode? mode with
      | some v =>
        match w.syscall (.umask v) with
        | (.ok _, w') =>
          if opts.symbolic then writeSymbolic w' else some (0, w')
        | (.error _, _) => some (1, w)
        | _ => none
      | none =>
        match activeMask w with
        | none => some (1, w)
        | some mask =>
          match applySymbolicMode (allowedOf mask) mode with
          | none => some (1, w)
          | some allowed =>
            match w.syscall (.umask (maskOf allowed)) with
            | (.ok _, w') =>
              if opts.symbolic then writeSymbolic w' else some (0, w')
            | (.error _, _) => some (1, w)
            | _ => none

end BashLean.Semantics
