import BashLean.Semantics.Redirection

/-! # The `umask` builtin

`umask` is the `umask` syscall against the current process, in the
same shape as `cd`'s `chdir` and `echo`'s `write`: the mask lives
in the process state the OS model already carries, and file
creation consults it through `applyUmask`. Nothing here is specific
to a trace or a command name: the same functions run any `umask`
invocation.

The forms follow GNU Bash 5.2:

* A query prints the current mask as four octal digits, or, with
  `-S`, in symbolic `u=...,g=...,o=...` form, which names the
  *allowed* permissions (the complement of the mask within each
  class). `-p` prints an assignment line, `umask 0022` or
  `umask -S u=...,g=...,o=...`; `-p` alone with a mode argument
  sets the mask silently, as in Bash 5.2. A set with `-S` prints
  the new mask in symbolic form; a set without `-S` prints
  nothing.
* An octal mode must consist of octal digits and be at most `0o777`;
  leading zeros are allowed. A symbolic mode is a comma-separated
  list of `who op perms` clauses, where `who` is any combination of
  `u`, `g`, `o`, `a` (empty means all three, `a` means all three),
  `op` is `=`, `+` or `-`, and `perms` is any combination of `r`,
  `w`, `x` (empty allowed). `=` sets the named classes and leaves
  the others unchanged; `+` and `-` add or clear bits in the named
  classes. A non-octal mode without `-S` is parsed symbolically
  the same way. An invalid mode reports status `1` and leaves the
  mask unchanged.
* `-p` and `-S` may be clustered and repeated; a lone `-` ends
  option parsing and is a non-option argument, `--` ends option
  parsing and is consumed. An unknown option reports status `2`.
  Extra arguments after the first mode are ignored.

The `=` form applies each clause to the mask computed from the
clauses before it, as Bash 5.2 does: an empty `who` means all
three classes, and an `=` clause sets the named classes to the
complement of its permission bits while leaving unnamed classes
unchanged. The octal rendering is four digits, zero-padded.

The syscall path is `World.syscall (.umask …)`: the OS model
returns the previous mask and stores the new one masked to the
nine permission bits, so a missing current process reports
status `1`. A set goes through the syscall first and only then
prints, so a failed set never prints a mask. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- `umask`'s options after parsing. -/
structure UmaskOpts where
  printAssign : Bool := false
  symbolic    : Bool := false
deriving DecidableEq, Repr

/-- Parse one leading option cluster: nonempty, starting with
`-`, and every remaining character `p` or `S`. -/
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
cluster (including a lone `-`) ends parsing and stays an
argument. -/
def parseUmaskArgs (opts : UmaskOpts) : List String → UmaskOpts × List String
  | [] => (opts, [])
  | "--" :: rest => (opts, rest)
  | s :: rest =>
    match parseUmaskCluster opts s with
    | some opts' => parseUmaskArgs opts' rest
    | none => (opts, s :: rest)

/-- Whether the leading option arguments contain an unknown
option. Scanning stops at the first non-option argument (a lone
`-`, `--`, or anything not starting with `-`), because only
leading clusters are options; an option-shaped argument that is
not a valid `p`/`S` cluster reports status `2`. -/
def hasUnknownUmaskOption : List String → Bool
  | [] => false
  | s :: rest =>
    if s == "--" || s == "-" || !s.startsWith "-" then false
    else if (parseUmaskCluster {} s).isSome then hasUnknownUmaskOption rest
    else true

/-- The value of an octal digit character, or `none`. -/
def octalDigit? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 55 then some (c.toNat - 48) else none

/-- The value of a nonempty string of octal digits, or `none`
when it is empty, contains a non-digit, or exceeds `0o777`. -/
def parseOctalMode? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | _ =>
    match s.toList.foldl (fun acc c =>
        match acc, octalDigit? c with
        | some n, some v => some (n * 8 + v)
        | _, _ => none) (some 0) with
    | some n => if n ≤ 511 then some n else none
    | none => none

/-- The permission bits named by a `perms` string: `r` is `4`,
`w` is `2`, `x` is `1`, and `X` is `1` as well (`X` means
execute only when some file already has it, which a mask has
no file to test against, so it sets the execute bit
unconditionally). Combined by union. `none` when a character
is not one of `r`, `w`, `x`, `X`. -/
def permBits? : List Char → Option Nat
  | [] => some 0
  | c :: rest =>
    match c with
    | 'r' => (permBits? rest).map (4 ||| ·)
    | 'w' => (permBits? rest).map (2 ||| ·)
    | 'x' => (permBits? rest).map (1 ||| ·)
    | 'X' => (permBits? rest).map (1 ||| ·)
    | _ => none

/-- The classes named by a nonempty `who` string: `u`, `g`, `o`
and `a` (all three). Returns the triple of booleans for user,
group and other, marking only the classes the string names. An
empty `who` returns all `false`; the caller treats it as all
three. `none` when a character is not one of `u`, `g`, `o`, `a`. -/
def whoClasses? : List Char → Option (Bool × Bool × Bool)
  | [] => some (false, false, false)
  | c :: rest =>
    match whoClasses? rest with
    | some (u, g, o) =>
      match c with
      | 'u' => some (true, g, o)
      | 'g' => some (u, true, o)
      | 'o' => some (u, g, true)
      | 'a' => some (true, true, true)
      | _ => none
    | none => none

/-- Split a clause into its `who` prefix, its operator and its
`perms` suffix, at the first of `=`, `+`, `-`. `none` when the
clause has no operator. -/
def splitClause : List Char → Option (List Char × Char × List Char)
  | [] => none
  | c :: rest =>
    if c == '=' || c == '+' || c == '-' then some ([], c, rest)
    else match splitClause rest with
    | some (who, op, perms) => some (c :: who, op, perms)
    | none => none

/-- Apply one `who op perms` clause to the mask `m` (a value at
most `511`). The three classes are shifted into place: `u` at
bits 6–8, `g` at bits 3–5, `o` at bits 0–2. For `=`, each named
class becomes the complement of the permission bits within its
triplet, and unnamed classes are unchanged; for `+` and `-`, the
named classes gain or lose the permission bits. Returns `none`
when the clause has no operator, an empty `who` followed by no
operator, an invalid `who` character, or an invalid permission
character. -/
def applyUmaskClause (m : Nat) (clause : String) : Option Nat :=
  match splitClause clause.toList with
  | some (who, op, perms) =>
    match whoClasses? who, permBits? perms with
    | some (u, g, o), some bits =>
      -- An empty `who` names all three classes.
      let u := u || who.isEmpty
      let g := g || who.isEmpty
      let o := o || who.isEmpty
      match op with
      | '=' =>
        some ((((if u then 7 ^^^ bits else (m >>> 6) &&& 7) <<< 6) |||
          ((if g then 7 ^^^ bits else (m >>> 3) &&& 7) <<< 3)) |||
          (if o then 7 ^^^ bits else m &&& 7))
      | '+' =>
        some ((((if u then ((m >>> 6) &&& 7) &&& (7 ^^^ bits) else (m >>> 6) &&& 7) <<< 6) |||
          ((if g then ((m >>> 3) &&& 7) &&& (7 ^^^ bits) else (m >>> 3) &&& 7) <<< 3)) |||
          (if o then (m &&& 7) &&& (7 ^^^ bits) else m &&& 7))
      | '-' =>
        some ((((if u then ((m >>> 6) &&& 7) ||| bits else (m >>> 6) &&& 7) <<< 6) |||
          ((if g then ((m >>> 3) &&& 7) ||| bits else (m >>> 3) &&& 7) <<< 3)) |||
          (if o then (m &&& 7) ||| bits else m &&& 7))
      | _ => none
    | _, _ => none
  | none => none

/-- Apply a comma-separated symbolic mode to the mask `m`, one
clause at a time, threading the mask. `none` when any clause is
invalid; the caller's mask is then unchanged. -/
def applySymbolicMode (m : Nat) (s : String) : Option Nat :=
  (splitChar ',' s).foldl (fun acc clause =>
    match acc with
    | some m' => applyUmaskClause m' clause
    | none => none) (some m)

/-- Read the current mask of the current process, or `none` when
the process table has no such process. -/
def currentUmask? (w : World) : Option Nat :=
  match w.fs.procs.get w.pid with
  | some proc => some proc.umask.toNat
  | none => none

/-- The four-digit octal rendering of a mask, zero-padded:
`0o022` renders as `0022`. The mask is taken modulo `512`, so
the rendering is always four digits. -/
def umaskOctalString (m : Nat) : String :=
  let n := m % 512
  let digit (v : Nat) : String := String.ofList [Char.ofNat (48 + v)]
  digit 0 ++ digit (n / 64) ++ digit ((n / 8) % 8) ++ digit (n % 8)

/-- The symbolic rendering of a mask: the allowed permissions in
each class, as `u=...,g=...,o=...`. -/
def umaskSymbolicString (m : Nat) : String :=
  let cls (bits : Nat) : String :=
    (if bits &&& 4 ≠ 0 then "r" else "") ++
    (if bits &&& 2 ≠ 0 then "w" else "") ++
    (if bits &&& 1 ≠ 0 then "x" else "")
  let allowed (shift : Nat) : String := cls (7 ^^^ ((m >>> shift) &&& 7))
  "u=" ++ allowed 6 ++ ",g=" ++ allowed 3 ++ ",o=" ++ allowed 0

/-- The line a query prints for `m`: the `-p` assignment form
when `printAssign` holds, the symbolic form when `symbolic`
holds (with the assignment prefix `umask -S ` when `printAssign`
also holds), and the plain four-digit octal otherwise. -/
def umaskQueryLine (opts : UmaskOpts) (m : Nat) : String :=
  if opts.symbolic then
    if opts.printAssign then "umask -S " ++ umaskSymbolicString m
    else umaskSymbolicString m
  else if opts.printAssign then "umask " ++ umaskOctalString m
  else umaskOctalString m

/-- Write a query line to descriptor `1`. A failed write reports
`1` and keeps the world the write left; a successful write
reports `0`. -/
def writeUmaskLine (w : World) (line : String) : Option (UInt8 × World) :=
  match writeAll w 1 (line ++ "\n").toUTF8.toList with
  | (.ok (), w') => some (0, w')
  | (.error _, w') => some (1, w')
  | _ => none

/-- Run `umask` in `w`. Option parsing failures report `2` with
the world unchanged. A query reads the current mask and prints
it. A lone `-` reports `0` with the mask unchanged. A set parses
the mode (octal first, symbolic when not octal), applies it
through the `umask` syscall, and prints the new mask in symbolic
form when `-S` was given; an invalid mode or a failed syscall
reports `1` with the mask unchanged. Extra arguments after the
first mode are ignored. -/
def runUmask (w : World) (args : List String) : Option (UInt8 × World) :=
  if hasUnknownUmaskOption args then some (2, w)
  else
    let (opts, rest) := parseUmaskArgs {} args
    match rest with
    | [] =>
      match currentUmask? w with
      | some m => writeUmaskLine w (umaskQueryLine opts m)
      | none => some (1, w)
    | "-" :: _ => some (0, w)
    | mode :: _ =>
      match parseOctalMode? mode with
      | some n =>
        match w.syscall (.umask n.toUInt32) with
        | (.ok _, w') =>
          if opts.symbolic then
            match currentUmask? w' with
            | some m => writeUmaskLine w' (umaskSymbolicString m)
            | none => some (1, w')
          else some (0, w')
        | (.error _, _) => some (1, w)
        | _ => none
      | none =>
        match currentUmask? w with
        | some m =>
          match applySymbolicMode m mode with
          | some n =>
            match w.syscall (.umask n.toUInt32) with
            | (.ok _, w') =>
              if opts.symbolic then
                match currentUmask? w' with
                | some m' => writeUmaskLine w' (umaskSymbolicString m')
                | none => some (1, w')
              else some (0, w')
            | (.error _, _) => some (1, w)
            | _ => none
          | none => some (1, w)
        | none => some (1, w)

/-- Keep the current process's umask `after`'s syscall set and
restore every other process-local field (descriptor table,
credentials, cwd) from `before`. A redirection sets up a
temporary descriptor table, so a `umask` set keeps its new mask
while the redirection's descriptor changes are restored, as with
`restoreShellWorld` but for the one field a `umask` owns. -/
def restoreUmaskWorld (before after : World) : World :=
  match before.fs.procs.get before.pid, after.fs.procs.get after.pid with
  | some p, some q => { after with fs := after.fs.setProc after.pid { p with umask := q.umask } }
  | _, _ => after

end BashLean.Semantics
