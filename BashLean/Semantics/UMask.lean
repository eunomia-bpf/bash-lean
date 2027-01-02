import BashLean.Semantics.Redirection

/-! # The `umask` builtin

`umask` is modelled over the process mask the OS model already
carries, through the `umask` syscall on the current process, so a
later file creation sees the new mask through the existing
`applyUmask` path. A successful query or set writes through the
same descriptor `1` as `echo`, so redirections set up before the
builtin capture its output. Nothing here is specific to a trace or
to one invocation: the same functions run any `umask` call.

Querying prints the current mask as four octal digits, or, with
`-S`, in symbolic form `u=...,g=...,o=...` showing the permission
bits the mask leaves open. `-p` prefixes an assignment line
(`umask 0022` or `umask -S ...`). `-p` and `-S` may be clustered
(`-pS`, `-Sp`) and repeated; a lone `-` is a non-option argument
that ends option parsing, and `--` ends option parsing and is
consumed. An unknown option reports `2` and prints nothing.

A mode argument is tried as an octal number first: every character
must be an octal digit and the value at most `0o777` (leading
zeros allowed). Otherwise it is parsed symbolically, with or
without `-S`: comma-separated clauses of a `who` (any combination
of `u`, `g`, `o`, `a`; empty means all three), then one or more
`op perms` pairs, `op` one of `=`, `+`, `-` and `perms` any
combination of `r`, `w`, `x` (possibly empty). The `perms` name
the permission bits the mask leaves open, so `=` sets the named
classes to the complement of `perms` and leaves the others
unchanged, `+` opens the listed bits and `-` closes them. An
argument that is neither a valid octal number nor a valid
symbolic mode reports `1` and leaves the mask unchanged. Extra
arguments after the first mode are ignored, as in Bash 5.2. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- `umask`'s options after parsing: whether to print an assignment
line (`-p`) and whether to use symbolic form (`-S`). -/
structure UMaskOpts where
  printAssign : Bool := false
  symbolic : Bool := false
deriving DecidableEq, Repr

/-- Parse one leading option cluster: nonempty, starting with `-`,
and every remaining character `p` or `S`. Repeated flags are
idempotent. -/
def parseUMaskCluster (opts : UMaskOpts) (s : String) : Option UMaskOpts :=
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
cluster — including a lone `-` — ends it and stays an argument.
An unknown option cluster reports `none`, so the caller can
report `2`. -/
def parseUMaskArgs (opts : UMaskOpts) : List String → Option (UMaskOpts × List String)
  | [] => some (opts, [])
  | "--" :: rest => some (opts, rest)
  | s :: rest =>
    if s.startsWith "-" ∧ s.length > 1 then
      match parseUMaskCluster opts s with
      | some opts' => parseUMaskArgs opts' rest
      | none => none
    else some (opts, s :: rest)

/-- The value of a nonempty string of octal digits, or `none` when
it is empty or contains a non-octal digit. Leading zeros do not
change the value. -/
def octalDigitsValue? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | _ => s.toList.foldl (fun acc c =>
      match acc with
      | some n => if 48 ≤ c.toNat ∧ c.toNat ≤ 55 then some (n * 8 + c.toNat - 48) else none
      | none => none) (some 0)

/-- The shift of one permission class. -/
def classShift : Char → Option Nat
  | 'u' => some 6
  | 'g' => some 3
  | 'o' => some 0
  | _ => none

/-- The bit of a permission letter inside its class, or `none`. -/
def permBit : Char → Option Nat
  | 'r' => some 4
  | 'w' => some 2
  | 'x' => some 1
  | _ => none

/-- Whether `c` is a `who` letter. `a` means all three classes. -/
def isWhoChar (c : Char) : Bool :=
  c == 'u' || c == 'g' || c == 'o' || c == 'a'

/-- Whether `c` is a permission letter. -/
def isPermChar (c : Char) : Bool :=
  c == 'r' || c == 'w' || c == 'x'

/-- The classes a `who` string names: `u`, `g` and `o` in that
order, with `a` contributing all three and an empty `who` meaning
all three. Duplicate letters collapse. -/
def whoClasses (s : String) : List Char :=
  if s.isEmpty then ['u', 'g', 'o']
  else (if s.toList.contains 'u' || s.toList.contains 'a' then ['u'] else [])
    ++ (if s.toList.contains 'g' || s.toList.contains 'a' then ['g'] else [])
    ++ (if s.toList.contains 'o' || s.toList.contains 'a' then ['o'] else [])

/-- The permission bits named by a `perms` string, in a class. -/
def permsBits (perms : String) : Nat :=
  perms.toList.foldl (fun acc c => acc + (permBit c).getD 0) 0

/-- Apply one `op perms` pair to the mask's permission classes.
`perms` names the bits the mask leaves open: `=` sets the named
classes to the complement of `perms`, `+` opens the listed bits
and `-` closes them. Bits outside the named classes are
unchanged. -/
def applyClauseOp (mask : Nat) (classes : List Char) (op : Char) (perms : String) : Nat :=
  classes.foldl (fun m cl =>
    let bits := permsBits perms
    let shift := (classShift cl).getD 0
    match op with
    | '=' => (m - (m &&& (7 * 2 ^ shift))) + (7 - bits) * 2 ^ shift
    | '+' => m - (m &&& (bits * 2 ^ shift))
    | '-' => m ||| bits * 2 ^ shift
    | _ => m) mask

/-- One `op perms` pair, then any further pairs. Fuel bounds the
recursion by the remaining characters: each step consumes at
least the operator character. -/
def parseClauseGo (fuel : Nat) (classes : List Char) (cs : List Char) (m : Nat) :
    Option (Nat × List Char) :=
  match fuel, cs with
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, op :: perms =>
    if op == '=' || op == '+' || op == '-' then
      let (ps, rest') := perms.span isPermChar
      match parseClauseGo fuel classes rest' (applyClauseOp m classes op (String.ofList ps)) with
      | some (m', rest'') => some (m', rest'')
      | none => some (applyClauseOp m classes op (String.ofList ps), rest')
    else none

/-- Parse one clause of the remaining character list: a `who`, then
one or more `op perms` pairs, returning the new mask and the
unconsumed characters, or `none` on any malformed part. The pairs
stop at the first character that is not an operator; the caller
expects a comma or the end there. -/
def parseClause (cs : List Char) (mask : Nat) : Option (Nat × List Char) :=
  let (who, rest) := cs.span isWhoChar
  parseClauseGo rest.length (whoClasses (String.ofList who)) rest mask

/-- Parse a symbolic mode against the current mask: comma-separated
clauses, each applied in order. An empty argument, an empty clause,
or any malformed character reports `none`. -/
def parseSymbolicMask (mask : Nat) (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | _ =>
    let rec go : Nat → List Char → Nat → Option Nat
      | 0, _, _ => none
      | _ + 1, [], _ => none
      | fuel + 1, cs, m =>
        match parseClause cs m with
        | none => none
        | some (m', []) => some m'
        | some (m', ',' :: rest) => go fuel rest m'
        | some (_, _) => none
    go s.toList.length s.toList mask

/-- The mask a mode argument selects, or `none` when it is neither
a valid octal number (at most `0o777`) nor a valid symbolic mode
applied to the current mask. -/
def parseUMaskMode (mask : Nat) (s : String) : Option Nat :=
  match octalDigitsValue? s with
  | some v => if v ≤ 0o777 then some v else parseSymbolicMask mask s
  | none => parseSymbolicMask mask s

/-- The character for an octal digit. -/
def octalDigitChar (d : Nat) : Char := Char.ofNat (48 + d)

/-- `octalDigitChar d` reads back as `48 + d` for an octal digit. -/
theorem octalDigitChar_toNat (d : Nat) (h : d ≤ 7) :
    (octalDigitChar d).toNat = 48 + d := by
  unfold octalDigitChar
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | _ + 8 => omega

/-- Four octal digits for a mask, zero-padded. -/
def octalDigits (v : Nat) : String :=
  String.ofList [octalDigitChar (v / 0o1000 % 8), octalDigitChar (v / 0o0100 % 8),
    octalDigitChar (v / 0o0010 % 8), octalDigitChar (v % 8)]

/-- Reading four octal digit characters back gives the value they
fold to. -/
theorem octalDigitsValue?_four (a b c d : Char)
    (ha : 48 ≤ a.toNat ∧ a.toNat ≤ 55) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 55)
    (hc : 48 ≤ c.toNat ∧ c.toNat ≤ 55) (hd : 48 ≤ d.toNat ∧ d.toNat ≤ 55) :
    octalDigitsValue? (String.ofList [a, b, c, d]) =
      some ((((a.toNat - 48) * 8 + (b.toNat - 48)) * 8 + (c.toNat - 48)) * 8 + (d.toNat - 48)) := by
  unfold octalDigitsValue?
  simp only [String.toList_ofList, List.foldl, ha, hb, hc, hd]
  simp
  omega

/-- The four digits of a mask at most `0o7777` read back as the
mask. -/
theorem octalDigits_digitsValue (v : Nat) (h : v ≤ 0o7777) :
    octalDigitsValue? (octalDigits v) = some v := by
  have h1 : v / 0o1000 % 8 ≤ 7 := by omega
  have h2 : v / 0o0100 % 8 ≤ 7 := by omega
  have h3 : v / 0o0010 % 8 ≤ 7 := by omega
  have h4 : v % 8 ≤ 7 := by omega
  have d1 : (octalDigitChar (v / 0o1000 % 8)).toNat = 48 + v / 0o1000 % 8 :=
    octalDigitChar_toNat _ h1
  have d2 : (octalDigitChar (v / 0o0100 % 8)).toNat = 48 + v / 0o0100 % 8 :=
    octalDigitChar_toNat _ h2
  have d3 : (octalDigitChar (v / 0o0010 % 8)).toNat = 48 + v / 0o0010 % 8 :=
    octalDigitChar_toNat _ h3
  have d4 : (octalDigitChar (v % 8)).toNat = 48 + v % 8 :=
    octalDigitChar_toNat _ h4
  unfold octalDigits
  rw [octalDigitsValue?_four _ _ _ _
    ⟨by rw [d1]; omega, by rw [d1]; omega⟩
    ⟨by rw [d2]; omega, by rw [d2]; omega⟩
    ⟨by rw [d3]; omega, by rw [d3]; omega⟩
    ⟨by rw [d4]; omega, by rw [d4]; omega⟩]
  simp only [d1, d2, d3, d4]
  have hd1 : 512 * (v / 512) + v % 512 = v := Nat.div_add_mod v 512
  have hd2 : 64 * (v % 512 / 64) + v % 512 % 64 = v % 512 := Nat.div_add_mod _ _
  have hd3 : 8 * (v % 512 % 64 / 8) + v % 512 % 64 % 8 = v % 512 % 64 := Nat.div_add_mod _ _
  have hdig1 : v / 512 % 8 = v / 512 := Nat.mod_eq_of_lt (by omega)
  have hdig2 : v / 64 % 8 = v % 512 / 64 := by omega
  have hdig3 : v / 8 % 8 = v % 512 % 64 / 8 := by omega
  have hdig4 : v % 8 = v % 512 % 64 % 8 := by omega
  rw [hdig1, hdig2, hdig3, hdig4]
  have e1 : 48 + v / 512 - 48 = v / 512 := by omega
  have e2 : 48 + v % 512 / 64 - 48 = v % 512 / 64 := by omega
  have e3 : 48 + v % 512 % 64 / 8 - 48 = v % 512 % 64 / 8 := by omega
  have e4 : 48 + v % 512 % 64 % 8 - 48 = v % 512 % 64 % 8 := by omega
  rw [e1, e2, e3, e4]
  congr 1
  omega

/-- The permission bits a mask leaves open in one class, as a
letter string in `r`, `w`, `x` order. -/
def classPermString (mask : Nat) (cl : Char) : String :=
  String.ofList ((if (mask >>> (classShift cl).getD 0) &&& 4 == 0 then ['r'] else [])
    ++ (if (mask >>> (classShift cl).getD 0) &&& 2 == 0 then ['w'] else [])
    ++ (if (mask >>> (classShift cl).getD 0) &&& 1 == 0 then ['x'] else []))

/-- Symbolic form: `u=...,g=...,o=...`, showing the bits the mask
leaves open. -/
def symbolicMask (mask : Nat) : String :=
  s!"u={classPermString mask 'u'},g={classPermString mask 'g'},o={classPermString mask 'o'}"

/-- The query line for a mask, in octal or symbolic form, with the
assignment prefix when `-p` is set. -/
def umaskQueryLine (opts : UMaskOpts) (mask : Nat) : String :=
  let body := if opts.symbolic then symbolicMask mask else octalDigits mask
  if opts.printAssign then
    if opts.symbolic then s!"umask -S {body}" else s!"umask {body}"
  else body

/-- Write a query line plus its newline to descriptor `1`. A failed
write reports `1` and keeps the world the write left; `blocked`
and `unsupported` outcomes fail closed with `none`, as `runEcho`
does. -/
def writeUMaskQuery (w : World) (opts : UMaskOpts) (mask : Nat) :
    Option (UInt8 × World) :=
  match writeAll w 1 (((umaskQueryLine opts mask).toList.map fun c => c.toNat.toUInt8) ++ [10]) with
  | (.ok (), w') => some (0, w')
  | (.error _, w') => some (1, w')
  | _ => none

/-- Run `umask` in `w`. A query reads the current process's mask
and writes the query line; a set first validates the mode against
the current mask, then applies it through the `umask` syscall.
An invalid mode, an unknown option, or a missing process reports
without touching the world, as the syscall's failure does. -/
def runUMask (w : World) (args : List String) : Option (UInt8 × World) :=
  match parseUMaskArgs {} args with
  | none => some (2, w)
  | some (opts, rest) =>
    match w.fs.procs.get w.pid with
    | none => some (1, w)
    | some proc =>
      match rest with
      | [] => writeUMaskQuery w opts proc.umask.toNat
      | mode :: _ =>
        match parseUMaskMode proc.umask.toNat mode with
        | none => some (1, w)
        | some v =>
          match w.syscall (.umask v.toUInt32) with
          | (.ok _, w') => some (0, w')
          | (.error _, _) => some (1, w)
          | _ => none

/-- Restore a `umask` command's world like `restoreShellWorld`,
except that the current process's mask from `after` carries back
into `before`'s process entry: the syscall's effect is the
command's whole point, while its descriptor table stays the
pre-command one. -/
def restoreUMaskWorld (before after : World) : World :=
  match before.fs.procs.get before.pid, after.fs.procs.get after.pid with
  | some p, some q => { restoreShellWorld before after with
        fs := (restoreShellWorld before after).fs.setProc before.pid { p with umask := q.umask } }
  | _, _ => restoreShellWorld before after

/-- The mask of the current process after a `umask` command is the
mask the command left, over the pre-command process entry. -/
theorem restoreUMaskWorld_proc {before after : World} {p q : ProcState}
    (hb : before.fs.procs.get before.pid = some p)
    (ha : after.fs.procs.get after.pid = some q) :
    (restoreUMaskWorld before after).fs.procs.get before.pid =
      some { p with umask := q.umask } := by
  simp [restoreUMaskWorld, hb, ha, FSState.setProc, AssocMap.get_set_eq]

/-- A `umask` command keeps the post-command shared filesystem. -/
theorem restoreUMaskWorld_sharedFs {before after : World} :
    (restoreUMaskWorld before after).fs.inodes = after.fs.inodes ∧
      (restoreUMaskWorld before after).fs.openFiles = after.fs.openFiles ∧
      (restoreUMaskWorld before after).fs.nextIno = after.fs.nextIno ∧
      (restoreUMaskWorld before after).fs.nextOfd = after.fs.nextOfd ∧
      (restoreUMaskWorld before after).fs.nextFd = after.fs.nextFd ∧
      (restoreUMaskWorld before after).fs.clock = after.fs.clock := by
  cases h1 : before.fs.procs.get before.pid <;> cases h2 : after.fs.procs.get after.pid <;>
    simp only [restoreUMaskWorld, h1, h2, restoreShellWorld, FSState.setProc, and_self]

end BashLean.Semantics
