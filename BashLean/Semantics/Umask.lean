import BashLean.Semantics.Redirection

/-! # The `umask` builtin

`umask` is a process-local form of the `umask` syscall: with no
argument it prints the current mask, with an octal argument it
sets the mask and prints the previous one. Both directions go
through `World.syscall (.umask …)`, the same `PosixFS` evaluator
that file creation uses to apply the mask, so the mask a builtin
sets is the mask `applyUmask` reads. Nothing here is specific to
a trace or a command name: the same functions run any `umask`
invocation.

Option parsing follows Bash 5.2: `-S` and `-p` may be given in
any order, combined, and before the mode; a cluster containing
any other letter is an invalid option and reports `2`. A mode is
an octal numeral of at most four digits whose value fits in
`0o7777`; an empty mode, a digit `8` or `9`, or a value above
`0o7777` reports `1` and leaves the mask unchanged. Extra
arguments are ignored, as Bash 5.2 ignores them. Symbolic modes
are not modelled: a mode that is not an octal numeral fails
closed with `none`, as does a `blocked` or `unsupported`
syscall outcome. Querying a world whose process table has no
entry for its pid also fails closed: the OS model reports an
error, and the builtin returns `none` rather than inventing a
mask.
-/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- Read one octal digit character, or `none`. -/
def octalDigit? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 55 then some (c.toNat - 48) else none

/-- Parse a mode argument as an octal numeral: nonempty, at most
four digits, and of value at most `0o7777` (`4095` decimal).
A digit `8` or `9` is not an octal digit. The OS model's
`umask` syscall keeps only the `0o0777` bits of the mask
(`Mode.RWX_MASK`), so a mode above `0o777` is accepted and
stored as its `0o0777` part. -/
def parseOctalMode (s : String) : Option UInt32 :=
  match s.toList with
  | [] => none
  | cs =>
    if cs.length > 4 then none
    else
      let vals := cs.mapM octalDigit?
      match vals with
      | none => none
      | some ds =>
        let v := ds.foldl (fun acc d => acc * 8 + d) 0
        if v ≤ 4095 then some v.toUInt32 else none

/-- Whether `s` is a `umask` option cluster: `-` followed by a
nonempty run of `S` and `p` only. `-` alone is not a cluster. -/
def isUmaskCluster (s : String) : Bool :=
  match s.toList with
  | '-' :: rest => !rest.isEmpty && rest.all (fun c => c == 'S' || c == 'p')
  | _ => false

/-- Walk leading `umask` options, accumulating the `-S` and `-p`
flags. Returns `none` when a leading argument starts with `-`
but is not an `S`/`p` cluster: Bash reports status `2` for an
invalid option. -/
def parseUmaskArgsAux (sym sh : Bool) : List String → Option (Bool × Bool × List String)
  | [] => some (sym, sh, [])
  | s :: rest =>
    if isUmaskCluster s then
      parseUmaskArgsAux (sym || s.toList.any (· == 'S')) (sh || s.toList.any (· == 'p')) rest
    else if s.startsWith "-" then none
    else some (sym, sh, s :: rest)

/-- Split leading `umask` options from the remaining arguments. -/
def parseUmaskArgs (args : List String) : Option (Bool × Bool × List String) :=
  parseUmaskArgsAux false false args

/-- The four-digit octal rendering of a mask, zero-padded, as
Bash prints it without `-S` or with `-p`. -/
def octalDigits (n : Nat) : List Char :=
  let d := fun m => Char.ofNat (48 + (m % 8))
  [d (n / 512 % 8), d (n / 64 % 8), d (n / 8 % 8), d (n % 8)]

def octalString (n : Nat) : String := String.ofList (octalDigits n)

/-- Render one class of a mask symbolically: a permitted bit
keeps its letter, and a set mask bit is omitted. A mask bit
for value `b` is set exactly when `m % (2 * b) ≥ b`. -/
def umaskClass (pre : String) (m : Nat) (bits : List (Char × Nat)) : String :=
  pre ++ String.ofList (bits.filterMap fun (c, b) =>
    if m % (2 * b) < b then some c else none)

/-- Render a mask symbolically, as `umask -S` prints it: the
permitted bits of each class, `u=`/`g=`/`o=` joined by commas.
A mask bit clears the corresponding permitted bit, so the
rendering is the complement of the mask within `0o777`. -/
def symbolicUmask (m : Nat) : String :=
  umaskClass "u=" m [('r', 256), ('w', 128), ('x', 64)] ++ "," ++
  umaskClass "g=" m [('r', 32), ('w', 16), ('x', 8)] ++ "," ++
  umaskClass "o=" m [('r', 4), ('w', 2), ('x', 1)]

/-- Render a mask the way `umask` prints it: `-S` first, then
`-p`, then the plain four-digit octal form. A set given both
flags prints symbolically, as Bash 5.2 does. -/
def renderUmask (sym sh : Bool) (m : Nat) : String :=
  if sym then symbolicUmask m
  else if sh then "umask " ++ octalString m
  else octalString m

/-- Read the current mask of the world's process. A process
table with no entry for the world's pid fails closed. -/
def currentUmask (w : World) : Option UInt32 :=
  match w.fs.procs.get w.pid with
  | some proc => some proc.umask
  | none => none

/-- Print a rendered mask on descriptor `1` through `writeAll`,
the same descriptor-1 path `echo` uses. A failed write reports
`1` and keeps the world `writeAll` left; a successful write
reports `0`; `blocked` and `unsupported` outcomes fail closed
with `none`. -/
def printUmask (w : World) (sym sh : Bool) (m : Nat) :
    Option (UInt8 × World) :=
  match writeAll w 1 ((renderUmask sym sh m).toUTF8.toList ++ [10]) with
  | (.ok (), w') => some (0, w')
  | (.error _, w') => some (1, w')
  | _ => none

/-- Run `umask` in `w`. Without a mode, the current mask is
printed. With a mode, the syscall sets the mask: Bash prints
nothing for a plain set or with `-p`, but prints the new
mask symbolically when `-S` is given. A bad mode reports `1` and leaves the world
unchanged; an invalid option reports `2`. Printed output goes
through `writeAll w 1`, the same descriptor-1 path `echo`
uses, so redirections set up before the builtin capture it
and a closed descriptor `1` reports `1` after the syscall.
`blocked` and `unsupported` syscall outcomes fail closed. -/
def runUmask (w : World) (args : List String) : Option (UInt8 × World) :=
  match parseUmaskArgs args with
  | none => some (2, w)
  | some (sym, sh, rest) =>
    match rest with
    | mode :: _ =>
      match parseOctalMode mode with
      | none => some (1, w)
      | some m =>
        match w.syscall (.umask m) with
        | (.ok (.okNat _old), w') =>
          if sym then printUmask w' true false (m.toNat &&& 511)
          else some (0, w')
        | _ => none
    | [] =>
      match currentUmask w with
      | none => none
      | some m => printUmask w sym sh m.toNat

/-- The world after a `umask` command, keeping the new mask in
the process table. `restoreShellWorld` restores the whole
pre-command process table, which would undo a `umask` set, so
the `umask` arm of `evalSimple` restores everything but the
current process's mask: the descriptor changes of a
redirection never leak back, but the mask does, as in Bash. -/
def restoreUmaskWorld (before after : World) : World :=
  match after.fs.procs.get after.pid with
  | some proc =>
    { restoreShellWorld before after with
      fs := { (restoreShellWorld before after).fs with
        procs := (restoreShellWorld before after).fs.procs.set after.pid proc } }
  | none => restoreShellWorld before after

end BashLean.Semantics
