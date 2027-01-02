import BashLean.Semantics.Redirection

/-! # The `cd` and `pwd` builtins

`cd` is the verified `chdir` syscall against the current process, and
`pwd` names the current working directory inode. Both ride the same
OS machinery every other command uses: `cd` through
`World.syscall (.chdir …)`, `pwd` through `writeAll` on descriptor
`1`, so a redirection such as `pwd > file` captures its output.

Only the forms whose Bash 5.2 meaning is already determined by that
state are modelled. `cd` takes exactly one argument; no argument,
`cd -`, options, more than one argument and a leading `~` reject,
because `OLDPWD`, the logical/physical distinction and the home
directory are not tracked. A failed `chdir` (nonexistent path,
non-directory, permission error) reports status `1` and leaves the
world as the syscall left it, since a failed `chdir` does not move
the process. `pwd` takes no arguments, or the `-L` / `-P` options,
which name the same single path in a filesystem whose directories
have one stored parent each; any other argument reports `2`, as in
Bash 5.2. The `PWD` and `OLDPWD` variables are not tracked by `Env`,
so neither builtin updates them. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- The absolute name of `ino` in `fs`, walking stored directory
parents up to the root: `"/"` for the root, `"/a/b"` below it. `none`
when `ino` does not name a directory or a stored parent is missing.
Fuel bounds the parent walk: a stored parent cycle (which a
well-formed filesystem forbids) fails closed instead of looping. -/
def cwdPath (fs : FSState) : Nat → InodeId → Option String
  | 0, _ => none
  | _fuel + 1, 0 => some "/"
  | fuel + 1, ino =>
    match fs.inodes.get ino with
    | some ⟨.dir, _, _, _, .dir (some parent) _, _, _, _, _⟩ =>
      match cwdPath fs fuel parent with
      | some base =>
        match fs.inodes.get parent with
        | some ⟨.dir, _, _, _, .dir _ entries, _, _, _, _⟩ =>
          match entries.find? (fun p => p.2 == ino) with
          | some (name, _) => some (if base == "/" then "/" ++ name else base ++ "/" ++ name)
          | none => none
        | _ => none
      | none => none
    | _ => none

/-- The absolute name of `ino`, with fuel from the number of inodes:
a parent walk can visit each inode at most once in a well-formed
filesystem, so that many steps always reach the root. -/
def cwdName (fs : FSState) (ino : InodeId) : Option String :=
  cwdPath fs fs.inodes.length ino

/-- Run `cd` with one expanded argument: the OS `chdir` syscall. A
successful change keeps the post-`chdir` world, so the new cwd
survives; a failure reports status `1` with the world unchanged.
Options, a missing or repeated argument, and a leading `~` reject. -/
def runCd (w : World) (args : List String) : Option (UInt8 × World) :=
  match args with
  | [path] =>
    if path.startsWith "~" || path == "-" then none
    else
      match w.syscall (.chdir path) with
      | (.ok _, w') => some (0, w')
      | (.error _, _) => some (1, w)
      | (.blocked, _) => none
      | (.unsupported _, _) => none
  | _ => none

/-- Keep the cwd `after`'s process reached and restore every other
process-local field (the descriptor table, credentials, umask) from
`before`. A redirection sets up a temporary descriptor table, so a
`cd` keeps its new cwd while the redirection's descriptor changes
are restored, as with `restoreShellWorld` but for the one field a
`cd` owns. -/
def restoreCwdWorld (before after : World) : World :=
  match before.fs.procs.get before.pid, after.fs.procs.get after.pid with
  | some p, some q => { after with fs := after.fs.setProc after.pid { p with cwd := q.cwd } }
  | _, _ => after

/-- Does `args` name the bare `pwd` form, including `-L` and `-P`,
which coincide in this filesystem? -/
def pwdNoArgs (args : List String) : Bool :=
  args == [] || args == ["-L"] || args == ["-P"]

/-- Run `pwd` with no arguments (or `-L` / `-P`): write the absolute
name of the current working directory, plus a newline, to descriptor
`1`. The write goes through the OS syscall, so a redirection captures
it. Any other argument reports `2`, as in Bash 5.2; a cwd that no
longer names a directory, or a write that does not complete in full,
fails closed. -/
def runPwd (w : World) (args : List String) : Option (UInt8 × World) :=
  if pwdNoArgs args then
    match w.fs.procs.get w.pid with
    | some proc =>
      match cwdName w.fs proc.cwd with
      | some path =>
        match writeAll w 1 (path ++ "\n").toUTF8.toList with
        | (.ok (), w') => some (0, w')
        | _ => none
      | none => none
    | none => none
  else some (2, w)

end BashLean.Semantics
