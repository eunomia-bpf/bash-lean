import BashLean.OS.Step
import BashLean.Semantics.SimpleCommand
import BashLean.Semantics.ExitFlow
import BashLean.Parser.Parser

/-! # The `cd` builtin

`cd` changes the shell's working directory through the OS model's
`chdir` syscall and updates `PWD` and `OLDPWD`, as Bash 5.2 does.

The target is chosen from the expanded arguments: no argument goes to
`$HOME`; `-` goes to `$OLDPWD`; `--` is dropped once, at the front;
exactly one remaining argument is required (two or more report `2`).
A missing `HOME` or `OLDPWD` reports `1` without changing anything.
The argument is handed to `World.syscall (.chdir …)` unchanged, so
relative paths resolve against the current directory, symlinks are
followed, and the target must be a searchable directory; any failure
reports `1` and leaves the world and the environment untouched.

On success the new `PWD` is the physical path of the directory just
entered, read back from the inode table by walking stored `parent`
links to the root, so it never spells a symlink or a `..` the
argument used. The previous `PWD` becomes `OLDPWD`; when `PWD` was
unset the previous value is read from the kernel directory instead,
and when that read also fails the old `OLDPWD` is kept. Prefix
assignments (`PWD=x cd …`) reach the `cd` and set `OLDPWD` from the
pre-assignment `PWD` only when the pre-assignment `PWD` was set;
the prefix names are restored afterwards, as for any builtin.

The path walk is fuel-bounded: a directory whose stored parent chain
does not reach the root within the fuel, or whose entries do not name
its child, reports `1` with the world unchanged rather than
inventing a path.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-- The names of an assignment prefix, in order, as strings. -/
def prefixNames (pre : List (Located (Assignment Word))) : List String :=
  pre.filterMap fun a => String.fromUTF8? a.value.name

/-- Restore each prefix-assigned name to its value before the
assignments, in order: a name the builtin changed goes back to its
old value, and one that was unset before is removed. -/
def restorePrefix (before after : Env) : List String → Env
  | [] => after
  | name :: rest =>
    match Env.lookup before name with
    | some v => restorePrefix before (Env.set after name v) rest
    | none => restorePrefix before (Env.remove after name) rest

/-- A directory's name inside its parent, if some entry of the
parent's table names it. -/
def dirChildName (s : FSState) (parent child : InodeId) : Option String :=
  match s.inodes.get parent with
  | some ⟨.dir, _, _, _, .dir _ es, _, _, _, _⟩ =>
      (es.filter fun e => e.2 == child).map Prod.fst |>.head?
  | _ => none

/-- The physical path of `ino`, by walking stored parent links to
the root and collecting each directory's name in its parent. The
fuel bounds the walk; running out, a missing inode, a non-directory,
a parent cycle, or an unnamed child reports `none`. -/
def inodePathAux (s : FSState) : Nat → InodeId → List String → Option (List String)
  | 0, _, _ => none
  | fuel + 1, ino, acc =>
    match s.inodes.get ino with
    | some ⟨.dir, _, _, _, .dir parent _, _, _, _, _⟩ =>
      match parent with
      | some p =>
        if p == ino then
          -- The root, or a detached directory pointing at itself.
          if p == FSState.rootIno then some acc else none
        else
          match dirChildName s p ino with
          | some name => inodePathAux s fuel p (name :: acc)
          | none => none
      | none => none
    | _ => none

/-- The physical path of a directory inode as a string, rooted at
`"/"`. -/
def inodePath (s : FSState) (fuel : Nat) (ino : InodeId) : Option String :=
  (inodePathAux s fuel ino []).map fun segs => "/" ++ String.intercalate "/" segs

/-- The directory the process is in, if its process entry exists. -/
def currentIno (w : World) : Option InodeId :=
  (w.fs.procs.get w.pid).map (·.cwd)

/-- Change directory to `target`. A failed syscall, or a new
directory whose physical path cannot be read back, reports `1`
with the state unchanged; on success `PWD` and `OLDPWD` are
updated in the environment. -/
def evalCdTarget (state : ShellState) (target : String) : Option FlowResult :=
  let ⟨w, env⟩ := state
  match w.syscall (.chdir target) with
  | (.ok _, w') =>
    match currentIno w' with
    | none => some (.normal 1, state)
    | some ino =>
      match inodePath w'.fs 1024 ino with
      | none => some (.normal 1, state)
      | some newPwd =>
        let env' := match Env.lookup env "PWD" with
          | some oldPwd =>
              Env.set (Env.set env "PWD" newPwd) "OLDPWD" oldPwd
          | none =>
              match currentIno w with
              | none => Env.set env "PWD" newPwd
              | some oldIno =>
                  match inodePath w.fs 1024 oldIno with
                  | none => Env.set env "PWD" newPwd
                  | some oldPwd =>
                      Env.set (Env.set env "PWD" newPwd) "OLDPWD" oldPwd
        some (.normal 0, (w', env'))
  | _ => some (.normal 1, state)

/-- Run `cd` from state `(w, env)`. Returns the status and the new
state; the caller restores prefix-assignment names, so this works
on the environment as expanded. -/
def evalCd (state : ShellState) : List String → Option FlowResult
  | [] =>
    match Env.lookup state.2 "HOME" with
    | none => some (.normal 1, state)
    | some home => evalCdTarget state home
  | ["-"] =>
    match Env.lookup state.2 "OLDPWD" with
    | none => some (.normal 1, state)
    | some old => evalCdTarget state old
  | "--" :: rest => evalCd state rest
  | [arg] => evalCdTarget state arg
  | _ => some (.normal 2, state)

end BashLean.Semantics
