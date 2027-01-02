import BashLean.Semantics.Redirection

/-! # The `pwd` builtin

`pwd` prints the current process's working directory: the path
that the process's `cwd` inode is reached by, rendered from the
directory entries of the filesystem the process already runs on,
and written through `writeAll w 1`, the same `World.syscall
(.write 1 …)` path `echo` and heredocs use, so redirections set up
before the builtin capture the output and a closed descriptor `1`
reports `1`, as in Bash 5.2. Nothing here is specific to a trace
or a command name: the same functions run any `pwd` invocation.

The path is reconstructed by walking parent pointers. A directory
is named by exactly one entry in its parent, so the name is found
by scanning the parent's entries for the inode; the root is named
`/`. The walk is fuel-bounded by the number of inodes, which the
parent graph's acyclicity makes more than enough. A `cwd` inode
that is missing, is not a directory, has no name in its parent, or
whose ancestors cannot be named fails closed with `none`, rather
than printing a guessed path.

The forms follow GNU Bash 5.2:

* No arguments, or `-L`: print the logical path. This layer tracks
  no logical directory stack, and a resolved `cwd` is always a
  physical location, so `-L` prints the physical path, as Bash does
  when the logical path is the resolved one.
* `-P`: print the physical path (the default, above).
* `--` ends option parsing and is consumed; a lone `-` ends option
  parsing and stays an argument, as in Bash. Options may be
  clustered and repeated; the last of `-L`/`-P` wins (both print
  the physical path here), and an unknown option reports `2`
  without printing. Arguments after option parsing are ignored,
  as in Bash 5.2.
-/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- The name `parent` gives to `child`: the first entry whose
value is `child`. A directory is named at most once, so the first
match is the only one. -/
def dirName? (entries : AssocMap String InodeId) (child : InodeId) :
    Option String :=
  match entries with
  | [] => none
  | (name, ino) :: rest => if ino == child then some name else dirName? rest child

/-- Render the path of `ino` from `fs`, accumulating the names
already found below it. The root renders as `/`; a directory
without a parent entry (the root's own `some 0`) also ends the
walk at `/`. Fuel bounds the walk by the number of inodes. -/
def cwdPath (fs : FSState) : Nat → InodeId → List String → Option String
  | 0, _, _ => none
  | fuel + 1, ino, acc =>
    match fs.inodes.get ino with
    | none => none
    | some node =>
      match node.data with
      | .dir (some parent) _ =>
        if ino == 0 then
          some ("/" ++ acc.foldr (fun name rest => "/" ++ name ++ rest) "")
        else
          match fs.inodes.get parent with
          | none => none
          | some pnode =>
            match pnode.data with
            | .dir _ entries =>
              match dirName? entries ino with
              | none => none
              | some name => cwdPath fs fuel parent (name :: acc)
            | _ => none
      | _ => none

/-- The path of `ino` in `fs`, or `none` when it cannot be named. -/
def cwdName (fs : FSState) (ino : InodeId) : Option String :=
  cwdPath fs fs.inodes.length ino []

/-- The outcome of parsing `pwd`'s leading options. -/
inductive PwdParse where
  | ok
  | bad
deriving DecidableEq, Repr

/-- Whether `s` is a `pwd` option cluster: nonempty, starting with
`-`, and every remaining character one of `L` or `P`. -/
def isPwdCluster (s : String) : Bool :=
  match s.toList with
  | '-' :: rest =>
    !rest.isEmpty && rest.all (fun c => c == 'L' || c == 'P')
  | _ => false

/-- Scan leading `pwd` options. `--` ends parsing and is
consumed; the first word that is not a valid cluster (including
a lone `-`) ends parsing and stays an argument, as in Bash. An
unknown option-shaped word reports `bad`; anything else is a
non-option argument, and Bash ignores the rest. -/
def parsePwdArgs : List String → PwdParse
  | [] => .ok
  | "--" :: _ => .ok
  | s :: rest =>
    if isPwdCluster s then parsePwdArgs rest
    else if s.startsWith "-" && s ≠ "-" then .bad
    else .ok

/-- Run `pwd` in `w`. A query writes the path followed by a
newline to descriptor `1` with `writeAll`, keeping the world
`writeAll` left; an unknown option reports `2` and keeps `w`.
A failed write reports `1` and keeps the world `writeAll` left;
a successful write reports `0`. `blocked` and `unsupported`
outcomes fail closed with `none`, as `runEcho` does. -/
def runPwd (w : World) (args : List String) : Option (UInt8 × World) :=
  match parsePwdArgs args with
  | .bad => some (2, w)
  | .ok =>
    match lookupProc w.fs w.pid with
    | .error _ => none
    | .ok proc =>
      match cwdName w.fs proc.cwd with
      | none => none
      | some path =>
        let bytes := (path.toList.flatMap String.utf8EncodeChar) ++ [10]
        match writeAll w 1 bytes with
        | (.ok (), w') => some (0, w')
        | (.error _, w') => some (1, w')
        | _ => none

end BashLean.Semantics
