import BashLean.Semantics.Redirection

/-! # The `cd` and `pwd` builtins

`cd` and `pwd` are pure forms of the process state the evaluator
already carries: `cd` is the verified `chdir` syscall against the
current process, and `pwd` names the current working directory
inode. Both go through the same syscall and descriptor machinery
every other command uses, and only forms whose Bash 5.2 meaning is
already determined by that state are modelled.

`cd` takes exactly one statically expanded argument. A successful
`chdir` reports `0` with the new working directory; a failed one
reports `1` with the world unchanged, as in Bash 5.2. A `cd` with
no argument, `cd -`, options such as `cd -L`/`-P`, more than one
argument, or a leading `~` rejects: those need `$HOME`/`$OLDPWD`
or a home directory the model does not track, and a leading `~` is
not expanded by the static fragment. The `PWD` and `OLDPWD`
variables are not tracked by `Env`, so `cd` does not update them.

`pwd` reports `0` and writes the absolute name of the current
working directory to descriptor `1` through the OS write path, so
a redirection such as `pwd > file` captures it. `pwd -L` and
`pwd -P` are the same in a filesystem whose directories have a
single path, so option clusters made only of `L` and `P` are
accepted. Options and extra arguments report `2`, as in Bash 5.2.
A current working directory that no longer names a directory
fails closed, and a write that cannot complete fails closed. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- Is `s` an option cluster made only of `L` and `P` flags? -/
def isLpOption (s : String) : Bool :=
  s.length > 1 && (match s.toList with | [] => false | c :: _ => c == '-') &&
    ((s.toList.drop 1).all (fun c => (c == 'L' || c == 'P')))

/-- Whether a `pwd` argument list is acceptable: only `L`/`P`
option clusters. Any other argument reports `2`, as in Bash 5.2. -/
def pwdArgsOk (args : List String) : Bool :=
  args.all isLpOption

/-- Whether a `cd` argument list is acceptable: exactly one
argument, and it is not a `~` form. -/
def cdArgsOk (args : List String) : Bool :=
  match args with
  | [a] => !(a.startsWith "~")
  | _ => false

/-- The absolute name of the directory `ino` in `fs`, by walking
stored parent links from `ino` to the root. `none` when `ino` is
missing, is not a directory, or the walk does not reach the
root. -/
def inodePath (fs : FSState) (ino : InodeId) : Option String :=
  inodePathFrom (fs.inodes.length + 1) fs ino []
  where
    inodePathFrom (fuel : Nat) (fs : FSState) (ino : InodeId)
        (acc : List String) : Option String :=
      match fuel with
      | 0 => none
      | fuel + 1 =>
        if ino == FSState.rootIno then
          some ("/" ++ String.intercalate "/" acc.reverse)
        else match fs.inodes.get ino with
          | some ⟨_, _, _, _, .dir parent entries, _, _, _, _⟩ =>
            match parent, entries.find? (·.2 == ino) with
            | some p, some (name, _) => inodePathFrom fuel fs p (name :: acc)
            | _, _ => none
          | _ => none

/-- The absolute name of the current working directory of the
current process, by walking stored parent links from its cwd
inode to the root. `none` when the process or a directory on the
walk is missing, when a directory's parent link is absent, or
when the walk does not reach the root. -/
def cwdPath (w : World) : Option String :=
  match w.fs.procs.get w.pid with
  | none => none
  | some proc => inodePath w.fs proc.cwd

/-- `pwd`'s status and world after writing the current working
directory name, terminated by a newline, to descriptor `1` in the
world `wSetup` produced by the command's redirections. The name is
read from the pre-command world `w`, whose process table still
holds the current process, so a redirection cannot hide it. -/
def runPwd (w wSetup : World) (args : List String) :
    Option (UInt8 × World) :=
  if !pwdArgsOk args then some (2, wSetup)
  else match cwdPath w with
    | none => none
    | some path =>
      let bytes := (path ++ "\n").toByteArray.toList
      match wSetup.syscall (.write 1 bytes) with
      | (.ok (.okNat n), w') =>
        if n = bytes.length then some (0, w')
        else none
      | _ => none

/-- `cd`'s status and world after entering `args`' single
directory through the verified `chdir` syscall. `chdir` changes
only the current process's cwd, so it runs on the pre-command
world `w`: the descriptor table the command's redirections
produced is restored by the caller from `wSetup`. -/
def runCd (w wSetup : World) (args : List String) :
    Option (UInt8 × World) :=
  if !cdArgsOk args then none
  else match args with
    | [a] =>
      match w.syscall (.chdir a) with
      | (.ok _, wCd) =>
        -- Keep the descriptor and process-image view the redirections
        -- produced, and only the cwd `chdir` changed.
        some (0, { wSetup with fs := { wSetup.fs with procs := wCd.fs.procs } })
      | (.error _, _) => some (1, wSetup)
      | _ => none
    | _ => none

end BashLean.Semantics
