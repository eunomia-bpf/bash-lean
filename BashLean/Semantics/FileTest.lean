import BashLean.OS.Env
import BashLean.PosixFS.Semantics.Open
import BashLean.Syntax.Ast

/-!
# Generic `[[ … ]]` file tests against the OS model

The file-test layer of `[[ … ]]`, shared by the control-flow evaluator:
`-e`, `-d`, `-f`, `-L`, `-r`, `-w`, `-x`, `-s`, `-O`, `-G`, `-g`, `-u`,
`-k`, `-a`, `-h`, `-t` and the binary `-ef`, `-nt` and `-ot` tests are
answered from the same `BashLean/OS` world and `BashLean/PosixFS`
filesystem that `execve` and PATH search use, by resolving the operand
with the model's own path resolution and reading the resulting inode.

Semantics follow GNU Bash 5.2 (checked against the installed Bash):

* Resolution follows symlinks except for the link tests `-h` / `-L`,
  which inspect the final component itself. A dangling link therefore
  satisfies `-L` but not `-e`; a link to a directory satisfies `-d`;
  a relative operand resolves against the calling process's current
  working directory. A path whose traversal is denied or which does
  not resolve is `false`, as in Bash.
* `-r` / `-w` / `-x` use the model's `checkPerm` for the calling
  process, so the owner/group/other triplet and the root bypass are
  the filesystem model's, not a second copy. `-s` is a nonzero
  `Inode.size`; `-O` / `-G` compare against the calling process's
  uid and (effective) gid; `-g` / `-u` / `-k` read the setgid, setuid
  and sticky mode bits.
* `-t` is `false`: this layer models no terminal, so no descriptor
  can be a terminal (Bash reports `false` for a non-terminal fd).
  `-b`, `-c`, `-p` and `-S` are likewise `false`: the model's inode
  kinds are only regular files, directories and symlinks, so no
  resolved inode can be a block device, character device, fifo or
  socket.
* `-ef` compares resolved inode numbers. `-nt` / `-ot` compare
  modification times (`sec`, then `nsec`); either operand failing to
  resolve makes the test `false`, as in Bash.

`statPath` returns the resolved inode, or `none` when the path does
not resolve. It is the single lookup every test below goes through.
-/

namespace BashLean.OS

open BashLean.PosixFS

/-- Resolve `path` in `w`'s filesystem for `w`'s process, following
symlinks when `follow` is true and inspecting the final component
itself when it is false. Returns the resolved inode, or `none` when
the path does not resolve. -/
def World.statPath (w : World) (path : String) (follow : Bool) :
    Option (ProcState × InodeId × Inode) :=
  (do
    let proc ← lookupProc w.fs w.pid
    let ino ← resolveAt OsProfile.linux.traits w.fs proc proc.cwd path follow
    let some node := w.fs.inodes.get ino | throw Errno.ENOENT
    return (proc, ino, node)).toOption

/-- `statPath` with symlinks followed: the `stat` view of a path. -/
def World.stat (w : World) (path : String) : Option (ProcState × InodeId × Inode) :=
  w.statPath path true

/-- `statPath` without following the final symlink: the `lstat`
view of a path. -/
def World.lstat (w : World) (path : String) : Option (ProcState × InodeId × Inode) :=
  w.statPath path false

/-- The mode bit test shared by `-g`, `-u` and `-k`. -/
def hasModeBit (node : Inode) (bit : UInt32) : Bool :=
  (node.mode &&& bit) != 0

/-- Modification time, compared lexicographically: seconds first,
then nanoseconds. -/
def tsLeq (a b : Timestamp) : Bool :=
  a.sec < b.sec || (a.sec == b.sec && a.nsec ≤ b.nsec)

def tsLt (a b : Timestamp) : Bool :=
  a.sec < b.sec || (a.sec == b.sec && a.nsec < b.nsec)

end BashLean.OS

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- One `[[ … ]]` unary file test, answered from the world. `-z` /
`-n` are string tests and are handled by the evaluator, not here.
The `variableSet` and `option` cases are unreachable through the
evaluator's dispatch; they return `false` here so the function is
total without consulting the environment. -/
def fileTest (w : World) (op : UnaryTest) (path : String) : Bool :=
  match op with
  | .existsA | .existsE =>
      (w.stat path).isSome
  | .blockDevice | .charDevice | .fifo | .socket | .terminal =>
      false
  | .directory => (w.stat path).map (fun (_, _, n) => n.kind == .dir) |>.getD false
  | .regular => (w.stat path).map (fun (_, _, n) => n.kind == .file) |>.getD false
  | .symlinkH | .symlinkL =>
      (w.lstat path).map (fun (_, _, n) => n.kind == .symlink) |>.getD false
  | .readable => (w.stat path).map (fun (p, _, n) => checkPerm p n true false false) |>.getD false
  | .writable => (w.stat path).map (fun (p, _, n) => checkPerm p n false true false) |>.getD false
  | .executable => (w.stat path).map (fun (p, _, n) => checkPerm p n false false true) |>.getD false
  | .nonemptyFile => (w.stat path).map (fun (_, _, n) => Inode.size n != 0) |>.getD false
  | .ownedUser => (w.stat path).map (fun (p, _, n) => p.uid == n.uid) |>.getD false
  | .ownedGroup => (w.stat path).map (fun (p, _, n) => p.gid == n.gid) |>.getD false
  | .setGroupId => (w.stat path).map (fun (_, _, n) => hasModeBit n Mode.S_ISGID) |>.getD false
  | .setUserId => (w.stat path).map (fun (_, _, n) => hasModeBit n Mode.S_ISUID) |>.getD false
  | .sticky => (w.stat path).map (fun (_, _, n) => hasModeBit n Mode.S_ISVTX) |>.getD false
  | .modified => (w.stat path).map (fun (_, _, n) => tsLt ⟨1, 0⟩ n.mtime) |>.getD false
  | .variableSet | .option | .nameRef | .emptyString | .nonemptyString => false

/-- One `[[ … ]]` binary file test: `-ef` compares resolved inode
numbers, `-nt` / `-ot` compare modification times. Both operands
must resolve; a failed resolution is `false`. The other binary
operators are handled by the evaluator, not here, and return
`false` so the function is total. -/
def fileTest2 (w : World) (op : BinaryTest) (lhs rhs : String) : Bool :=
  match op with
  | .sameFile =>
      match w.stat lhs, w.stat rhs with
      | some (_, i, _), some (_, j, _) => i == j
      | _, _ => false
  | .newer =>
      match w.stat lhs, w.stat rhs with
      | some (_, _, a), some (_, _, b) => tsLt b.mtime a.mtime
      | _, _ => false
  | .older =>
      match w.stat lhs, w.stat rhs with
      | some (_, _, a), some (_, _, b) => tsLt a.mtime b.mtime
      | _, _ => false
  | _ => false

/-- `statPath` of the root on the default world resolves to the root
inode, with the default process. -/
theorem statPath_root :
    ({} : World).statPath "/" true =
      some (⟨0, 0, 0x0012, 0, [], []⟩,
        0, ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩) := rfl

/-- The root exists and is a directory on the default world. -/
theorem fileTest_root_exists : fileTest ({} : World) .existsE "/" = true := by
  simp [fileTest, World.stat, statPath_root]

theorem fileTest_root_directory : fileTest ({} : World) .directory "/" = true := by
  simp [fileTest, World.stat, statPath_root]

/-- The root is not a regular file on the default world. -/
theorem fileTest_root_not_regular : fileTest ({} : World) .regular "/" = false := by
  simp [fileTest, World.stat, statPath_root]

/-- A path that does not resolve is not `-e`, however it is spelled. -/
theorem statPath_missing : ({} : World).statPath "/no-such" true = none := by
  have hr : resolveAt OsProfile.linux.traits FSState.init ⟨0, 0, 0x0012, 0, [], []⟩ 0
      "/no-such" true = .error .ENOENT := by
    change Except.map Prod.fst (resolveAux _ _ _ 40 0 ["no-such"] true false) = _
    rw [resolveAux]
    rfl
  have hp : lookupProc FSState.init 1 = .ok ⟨0, 0, 0x0012, 0, [], []⟩ := rfl
  unfold World.statPath
  show (do
    let proc ← lookupProc ({} : World).fs ({} : World).pid
    let ino ← resolveAt OsProfile.linux.traits ({} : World).fs proc proc.cwd "/no-such" true
    let some node := ({} : World).fs.inodes.get ino | throw Errno.ENOENT
    return (proc, ino, node)).toOption = none
  rw [show ({} : World).fs = FSState.init from rfl, show ({} : World).pid = 1 from rfl]
  simp only [hp, hr, Bind.bind, Except.bind, Except.toOption]

theorem fileTest_missing_exists : fileTest ({} : World) .existsE "/no-such" = false := by
  simp [fileTest, World.stat, statPath_missing]

/-- The root is not newer than itself. -/
theorem fileTest2_root_not_newer :
    fileTest2 ({} : World) .newer "/" "/" = false := by
  simp [fileTest2, World.stat, statPath_root, tsLt]

end BashLean.Semantics
