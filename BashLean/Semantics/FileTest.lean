import BashLean.OS.Vfs
import BashLean.Syntax.Ast

/-! # `[[ … ]]` file tests over the OS model

The file tests of `[[ … ]]` are answered from the same filesystem
the rest of the evaluator runs on: each operand is resolved with the
model's own path resolution, following symlinks except for `-h` and
`-L`, which inspect the final component itself, and the resulting
inode supplies kind, mode, owner and timestamps. Permission tests use
the model's `checkPerm`, so the calling process's identity and
supplementary groups are honoured. A missing path answers `false`,
as in Bash, rather than rejecting the conditional. The exception is
`-nt` and `-ot`: a file that exists is newer than a missing one.

The model's inode kinds are only regular files, directories and
symlinks, so `-b`, `-c`, `-p`, `-S` and `-t` always answer `false`.
`-N` (modified since read) needs atime/ctime history the model does
not track, so it also answers `false`. `-v` and `-R` are variable
tests handled by the conditional layer, and `-o` needs shell option
state the evaluator does not model; those still reject.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- Resolve `path` and return the process, inode number and inode it
names. Follows symlinks in the final component, as `stat` does. -/
def statPath (w : World) (path : String) :
    Option (ProcState × InodeId × Inode) :=
  match w.resolve path with
  | .ok r => some r
  | .error _ => none

/-- Resolve `path` without following a symlink in the final
component, as `lstat` does. Intermediate symlinks still resolve. -/
def lstatPath (w : World) (path : String) :
    Option (ProcState × InodeId × Inode) :=
  match lookupProc w.fs w.pid with
  | .error _ => none
  | .ok proc =>
    match resolveAt OsProfile.linux.traits w.fs proc proc.cwd path false with
    | .error _ => none
    | .ok ino => w.fs.inodes.get ino |>.map (fun node => (proc, ino, node))

/-- Is `t₁` strictly before `t₂`? -/
def tsLt (t₁ t₂ : Timestamp) : Bool :=
  t₁.sec < t₂.sec || (t₁.sec == t₂.sec && t₁.nsec < t₂.nsec)

/-- The unary file tests of `[[ … ]]`, answered from the resolved
inode. The operand is already expanded; a missing path is `false`. -/
def fileTest (w : World) (op : UnaryTest) (path : String) : Bool :=
  match op with
  | .symlinkH | .symlinkL =>
    match lstatPath w path with
    | some (_, _, node) => node.kind == .symlink
    | none => false
  | .existsA | .existsE =>
    (statPath w path).isSome
  | .directory =>
    match statPath w path with | some (_, _, node) => node.kind == .dir | none => false
  | .regular =>
    match statPath w path with | some (_, _, node) => node.kind == .file | none => false
  | .readable =>
    match statPath w path with | some (proc, _, node) => checkPerm proc node true false false | none => false
  | .writable =>
    match statPath w path with | some (proc, _, node) => checkPerm proc node false true false | none => false
  | .executable =>
    match statPath w path with | some (proc, _, node) => checkPerm proc node false false true | none => false
  | .nonemptyFile =>
    match statPath w path with | some (_, _, node) => node.size > 0 | none => false
  | .setUserId =>
    match statPath w path with | some (_, _, node) => (node.mode &&& Mode.S_ISUID) != 0 | none => false
  | .setGroupId =>
    match statPath w path with | some (_, _, node) => (node.mode &&& Mode.S_ISGID) != 0 | none => false
  | .sticky =>
    match statPath w path with | some (_, _, node) => (node.mode &&& Mode.S_ISVTX) != 0 | none => false
  | .ownedUser =>
    match statPath w path with | some (proc, _, node) => proc.uid == node.uid | none => false
  | .ownedGroup =>
    match statPath w path with | some (proc, _, node) => inGroup proc node.gid | none => false
  | _ => false

/-- Is `a` newer than `b`? A file that exists is newer than one that does not. -/
def newerNode (a b : Option Inode) : Bool :=
  match a, b with
  | some a, some b => tsLt b.mtime a.mtime
  | some _, none => true
  | none, _ => false

/-- The binary file tests of `[[ … ]]` over resolved inodes. -/
def fileTest2 (w : World) (op : BinaryTest) (lhs rhs : String) : Bool :=
  match op with
  | .sameFile =>
    match statPath w lhs, statPath w rhs with
    | some (_, a, _), some (_, b, _) => a == b
    | _, _ => false
  | .newer => newerNode (node lhs) (node rhs)
  | .older => newerNode (node rhs) (node lhs)
  | _ => false
where
  node (path : String) := (statPath w path).map fun (_, _, n) => n

/-- A unary test is a file test when the conditional layer should
answer it from the filesystem rather than from the environment. -/
def isFileTest (op : UnaryTest) : Bool :=
  match op with
  | .existsA | .existsE | .blockDevice | .charDevice | .directory | .regular
  | .setGroupId | .symlinkH | .symlinkL | .sticky | .fifo | .readable
  | .nonemptyFile | .terminal | .setUserId | .writable | .executable
  | .ownedGroup | .modified | .ownedUser | .socket => true
  | .option | .variableSet | .nameRef | .emptyString | .nonemptyString => false

/-- A binary test is a file test when the conditional layer should
answer it from the filesystem. -/
def isFileTest2 (op : BinaryTest) : Bool :=
  match op with
  | .sameFile | .newer | .older => true
  | .matchSingle | .matchDouble | .noMatch | .regex | .before | .after
  | .eq | .ne | .lt | .le | .gt | .ge => false

/-- The root of the initial filesystem is the root directory itself. -/
theorem stat_root : statPath { fs := FSState.init, pid := 1 } "/" =
    some (⟨0, 0, 0x0012, 0, [], []⟩, 0,
      ⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩) := by
  unfold statPath World.resolve
  have hproc : lookupProc FSState.init 1 = .ok ⟨0, 0, 0x0012, 0, [], []⟩ := rfl
  rw [hproc]
  simp only [Bind.bind, Except.bind]
  rw [show resolveAt OsProfile.linux.traits FSState.init ⟨0, 0, 0x0012, 0, [], []⟩ 0 "/" true = .ok 0 from by
    unfold resolveAt resolveAtFuel
    rw [show parsePath OsProfile.linux.traits "/" = .ok ⟨true, [], true⟩ from by
      unfold parsePath; rfl]
    simp only [Except.map, Bind.bind, Except.bind, FSState.init, AssocMap.get, FSState.rootIno,
      ite_true]
    rfl]
  show (match Except.ok (((⟨0, 0, 0x0012, 0, [], []⟩ : ProcState), 0,
    (⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩ : Inode)) : ProcState × InodeId × Inode) with
    | Except.ok (r : ProcState × InodeId × Inode) => some r
    | Except.error (a : Errno) => none) = _
  rfl

/-- A name absent from the root directory resolves to no inode. -/
theorem stat_missing_root : statPath { fs := FSState.init, pid := 1 } "/no-such-file" = none := by
  unfold statPath World.resolve
  have hproc : lookupProc FSState.init 1 = .ok ⟨0, 0, 0x0012, 0, [], []⟩ := rfl
  rw [hproc]
  simp only [Bind.bind, Except.bind]
  rw [show resolveAt OsProfile.linux.traits FSState.init ⟨0, 0, 0x0012, 0, [], []⟩ 0 "/no-such-file" true =
      .error Errno.ENOENT from by
    unfold resolveAt resolveAtFuel
    rw [show parsePath OsProfile.linux.traits "/no-such-file" = .ok ⟨true, ["no-such-file"], false⟩ from by
      unfold parsePath; rfl]
    simp only [Except.map, Bind.bind, Except.bind]
    unfold resolveAux
    show (match (FSState.init.inodes.get 0) with | none => Except.error Errno.ENOENT | some n => _)
      = Except.error Errno.ENOENT
    simp only [FSState.init, AssocMap.get]
    show (match (some (⟨.dir, 0x01ED, 0, 0, .dir (some 0) [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩ : Inode)) with
      | none => Except.error Errno.ENOENT | some curNode => _)
      = Except.error Errno.ENOENT
    simp]

/-- A file that exists is newer than a missing one, so the missing one is older. -/
theorem fileTest2_missing {w : World} {lhs rhs : String} {r : ProcState × InodeId × Inode}
    (hl : statPath w lhs = some r) (hr : statPath w rhs = none) :
    fileTest2 w .newer lhs rhs = true ∧ fileTest2 w .older rhs lhs = true := by
  simp [fileTest2, fileTest2.node, newerNode, hl, hr]

/-- A missing file is never newer, and a file is never older than a missing one. -/
theorem fileTest2_missing_false {w : World} {lhs rhs : String} (hl : statPath w lhs = none) :
    fileTest2 w .newer lhs rhs = false ∧ fileTest2 w .older rhs lhs = false := by
  simp [fileTest2, fileTest2.node, newerNode, hl]

theorem tsLt_refl (t : Timestamp) : tsLt t t = false := by
  simp [tsLt, Nat.lt_irrefl]

theorem tsLt_sec (a b : Nat) (h : a < b) :
    tsLt ⟨a, 0⟩ ⟨b, 0⟩ = true := by
  simp [tsLt, h]

end BashLean.Semantics
