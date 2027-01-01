import BashLean.OS.Path
import BashLean.PosixFS.Semantics.Ops

/-! # Process world and kernel interface

The filesystem owns the only process, descriptor, open-file and inode tables.
An inactive process retains its own environment and loaded image across switches.
-/

namespace BashLean.OS

open PosixFS

abbrev Env := List (String × String)

/-- The name used to reach an image is independent of its identity. Snapshot
the bytes at load time so overwriting an inode cannot reuse its old contract. -/
structure ImageIdentity where
  ino : InodeId
  bytes : List UInt8
deriving DecidableEq, Repr

structure ProcessImage where
  environ : Env := []
  image : Option ImageIdentity := none
  argv : List String := []
deriving DecidableEq, Repr

/-- Endpoint IDs survive descriptor duplication and inheritance. -/
structure Pipe where
  reader : OpenFileId
  writer : OpenFileId
  buffer : List UInt8 := []
deriving DecidableEq, Repr

structure World extends ProcessImage where
  fs : FSState := .init
  pid : Pid := 1
  inactive : AssocMap Pid ProcessImage := []
  pipes : AssocMap InodeId Pipe := []
  /-- The search path Bash installs when it starts without `PATH`. It is fixed
  when Bash is built. This is the upstream value, which ends with the current
  directory. -/
  defaultPath : String :=
    "/usr/local/bin:/usr/local/sbin:/usr/bin:/usr/sbin:/bin:/sbin:."
deriving DecidableEq, Repr

def World.resolve (w : World) (path : String) :
    Except Errno (ProcState × InodeId × Inode) := do
  let proc ← lookupProc w.fs w.pid
  let ino ← resolveAt OsProfile.linux.traits w.fs proc proc.cwd path true
  let some node := w.fs.inodes.get ino | throw .ENOENT
  return (proc, ino, node)

/-- A PATH entry needs both search and write permissions to add a name. -/
def World.writable (w : World) (dir : String) : Bool :=
  match w.resolve (if dir.isEmpty then "." else dir) with
  | .ok (proc, _, node) => node.isDir && checkPerm proc node false true true
  | .error _ => false

def World.executable (w : World) (path : String) : Except Errno ImageIdentity := do
  let (proc, ino, node) ← w.resolve path
  let .file bytes := node.data | throw .EACCES
  if !checkPerm proc node false false true then throw .EACCES
  return ⟨ino, bytes⟩

inductive Result (α : Type) where
  | ok (value : α)
  | error (errno : Errno)
  | blocked
  | unsupported (reason : String)
deriving DecidableEq, Repr

inductive Request : Type → Type where
  | noop : Request Unit
  | syscall (op : PosixOp) : Request PosixResult
  | fork : Request Pid
  | switchTo (pid : Pid) : Request Unit
  | exitTo (pid : Pid) (status : UInt8) : Request Unit
  | pipe (cloexec nonblock : Bool := false) : Request (Fd × Fd)
  | execve (path : String) (argv : List String) (env : Env) : Request ImageIdentity

/-- Keep failed and blocked attempts visible. Startup-policy violations have
distinct tags from ordinary image loads. -/
inductive Event where
  | execEvent (untrustedDir : String)
  | hookEvent (name : String)
  | syscall (pid : Pid) (op : PosixOp) (result : Result PosixResult)
  | fork (parent : Pid) (child : Result Pid)
  | switchTo (src dst : Pid) (result : Result Unit)
  | exitTo (src dst : Pid) (status : UInt8) (result : Result Unit)
  | pipe (pid : Pid) (cloexec nonblock : Bool) (result : Result (Fd × Fd))
  | execve (pid : Pid) (path : String) (argv : List String) (env : Env)
      (result : Result ImageIdentity)
deriving DecidableEq, Repr

end BashLean.OS
