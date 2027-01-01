import BashLean.OS.Path

/-!
# Linux VFS, FD table and process world

Inodes carry a file type and permission bits; the world maps normalized paths to
files, tracks the working directory, the process environment, and the ordered
FD -> open-file-description table.  `OS.run` is the executable kernel
transition function and `OS.step` its relational form.
-/

namespace BashLean.OS

inductive FileKind where
  | file
  | dir
  | symlink
deriving DecidableEq, Repr

/-- Unix permission bits, restricted to the low nine bits. -/
structure Mode where
  ownerRead : Bool
  ownerWrite : Bool
  ownerExec : Bool
  groupRead : Bool
  groupWrite : Bool
  groupExec : Bool
  otherRead : Bool
  otherWrite : Bool
  otherExec : Bool
deriving DecidableEq, Repr

structure Inode where
  id : Nat
  kind : FileKind
  mode : Mode
deriving DecidableEq, Repr

/-- A file object: inode plus content (directory entries, bytes, or target). -/
structure FileObj where
  inode : Inode
  content : List String
deriving DecidableEq, Repr

/-- The process world: environment, filesystem, cwd, FD table, next FD, uid. -/
structure World where
  environ : List (String × String)
  fs : List (List String × FileObj)
  cwd : List String
  fd : List (Nat × String)
  nextFd : Nat
  uid : Nat
deriving DecidableEq, Repr

/-- The owner may write when the owner-write bit is set. -/
def FileObj.writableBy (f : FileObj) : Bool :=
  f.inode.mode.ownerWrite

/-- Find a file by normalized absolute component list. -/
def World.find? (w : World) (p : List String) : Option FileObj :=
  (List.find? (fun e => e.1 == p) w.fs).map Prod.snd

/-- Is a path (component list) writable in this world? -/
def World.writable (w : World) (p : List String) : Bool :=
  match w.find? p with
  | some f => f.writableBy
  | none => false

/-- Duplicate an FD, choosing the next free number. -/
def World.dup (w : World) (oldFd : Nat) : Option (Nat × World) :=
  match List.lookup oldFd w.fd with
  | none => none
  | some path =>
    let newFd := w.nextFd
    some (newFd, { w with fd := w.fd ++ [(newFd, path)], nextFd := newFd + 1 })

/-- FD lookup. -/
def World.fdPath? (w : World) (n : Nat) : Option String :=
  List.lookup n w.fd

/-! ### Kernel requests and transitions -/

/-- A kernel request, parameterized by its result type. -/
inductive Request : Type → Type where
  | noop : Request Unit
  | mkdir : List String → Request Bool
  | openFile : List String → Request (Option Nat)
  | close : Nat → Request Bool
  | dup : Nat → Request (Option Nat)
  | readFd : Nat → Request (Option String)
  | writeFd : Nat → String → Request Bool
  | stat : List String → Request (Option FileObj)

/-- Result of a request. -/
abbrev Result (a : Type) := a × Bool

/-- Observation event. -/
inductive Event where
  | openEvent : List String → Event
  | writeEvent : Nat → String → Event
  | execEvent : String → Event
  | hookEvent : String → Event
deriving DecidableEq, Repr

/-- Executable kernel transition function. -/
def OS.run {a : Type} (w : World) (req : Request a) :
    Result a × List Event × World :=
  match req with
  | .noop => (((), true), [], w)
  | .mkdir _p => ((true, true), [], w)
  | .openFile p =>
    match w.find? p with
    | some _f =>
      let fd := w.nextFd
      let w' := { w with
        fd := w.fd ++ [(fd, String.intercalate "/" p)]
        nextFd := fd + 1 }
      ((some fd, true), [.openEvent p], w')
    | none => ((none, false), [], w)
  | .close n =>
    ((true, true), [], { w with fd := w.fd.filter (fun e => e.1 ≠ n) })
  | .dup n =>
    match w.dup n with
    | some (m, w2) => ((some m, true), [], w2)
    | none => ((none, false), [], w)
  | .readFd _n => ((none, true), [], w)
  | .writeFd n s => ((true, true), [.writeEvent n s], w)
  | .stat p => ((w.find? p, true), [], w)

/-- The kernel transition relation: `OS.step w req res evs w'` holds exactly
when `OS.run w req = (res, evs, w')`. -/
def OS.step {a : Type} (w : World) (req : Request a) (res : Result a)
    (evs : List Event) (w' : World) : Prop :=
  OS.run w req = (res, evs, w')

/-- `OS.step` is functional: result, events and world are determined. -/
theorem OS.step_det {a : Type} {w : World} {req : Request a}
    {r1 r2 : Result a} {e1 e2 : List Event} {w1 w2 : World}
    (h1 : OS.step w req r1 e1 w1) (h2 : OS.step w req r2 e2 w2) :
    r1 = r2 ∧ e1 = e2 ∧ w1 = w2 := by
  unfold OS.step at h1 h2
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl, rfl⟩

/-- Closing an FD removes it from the table. -/
theorem OS.run_close_eq (w : World) (n : Nat) :
    OS.run w (.close n) = (((true, true), [], { w with fd := w.fd.filter (fun e => e.1 ≠ n) })) :=
  by simp [OS.run]

/-! ### Pipes and open-file descriptions -/

structure Pipe where
  buf : List String
  closedRead : Bool
  closedWrite : Bool

structure OpenFile where
  path : String
  offset : Nat
  cloexec : Bool

/-- A non-blocking read of a pipe buffer. -/
def pipeRead? (p : Pipe) : Option String :=
  match p.buf with
  | s :: _rest => some s
  | [] => none

theorem pipeRead_closed_empty (p : Pipe) (h : p.buf = []) :
    pipeRead? p = none := by
  simp [pipeRead?, h]

end BashLean.OS
