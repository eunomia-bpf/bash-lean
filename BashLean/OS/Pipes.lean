import BashLean.OS.Vfs

/-! # Anonymous pipes

Use an unnamed inode and two ordinary open-file descriptions. The queue is
indexed by inode. Liveness is derived from all process tables, including
duplicates, without a separate reference counter.
-/

namespace BashLean.OS

open PosixFS

abbrev Action (α : Type) := Result α × World

def anonymousInode (s : FSState) (p : ProcState) : FSState :=
  let node : Inode :=
    { kind := .file, mode := 0o600, uid := p.uid, gid := p.gid, data := .file [] }
  { s with inodes := s.inodes.set s.nextIno node, nextIno := s.nextIno + 1 }

def attachEnd (s : FSState) (pid : Pid) (p : ProcState) (ofd : OpenFileDesc)
    (cloexec : Bool) : FSState × Fd :=
  let s' := { s with openFiles := s.openFiles.set s.nextOfd ofd, nextOfd := s.nextOfd + 1 }
  allocFd s' pid p s.nextOfd cloexec

def World.makePipe (w : World) (cloexec nonblock : Bool) : Action (Fd × Fd) :=
  match w.fs.procs.get w.pid with
  | none => (.error .EBADF, w)
  | some p =>
    let ino := w.fs.nextIno
    let input : OpenFileDesc :=
      { ino, offset := 0, canRead := true, canWrite := false, append := false, nonblock }
    let output := { input with canRead := false, canWrite := true }
    let (s, r) := attachEnd (anonymousInode w.fs p) w.pid p input cloexec
    match s.procs.get w.pid with
    | none => (.error .EBADF, w)
    | some q =>
      let (t, f) := attachEnd s w.pid q output cloexec
      let pipe := { reader := w.fs.nextOfd, writer := s.nextOfd : Pipe }
      (.ok (r, f), { w with fs := t, pipes := w.pipes.set ino pipe })

/-- Fixed capacity for this Linux profile. Writes of up to PIPE_BUF bytes
wait for room for the whole payload. Larger writes may return a short count. -/
def pipeCapacity : Nat := 65536
def pipeBuf : Nat := 4096

def wouldBlock (nonblock : Bool) : Result PosixResult :=
  if nonblock then .error .EAGAIN else .blocked

def Pipe.read (p : Pipe) (s : FSState) (ofd : OpenFileDesc) (len : Nat) :
    Result PosixResult × Pipe :=
  if !ofd.canRead then (.error .EBADF, p)
  else if len != 0 && p.buffer.isEmpty && s.ofdRefCount p.writer != 0 then
    (wouldBlock ofd.nonblock, p)
  else (.ok (.okBytes (p.buffer.take len)), { p with buffer := p.buffer.drop len })

def Pipe.write (p : Pipe) (s : FSState) (ofd : OpenFileDesc) (data : List UInt8) :
    Result PosixResult × Pipe :=
  let room := pipeCapacity - p.buffer.length
  if !ofd.canWrite then (.error .EBADF, p)
  else if data.isEmpty then (.ok (.okNat 0), p)
  else if s.ofdRefCount p.reader == 0 then (.error .EPIPE, p)
  else if room == 0 || (data.length ≤ pipeBuf && room < data.length) then (wouldBlock ofd.nonblock, p)
  else
    let part := data.take room
    (.ok (.okNat part.length), { p with buffer := p.buffer ++ part })

/-- Only operations with pipe-specific behavior intercept the ordinary
filesystem evaluator. Descriptor manipulation always uses the same FD table. -/
def World.pipeOp? (w : World) (op : PosixOp) :
    Option (Result PosixResult × AssocMap InodeId Pipe) := do
  let fd ← match op with
    | .read f _ | .write f _ | .pread f .. | .pwrite f .. | .lseek f ..
    | .ftruncate f _ | .fstat f | .fsync f | .fdatasync f
    | .setLock f .. | .getLock f .. | .setOfdLock f .. | .getOfdLock f .. => some f
    | .fstatat (some f) "" _ => some f
    | _ => none
  let proc ← w.fs.procs.get w.pid
  let fe ← proc.fds.get fd
  let ofd ← w.fs.openFiles.get fe.ofd
  let p ← w.pipes.get ofd.ino
  let (res, next) := match op with
    | .read _ len => p.read w.fs ofd len
    | .write _ data => p.write w.fs ofd data
    | .pread .. | .pwrite .. | .lseek .. => (.error .ESPIPE, p)
    | .ftruncate .. | .fsync .. | .fdatasync .. => (.error .EINVAL, p)
    | _ => (.unsupported "pipe metadata or advisory lock", p)
  return (res, if next == p then w.pipes else w.pipes.set ofd.ino next)

end BashLean.OS
