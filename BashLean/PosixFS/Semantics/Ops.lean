-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Eval

namespace BashLean.PosixFS

/-! ## Deterministic Convenience Runner (`execOp`) -/

def execOp (prof : OsProfile) (s : FSState) (pid : Pid) (op : PosixOp) :
    FSState × PosixResult :=
  match evalOp prof pid op s with
  | .ok s' res :: _  => (s', res)
  | .err s' e :: _   => (s', .err e)
  | _                => (s, .err .EIO)

/-! ## Nondeterministic Relational LTS (`StepPosix`) -/

inductive StepPosix (prof : OsProfile) :
    FSState → Pid → PosixOp → PosixResult → FSState → Prop where
  | okFSM {s s' : FSState} {pid : Pid} {op : PosixOp} {res : PosixResult} :
      .ok s' res ∈ evalOp prof pid op s →
      StepPosix prof s pid op res s'

  | errFSM {s s' : FSState} {pid : Pid} {op : PosixOp} {e : Errno} :
      .err s' e ∈ evalOp prof pid op s →
      StepPosix prof s pid op (.err e) s'

  | shortRead {s sDet : FSState} {pid : Pid} {fd len k : Nat}
      {proc : ProcState} {fe : FdEntry} {ofd : OpenFileDesc} {bs : List UInt8} :
      .ok sDet (.okBytes bs) ∈ evalOp prof pid (.read fd len) s →
      s.procs.get pid = some proc →
      proc.fds.get fd = some fe →
      s.openFiles.get fe.ofd = some ofd →
      0 < k → k ≤ bs.length →
      StepPosix prof s pid (.read fd len) (.okBytes (bs.take k))
        (s.setOfd fe.ofd { ofd with offset := ofd.offset + k })

  | shortWrite {s st sDet : FSState} {ts : Timestamp} {pid : Pid} {fd k base : Nat}
      {data : List UInt8} {proc : ProcState} {fe : FdEntry} {ofd : OpenFileDesc}
      {node : Inode} {oldBs : List UInt8} :
      .ok sDet (.okNat data.length) ∈ evalOp prof pid (.write fd data) s →
      s.procs.get pid = some proc →
      proc.fds.get fd = some fe →
      s.openFiles.get fe.ofd = some ofd →
      s.inodes.get ofd.ino = some node →
      node.data = .file oldBs →
      base = (if ofd.append then oldBs.length else ofd.offset) →
      s.tickClock = (st, ts) →
      0 < k → k ≤ data.length →
      StepPosix prof s pid (.write fd data) (.okNat k)
        ((st.setInode ofd.ino { node with mode := clearSetidOnWrite proc node, data := .file (writeAtOffset oldBs base (data.take k)), mtime := ts, ctime := ts }).setOfd
          fe.ofd { ofd with offset := base + k })

  | readdirPerm {s s' : FSState} {pid : Pid} {fd : Fd} {es es' : List DirEntry} :
      .ok s' (.okEntries es) ∈ evalOp prof pid (.readdir fd) s →
      List.Perm es es' →
      StepPosix prof s pid (.readdir fd) (.okEntries es') s'

theorem execOp_sound {prof : OsProfile} {s : FSState} {pid : Pid} {op : PosixOp}
    (h : evalOp prof pid op s ≠ [])
    (hspec : ∀ msg, (evalOp prof pid op s).head? ≠ some (.unspecified msg)) :
    StepPosix prof s pid op (execOp prof s pid op).2 (execOp prof s pid op).1 := by
  cases he : evalOp prof pid op s with
  | nil => exact absurd he h
  | cons o rest =>
    cases o with
    | ok s' res =>
      have : execOp prof s pid op = (s', res) := by simp [execOp, he]
      rw [this]
      exact .okFSM (by simp [he])
    | err s' e =>
      have : execOp prof s pid op = (s', .err e) := by simp [execOp, he]
      rw [this]
      exact .errFSM (by simp [he])
    | unspecified msg =>
      exact absurd (by simp [he]) (hspec msg)

end BashLean.PosixFS
