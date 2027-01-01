-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Directory

namespace BashLean.PosixFS

/-! ## Master Nondeterministic Evaluator (`evalOp`) -/

def evalOp (prof : OsProfile) (pid : Pid) (op : PosixOp) : FSM PosixResult := fun s =>
  match op with
  | .createProc newPid uid gid umask groups =>
    match s.procs.get newPid with
    | some _ => [.err s .EEXIST]
    | none =>
      let proc : ProcState := ⟨uid, gid, umask &&& Mode.RWX_MASK, FSState.rootIno, [], groups⟩
      [.ok (s.setProc newPid proc) .okUnit]

  | .addGroup gid =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      let gs := if proc.groups.contains gid then proc.groups else gid :: proc.groups
      [.ok (s.setProc pid { proc with groups := gs }) .okUnit]

  | .chdir path =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path true with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | some node =>
          if node.kind != .dir then [.err s .ENOTDIR]
          else if !checkPerm proc node false false true then [.err s .EACCES]
          else [.ok (s.setProc pid { proc with cwd := ino }) .okUnit]
        | none => [.err s .ENOENT]

  | .fchdir fd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (_, ofd, node) =>
        if node.kind != .dir then [.err s .ENOTDIR]
        else if !checkPerm proc node false false true then [.err s .EACCES]
        else [.ok (s.setProc pid { proc with cwd := ofd.ino }) .okUnit]

  | .umask mask =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      let old := proc.umask
      [.ok (s.setProc pid { proc with umask := mask &&& Mode.RWX_MASK }) (.okNat old.toNat)]

  | .execve =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok _ => [.ok (closeCloexecFds s pid) .okUnit]

  | .open path flags mode =>
    evalOpenAt prof pid none path flags mode s

  | .openat dirfd path flags mode =>
    evalOpenAt prof pid dirfd path flags mode s

  | .close fd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match closeFdInState s pid proc fd with
      | none => [.err s .EBADF]
      | some s' => [.ok s' .okUnit]

  | .dup fd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match proc.fds.get fd with
      | none => [.err s .EBADF]
      | some fe =>
        let (s', newFd) := allocFd s pid proc fe.ofd false
        [.ok s' (.okFd newFd)]

  | .dup2 oldfd newfd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match proc.fds.get oldfd with
      | none => [.err s .EBADF]
      | some fe =>
        if oldfd == newfd then [.ok s (.okFd newfd)]
        else
          let s1 := (closeFdInState s pid proc newfd).getD s
          let p1 := (s1.procs.get pid).getD proc
          let p2 := { p1 with fds := p1.fds.set newfd ⟨fe.ofd, false⟩ }
          let s2 := { s1.setProc pid p2 with nextFd := max s1.nextFd (newfd + 1) }
          [.ok s2 (.okFd newfd)]

  | .dup3 oldfd newfd cloexec =>
    if oldfd == newfd then [.err s .EINVAL]
    else
      match lookupProc s pid with
      | .error e => [.err s e]
      | .ok proc =>
        match proc.fds.get oldfd with
        | none => [.err s .EBADF]
        | some fe =>
          let s1 := (closeFdInState s pid proc newfd).getD s
          let p1 := (s1.procs.get pid).getD proc
          let p2 := { p1 with fds := p1.fds.set newfd ⟨fe.ofd, cloexec⟩ }
          let s2 := { s1.setProc pid p2 with nextFd := max s1.nextFd (newfd + 1) }
          [.ok s2 (.okFd newfd)]

  | .read fd len =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (oid, ofd, node) =>
        if !ofd.canRead then [.err s .EBADF]
        else
          match node.data with
          | .dir _ _ => [.err s .EISDIR]
          | .file bs =>
            let chunk := readSlice bs ofd.offset len
            let ofd' := { ofd with offset := ofd.offset + chunk.length }
            [.ok (s.setOfd oid ofd') (.okBytes chunk)]
          | .symlink _ => [.err s .EINVAL]

  | .pread fd len off =>
    if off < 0 then [.err s .EINVAL]
    else
      match lookupProc s pid with
      | .error e => [.err s e]
      | .ok proc =>
        match lookupFd s proc fd with
        | .error e => [.err s e]
        | .ok (_, ofd, node) =>
          if !ofd.canRead then [.err s .EBADF]
          else
            match node.data with
            | .dir _ _ => [.err s .EISDIR]
            | .file bs => [.ok s (.okBytes (readSlice bs off.toNat len))]
            | .symlink _ => [.err s .EINVAL]

  | .write fd data =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (oid, ofd, node) =>
        if !ofd.canWrite then [.err s .EBADF]
        else
          match node.data with
          | .dir _ _ => [.err s .EISDIR]
          | .file bs =>
            let (st, ts) := s.tickClock
            let base := if ofd.append then bs.length else ofd.offset
            let bs' := writeAtOffset bs base data
            let m' := clearSetidOnWrite proc node
            let s1 := st.setInode ofd.ino { node with mode := m', data := .file bs', mtime := ts, ctime := ts }
            let ofd' := { ofd with offset := base + data.length }
            [.ok (s1.setOfd oid ofd') (.okNat data.length)]
          | .symlink _ => [.err s .EINVAL]

  | .pwrite fd off data =>
    if off < 0 then [.err s .EINVAL]
    else
      match lookupProc s pid with
      | .error e => [.err s e]
      | .ok proc =>
        match lookupFd s proc fd with
        | .error e => [.err s e]
        | .ok (_, ofd, node) =>
          if !ofd.canWrite then [.err s .EBADF]
          else
            match node.data with
            | .dir _ _ => [.err s .EISDIR]
            | .file bs =>
              let (st, ts) := s.tickClock
              let bs' := writeAtOffset bs off.toNat data
              let m' := clearSetidOnWrite proc node
              [.ok (st.setInode ofd.ino { node with mode := m', data := .file bs', mtime := ts, ctime := ts }) (.okNat data.length)]
            | .symlink _ => [.err s .EINVAL]

  | .lseek fd whence off =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (oid, ofd, node) =>
        match whence with
        | .data =>
          if off < 0 then [.err s .ENXIO]
          else
            let limit : Nat :=
              if node.kind == .dir && prof.traits.dirSeekDataHoleMaxLfs then 0x7fffffffffffffff
              else node.size
            let reqOff := off.toNat
            if reqOff < limit then
              let dp := if reqOff == 0 then 0 else ofd.dirPos
              [.ok (s.setOfd oid { ofd with offset := reqOff, dirPos := dp }) (.okNat reqOff)]
            else [.err s .ENXIO]
        | .hole =>
          if off < 0 then [.err s .ENXIO]
          else
            let limit : Nat :=
              if node.kind == .dir && prof.traits.dirSeekDataHoleMaxLfs then 0x7fffffffffffffff
              else node.size
            let reqOff := off.toNat
            if reqOff < limit then
              let dp := if limit == 0 then 0 else ofd.dirPos
              [.ok (s.setOfd oid { ofd with offset := limit, dirPos := dp }) (.okNat limit)]
            else [.err s .ENXIO]
        | .set =>
          if off < 0 then [.err s .EINVAL]
          else
            let newOff := off.toNat
            let dp := if newOff == 0 then 0 else ofd.dirPos
            [.ok (s.setOfd oid { ofd with offset := newOff, dirPos := dp }) (.okNat newOff)]
        | .cur =>
          let target : Int := Int.ofNat ofd.offset + off
          if target < 0 then [.err s .EINVAL]
          else
            let newOff := target.toNat
            let dp := if newOff == 0 then 0 else ofd.dirPos
            [.ok (s.setOfd oid { ofd with offset := newOff, dirPos := dp }) (.okNat newOff)]
        | .end_ =>
          let target : Int := Int.ofNat node.size + off
          if target < 0 then [.err s .EINVAL]
          else
            let newOff := target.toNat
            let dp := if newOff == 0 then 0 else ofd.dirPos
            [.ok (s.setOfd oid { ofd with offset := newOff, dirPos := dp }) (.okNat newOff)]

  | .ftruncate fd size =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (_, ofd, node) =>
        if !ofd.canWrite then [.err s .EINVAL]
        else
          match node.data with
          | .dir _ _ => [.err s .EINVAL]
          | .file bs =>
            let (st, ts) := s.tickClock
            let m' := clearSetidOnWrite proc node
            [.ok (st.setInode ofd.ino { node with mode := m', data := .file (truncateBytes bs size), mtime := ts, ctime := ts }) .okUnit]
          | .symlink _ => [.err s .EINVAL]

  | .truncate path size =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path true with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | none => [.err s .ENOENT]
        | some node =>
          match node.data with
          | .dir _ _ => [.err s .EISDIR]
          | .file bs =>
            if !checkPerm proc node false true false then [.err s .EACCES]
            else
              let (st, ts) := s.tickClock
              let m' := clearSetidOnWrite proc node
              [.ok (st.setInode ino { node with mode := m', data := .file (truncateBytes bs size), mtime := ts, ctime := ts }) .okUnit]
          | .symlink _ => [.err s .EINVAL]

  | .fsync fd | .fdatasync fd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok _ => [.ok s .okUnit]

  | .stat path =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path true with
      | .error e => [.err s e]
      | .ok ino =>
        match s.statOf ino with
        | some st => [.ok s (.okStat st)]
        | none    => [.err s .ENOENT]

  | .lstat path =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path false with
      | .error e => [.err s e]
      | .ok ino =>
        match s.statOf ino with
        | some st => [.ok s (.okStat st)]
        | none    => [.err s .ENOENT]

  | .fstat fd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (_, ofd, _) =>
        match s.statOf ofd.ino with
        | some st => [.ok s (.okStat st)]
        | none    => [.err s .ENOENT]

  | .fstatat dirfd path flags =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      if flags.emptyPath && path == "" then
        match dirfd with
        | none =>
          match s.statOf proc.cwd with
          | some st => [.ok s (.okStat st)]
          | none    => [.err s .ENOENT]
        | some dfd =>
          match lookupFd s proc dfd with
          | .error e => [.err s e]
          | .ok (_, ofd, _) =>
            match s.statOf ofd.ino with
            | some st => [.ok s (.okStat st)]
            | none    => [.err s .ENOENT]
      else
        match resolveDirfd s proc dirfd with
        | .error e => [.err s e]
        | .ok base =>
          match resolveAt prof.traits s proc base path (!flags.symlinkNoFollow) with
          | .error e => [.err s e]
          | .ok ino =>
            match s.statOf ino with
            | some st => [.ok s (.okStat st)]
            | none    => [.err s .ENOENT]

  | .chmod path mode =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path true with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | none => [.err s .ENOENT]
        | some node =>
          if proc.uid != 0 && proc.uid != node.uid then [.err s .EPERM]
          else
            let (st, ts) := s.tickClock
            let m' := effectiveChmodMode proc node mode
            [.ok (st.setInode ino { node with mode := m', ctime := ts }) .okUnit]

  | .fchmod fd mode =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (_, ofd, node) =>
        if proc.uid != 0 && proc.uid != node.uid then [.err s .EPERM]
        else
          let (st, ts) := s.tickClock
          let m' := effectiveChmodMode proc node mode
          [.ok (st.setInode ofd.ino { node with mode := m', ctime := ts }) .okUnit]

  | .fchmodat dirfd path mode flags =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveDirfd s proc dirfd with
      | .error e => [.err s e]
      | .ok base =>
        match resolveAt prof.traits s proc base path (!flags.symlinkNoFollow) with
        | .error e => [.err s e]
        | .ok ino =>
          match s.inodes.get ino with
          | none => [.err s .ENOENT]
          | some node =>
            if flags.symlinkNoFollow && node.kind == .symlink then [.err s .EOPNOTSUPP]
            else if proc.uid != 0 && proc.uid != node.uid then [.err s .EPERM]
            else
              let (st, ts) := s.tickClock
              let m' := effectiveChmodMode proc node mode
              [.ok (st.setInode ino { node with mode := m', ctime := ts }) .okUnit]

  | .chown path uid gid =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path true with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | none => [.err s .ENOENT]
        | some node =>
          if proc.uid != 0 && (uid != node.uid || proc.uid != node.uid || !inGroup proc gid) then
            [.err s .EPERM]
          else
            let (st, ts) := s.tickClock
            let m' := clearSetidOnChown node
            [.ok (st.setInode ino { node with mode := m', uid := uid, gid := gid, ctime := ts }) .okUnit]

  | .fchown fd uid gid =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (_, ofd, node) =>
        if proc.uid != 0 && (uid != node.uid || proc.uid != node.uid || !inGroup proc gid) then
          [.err s .EPERM]
        else
          let (st, ts) := s.tickClock
          let m' := clearSetidOnChown node
          [.ok (st.setInode ofd.ino { node with mode := m', uid := uid, gid := gid, ctime := ts }) .okUnit]

  | .fchownat dirfd path uidOpt gidOpt flags =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      let targetIno? : Except Errno InodeId :=
        if path == "" && flags.emptyPath then
          match dirfd with
          | none => .ok proc.cwd
          | some dfd => (lookupFd s proc dfd).map fun (_, ofd, _) => ofd.ino
        else do
          let base ← resolveDirfd s proc dirfd
          resolveAt prof.traits s proc base path (!flags.symlinkNoFollow)
      match targetIno? with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | none => [.err s .ENOENT]
        | some node =>
          let newUid := uidOpt.getD node.uid
          let newGid := gidOpt.getD node.gid
          if proc.uid != 0 && (newUid != node.uid || proc.uid != node.uid || (newGid != node.gid && !inGroup proc newGid)) then
            [.err s .EPERM]
          else
            let (st, ts) := s.tickClock
            let m' := clearSetidOnChown node
            [.ok (st.setInode ino { node with mode := m', uid := newUid, gid := newGid, ctime := ts }) .okUnit]

  | .fdupfd fd minFd cloexec =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match proc.fds.get fd with
      | none => [.err s .EBADF]
      | some fe =>
        let (s', newFd) := allocFdFrom s pid proc minFd fe.ofd cloexec
        [.ok s' (.okFd newFd)]

  | .fgetfd fd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match proc.fds.get fd with
      | none => [.err s .EBADF]
      | some fe => [.ok s (.okBool fe.cloexec)]

  | .fsetfd fd cloexec =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match proc.fds.get fd with
      | none => [.err s .EBADF]
      | some fe =>
        let proc' := { proc with fds := proc.fds.set fd { fe with cloexec := cloexec } }
        [.ok (s.setProc pid proc') .okUnit]

  | .fgetfl fd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (_, ofd, _) =>
        let acc :=
          if ofd.canRead && ofd.canWrite then AccessMode.rdwr
          else if ofd.canWrite then AccessMode.wronly
          else AccessMode.rdonly
        [.ok s (.okStatusFlags acc ofd.append ofd.nonblock ofd.sync)]

  | .fsetfl fd append nonblock =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (oid, ofd, _) =>
        let ofd' := { ofd with append := append, nonblock := nonblock }
        [.ok (s.setOfd oid ofd') .okUnit]

  | .utimensat dirfd pathOpt atArg mtArg flags =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      let targetIno? : Except Errno InodeId :=
        match pathOpt with
        | none =>
          match dirfd with
          | none => .ok proc.cwd
          | some dfd => (lookupFd s proc dfd).map fun (_, ofd, _) => ofd.ino
        | some path => do
          let base ← resolveDirfd s proc dirfd
          resolveAt prof.traits s proc base path (!flags.symlinkNoFollow)
      match targetIno? with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | none => [.err s .ENOENT]
        | some node =>
          let bothNow := atArg == .now && mtArg == .now
          let canTouch := proc.uid == 0 || proc.uid == node.uid || (bothNow && checkPerm proc node false true false)
          if !canTouch then [.err s (if bothNow then .EACCES else .EPERM)]
          else
            let (st, ts) := s.tickClock
            match resolveTimespec atArg node.atime ts, resolveTimespec mtArg node.mtime ts with
            | .error e, _ => [.err s e]
            | _, .error e => [.err s e]
            | .ok a', .ok m' =>
              [.ok (st.setInode ino { node with atime := a', mtime := m', ctime := ts }) .okUnit]

  | .access path mask =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path true with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | none => [.err s .ENOENT]
        | some node =>
          if checkPerm proc node mask.wantR mask.wantW mask.wantX then [.ok s .okUnit]
          else [.err s .EACCES]

  | .faccessat dirfd path mask flags =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveDirfd s proc dirfd with
      | .error e => [.err s e]
      | .ok base =>
        match resolveAt prof.traits s proc base path (!flags.symlinkNoFollow) with
        | .error e => [.err s e]
        | .ok ino =>
          match s.inodes.get ino with
          | none => [.err s .ENOENT]
          | some node =>
            if checkPerm proc node mask.wantR mask.wantW mask.wantX then [.ok s .okUnit]
            else [.err s .EACCES]

  | .mkdir path mode => evalMkdirAt prof pid none path mode s
  | .mkdirat dirfd path mode => evalMkdirAt prof pid dirfd path mode s
  | .rmdir path => evalRmdirAt prof pid none path s
  | .unlink path => evalUnlinkAt prof pid none path {} s
  | .unlinkat dirfd path flags => evalUnlinkAt prof pid dirfd path flags s

  | .link oldPath newPath =>
    match prof.traits.linkFollowsSymlinkDefault with
    | some flw => evalLinkAt prof pid none oldPath none newPath flw s
    | none =>
      evalLinkAt prof pid none oldPath none newPath false s ++
      evalLinkAt prof pid none oldPath none newPath true s

  | .linkat oldDirfd oldPath newDirfd newPath flags =>
    evalLinkAt prof pid oldDirfd oldPath newDirfd newPath flags.symlinkFollow s

  | .symlink target linkPath => evalSymlinkAt prof pid target none linkPath s
  | .symlinkat target newDirfd linkPath => evalSymlinkAt prof pid target newDirfd linkPath s

  | .readlink path =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path false with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | some ⟨.symlink, _, _, _, .symlink tgt, _, _, _, _⟩ => [.ok s (.okString tgt)]
        | some _ => [.err s .EINVAL]
        | none   => [.err s .ENOENT]

  | .readlinkat dirfd path =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveDirfd s proc dirfd with
      | .error e => [.err s e]
      | .ok base =>
        match resolveAt prof.traits s proc base path false with
        | .error e => [.err s e]
        | .ok ino =>
          match s.inodes.get ino with
          | some ⟨.symlink, _, _, _, .symlink tgt, _, _, _, _⟩ => [.ok s (.okString tgt)]
          | some _ => [.err s .EINVAL]
          | none   => [.err s .ENOENT]

  | .rename oldPath newPath => evalRenameAt2 prof pid none oldPath none newPath {} s
  | .renameat oldDirfd oldPath newDirfd newPath => evalRenameAt2 prof pid oldDirfd oldPath newDirfd newPath {} s
  | .renameat2 oldDirfd oldPath newDirfd newPath flags => evalRenameAt2 prof pid oldDirfd oldPath newDirfd newPath flags s

  | .readdir fd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (oid, ofd, node) =>
        if !ofd.canRead then [.err s .EBADF]
        else
          match node.data with
          | .dir _ es =>
            let all := buildDirEntries s es
            let rest := all.drop ofd.dirPos
            [.ok (s.setOfd oid { ofd with dirPos := all.length }) (.okEntries rest)]
          | _ => [.err s .ENOTDIR]

  | .rewinddir fd =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (oid, ofd, node) =>
        match node.data with
        | .dir _ _ => [.ok (s.setOfd oid { ofd with dirPos := 0 }) .okUnit]
        | _ => [.err s .ENOTDIR]

  | .setLock fd ltype range =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (_, ofd, _) => evalSetLock s ofd.ino ofd (.pid pid) ltype range

  | .getLock fd ltype range =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (_, ofd, _) => evalGetLock s ofd.ino (.pid pid) ltype range

  | .setOfdLock fd ltype range =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (oid, ofd, _) => evalSetLock s ofd.ino ofd (.ofd oid) ltype range

  | .getOfdLock fd ltype range =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match lookupFd s proc fd with
      | .error e => [.err s e]
      | .ok (oid, ofd, _) => evalGetLock s ofd.ino (.ofd oid) ltype range

  | .setxattr path name val flags =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      if name == "" || name.contains '\x00' then [.err s .EINVAL]
      else
        match resolveAt prof.traits s proc proc.cwd path true with
        | .error e => [.err s e]
        | .ok ino =>
          match s.inodes.get ino with
          | none => [.err s .ENOENT]
          | some node =>
            if !checkPerm proc node false true false then [.err s .EACCES]
            else
              let exists_ := (node.xattrs.get name).isSome
              match flags with
              | .create =>
                if exists_ then [.err s .EEXIST]
                else
                  let (st, ts) := s.tickClock
                  [.ok (st.setInode ino { node with xattrs := node.xattrs.set name val, ctime := ts }) .okUnit]
              | .replace =>
                if !exists_ then [.err s .ENODATA]
                else
                  let (st, ts) := s.tickClock
                  [.ok (st.setInode ino { node with xattrs := node.xattrs.set name val, ctime := ts }) .okUnit]
              | .default =>
                let (st, ts) := s.tickClock
                [.ok (st.setInode ino { node with xattrs := node.xattrs.set name val, ctime := ts }) .okUnit]

  | .getxattr path name =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path true with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | none => [.err s .ENOENT]
        | some node =>
          if !checkPerm proc node true false false then [.err s .EACCES]
          else
            match node.xattrs.get name with
            | some bs => [.ok s (.okBytes bs)]
            | none    => [.err s .ENODATA]

  | .listxattr path =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path true with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | none => [.err s .ENOENT]
        | some node =>
          if !checkPerm proc node true false false then [.err s .EACCES]
          else [.ok s (.okStrings node.xattrs.keys)]

  | .removexattr path name =>
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveAt prof.traits s proc proc.cwd path true with
      | .error e => [.err s e]
      | .ok ino =>
        match s.inodes.get ino with
        | none => [.err s .ENOENT]
        | some node =>
          if !checkPerm proc node false true false then [.err s .EACCES]
          else
            match node.xattrs.get name with
            | none => [.err s .ENODATA]
            | some _ =>
              let (st, ts) := s.tickClock
              [.ok (st.setInode ino { node with xattrs := node.xattrs.erase name, ctime := ts }) .okUnit]


end BashLean.PosixFS
