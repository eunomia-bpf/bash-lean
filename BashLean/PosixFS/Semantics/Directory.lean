-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Open

namespace BashLean.PosixFS

/-! ## Core Syscall Evaluation Helpers (`FSM`) -/

def evalOpenAt (prof : OsProfile) (pid : Pid) (dirfd : Option Fd)
    (path : String) (flags : OpenFlags) (mode : UInt32) : FSM PosixResult := fun s =>
  match lookupProc s pid with
  | .error e => [.err s e]
  | .ok proc =>
    match resolveDirfd s proc dirfd with
    | .error e => [.err s e]
    | .ok base =>
      if flags.creat then
        if flags.directory && prof.traits.openCreatDirectoryEinval then
          [.err s .EINVAL]
        else if flags.directory && prof == .posix then
          .err s .EINVAL :: openCreatAux prof pid proc base path flags mode SYMLOOP_MAX s
        else
          openCreatAux prof pid proc base path flags mode SYMLOOP_MAX s
      else
        match resolveAtFuel prof.traits s proc base path (!flags.noFollow) SYMLOOP_MAX with
        | .error e => [.err s e]
        | .ok (ino, _) =>
          match s.inodes.get ino with
          | some ⟨.symlink, _, _, _, _, _, _, _, _⟩ =>
            if flags.noFollow then [.err s .ELOOP]
            else openExisting prof pid proc ino flags false s
          | some _ => openExisting prof pid proc ino flags false s
          | none => [.err s .ENOENT]

def evalMkdirAt (prof : OsProfile) (pid : Pid) (dirfd : Option Fd)
    (path : String) (mode : UInt32) : FSM PosixResult := fun s =>
  match lookupProc s pid with
  | .error e => [.err s e]
  | .ok proc =>
    match resolveDirfd s proc dirfd with
    | .error e => [.err s e]
    | .ok base =>
      match resolveParentAt prof.traits s proc base path with
      | .error .EBUSY => [.err s .EEXIST]
      | .error .ENOTDIR =>
        if prof.traits.mkdirTrailingSlashFileEexist && path.endsWith "/" then
          match resolveAt prof.traits s proc base (stripTrailingSlashes path) true with
          | .ok _ => [.err s .EEXIST]
          | .error _ => [.err s .ENOTDIR]
        else [.err s .ENOTDIR]
      | .error e => [.err s e]
      | .ok (parent, name, _) =>
        if name == "." || name == ".." then [.err s .EEXIST]
        else if !isValidComponent name then [.err s .EINVAL]
        else
          match s.inodes.get parent with
          | some pnode =>
            match pnode.data with
            | .dir pp es =>
              if !checkPerm proc pnode false false true then [.err s .EACCES]
              else
                match es.get name with
                | some _ => [.err s .EEXIST]
                | none =>
                  if !s.isLinkedDir parent then [.err s .ENOENT]
                  else if !checkPerm proc pnode false true false then [.err s .EACCES]
                  else
                    let (st, ts) := s.tickClock
                    let (newGid, effMode) := inheritCreateGidAndMode prof.traits proc pnode true mode
                    let newIno := st.nextIno
                    let newDir : Inode := ⟨.dir, effMode, proc.uid, newGid, .dir (some parent) [], ts, ts, ts, []⟩
                    let s1 : FSState :=
                      { st with
                          inodes  := (st.inodes.set newIno newDir).set parent
                                       { pnode with data := .dir pp (es.set name newIno), mtime := ts, ctime := ts }
                          nextIno := newIno + 1 }
                    [.ok s1 .okUnit]
            | _ => [.err s .ENOTDIR]
          | none => [.err s .ENOTDIR]

def evalRmdirAt (prof : OsProfile) (pid : Pid) (dirfd : Option Fd)
    (path : String) : FSM PosixResult := fun s =>
  match lookupProc s pid with
  | .error e => [.err s e]
  | .ok proc =>
    match resolveDirfd s proc dirfd with
    | .error e => [.err s e]
    | .ok base =>
      match resolveParentAt prof.traits s proc base path with
      | .error e => [.err s e]
      | .ok (parent, name, _) =>
        if name == "." then [.err s .EINVAL]
        else if name == ".." then
          if parent == FSState.rootIno then [.err s .EBUSY]
          else
            match s.inodes.get parent with
            | some ⟨.dir, _, _, _, .dir (some _) _, _, _, _, _⟩ =>
              prof.traits.rmdirNotEmptyErrnos.map (.err s)
            | _ => [.err s .ENOTEMPTY]
        else
          match s.inodes.get parent with
          | some pnode =>
            match pnode.data with
            | .dir pp es =>
              if !checkPerm proc pnode false false true then [.err s .EACCES]
              else
                match es.get name with
                | none => [.err s .ENOENT]
                | some child =>
                  if child == FSState.rootIno then [.err s .EBUSY]
                  else
                    match s.inodes.get child with
                    | none => [.err s .ENOENT]
                    | some cnode =>
                      match cnode.data with
                      | .dir _ ces =>
                        let errs : List (Errno × Bool) :=
                          [ (.EACCES,    !checkPerm proc pnode false true false)
                          , (.EPERM,     !checkSticky prof.traits proc pnode cnode) ]
                        let notEmpty := !ces.isEmpty
                        if errs.any Prod.snd then
                          (FSM.checkErrors prof errs >>= fun _ => FSM.pure .okUnit) s
                        else if notEmpty then
                          prof.traits.rmdirNotEmptyErrnos.map (.err s)
                        else
                          let (st, ts) := s.tickClock
                          [.ok (st.setInode parent { pnode with data := .dir pp (es.erase name), mtime := ts, ctime := ts }) .okUnit]
                      | _ => [.err s .ENOTDIR]
            | _ => [.err s .ENOTDIR]
          | none => [.err s .ENOTDIR]

def evalUnlinkAt (prof : OsProfile) (pid : Pid) (dirfd : Option Fd)
    (path : String) (flags : AtFlags) : FSM PosixResult := fun s =>
  if flags.removeDir then
    evalRmdirAt prof pid dirfd path s
  else
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveDirfd s proc dirfd with
      | .error e => [.err s e]
      | .ok base =>
        match resolveParentAt prof.traits s proc base path with
        | .error .EBUSY => prof.traits.unlinkDirErrnos.map (.err s)
        | .error e => [.err s e]
        | .ok (parent, name, trailingSlash) =>
          if name == "." || name == ".." then prof.traits.unlinkDirErrnos.map (.err s)
          else
            match s.inodes.get parent with
            | some pnode =>
              match pnode.data with
              | .dir pp es =>
                if !checkPerm proc pnode false false true then [.err s .EACCES]
                else
                  match es.get name with
                  | none => [.err s .ENOENT]
                  | some child =>
                    match s.inodes.get child with
                    | none => [.err s .ENOENT]
                    | some cnode =>
                      if cnode.kind == .dir then prof.traits.unlinkDirErrnos.map (.err s)
                      else if trailingSlash then [.err s .ENOTDIR]
                      else if !checkPerm proc pnode false true false then [.err s .EACCES]
                      else if !checkSticky prof.traits proc pnode cnode then [.err s .EPERM]
                      else
                        let (st, ts) := s.tickClock
                        let s1 := st.setInode parent { pnode with data := .dir pp (es.erase name), mtime := ts, ctime := ts }
                        let s2 := s1.setInode child { cnode with ctime := ts }
                        [.ok s2 .okUnit]
              | _ => [.err s .ENOTDIR]
            | none => [.err s .ENOTDIR]

def evalLinkAt (prof : OsProfile) (pid : Pid)
    (oldDirfd : Option Fd) (oldPath : String)
    (newDirfd : Option Fd) (newPath : String)
    (follow : Bool) : FSM PosixResult := fun s =>
  match lookupProc s pid with
  | .error e => [.err s e]
  | .ok proc =>
    match resolveDirfd s proc oldDirfd, resolveDirfd s proc newDirfd with
    | .error e, _ => [.err s e]
    | _, .error e => [.err s e]
    | .ok oldBase, .ok newBase =>
      match resolveAt prof.traits s proc oldBase oldPath follow with
      | .error e => [.err s e]
      | .ok target =>
        match s.inodes.get target with
        | none => [.err s .ENOENT]
        | some tnode =>
          match resolveParentAt prof.traits s proc newBase newPath with
          | .error .EBUSY => [.err s .EEXIST]
          | .error e => [.err s e]
          | .ok (dstParent, dstName, trailingSlash) =>
            if !isValidComponent dstName then [.err s .EEXIST]
            else
              match s.inodes.get dstParent with
              | some dnode =>
                match dnode.data with
                | .dir dp des =>
                  if !checkPerm proc dnode false false true then [.err s .EACCES]
                  else
                    match des.get dstName with
                    | some _ => [.err s .EEXIST]
                    | none =>
                      if trailingSlash then [.err s .ENOTDIR]
                      else if !s.isLinkedDir dstParent then [.err s .ENOENT]
                      else if !checkPerm proc dnode false true false then [.err s .EACCES]
                      else if tnode.kind == .dir then [.err s .EPERM]
                      else
                        let (st, ts) := s.tickClock
                        let s1 := st.setInode dstParent { dnode with data := .dir dp (des.set dstName target), mtime := ts, ctime := ts }
                        let s2 := s1.setInode target { tnode with ctime := ts }
                        [.ok s2 .okUnit]
                | _ => [.err s .ENOTDIR]
              | none => [.err s .ENOTDIR]

def evalSymlinkAt (prof : OsProfile) (pid : Pid)
    (target : String) (newDirfd : Option Fd) (linkPath : String) : FSM PosixResult := fun s =>
  match lookupProc s pid with
  | .error e => [.err s e]
  | .ok proc =>
    if target == "" then [.err s .ENOENT]
    else if target.contains '\x00' then [.err s .EINVAL]
    else
      match resolveDirfd s proc newDirfd with
      | .error e => [.err s e]
      | .ok base =>
        match resolveParentAt prof.traits s proc base linkPath with
        | .error .EBUSY => [.err s .EEXIST]
        | .error e => [.err s e]
        | .ok (parent, name, trailingSlash) =>
          if !isValidComponent name then [.err s .EEXIST]
          else
            match s.inodes.get parent with
            | some pnode =>
              match pnode.data with
              | .dir pp es =>
                if !checkPerm proc pnode false false true then [.err s .EACCES]
                else
                  match es.get name with
                  | some _ => [.err s .EEXIST]
                  | none =>
                    if trailingSlash then [.err s .ENOENT]
                    else if !s.isLinkedDir parent then [.err s .ENOENT]
                    else if !checkPerm proc pnode false true false then [.err s .EACCES]
                    else
                      let (st, ts) := s.tickClock
                      let newIno := st.nextIno
                      let sym : Inode := ⟨.symlink, Mode.RWX_MASK, proc.uid, proc.gid, .symlink target, ts, ts, ts, []⟩
                      let s1 : FSState :=
                        { st with
                            inodes  := (st.inodes.set newIno sym).set parent
                                         { pnode with data := .dir pp (es.set name newIno), mtime := ts, ctime := ts }
                            nextIno := newIno + 1 }
                      [.ok s1 .okUnit]
              | _ => [.err s .ENOTDIR]
            | none => [.err s .ENOTDIR]

/-- Perform an atomic `rename`/`renameat`/`renameat2` (incl. `RENAME_NOREPLACE` & `RENAME_EXCHANGE`). -/
def evalRenameAt2 (prof : OsProfile) (pid : Pid)
    (oldDirfd : Option Fd) (oldPath : String)
    (newDirfd : Option Fd) (newPath : String)
    (flags : RenameFlags) : FSM PosixResult := fun s =>
  if flags.noreplace && flags.exchange then [.err s .EINVAL]
  else
    match lookupProc s pid with
    | .error e => [.err s e]
    | .ok proc =>
      match resolveDirfd s proc oldDirfd, resolveDirfd s proc newDirfd with
      | .error e, _ => [.err s e]
      | _, .error e => [.err s e]
      | .ok oldBase, .ok newBase =>
        match resolveParentAt prof.traits s proc oldBase oldPath with
        | .error e => [.err s e]
        | .ok (srcDir, srcName, srcSlash) =>
          match resolveParentAt prof.traits s proc newBase newPath with
          | .error e => [.err s e]
          | .ok (dstDir, dstName, dstSlash) =>
            if srcName == "." || srcName == ".." || dstName == "." || dstName == ".." then
              [.err s .EBUSY]
            else if !isValidComponent srcName || !isValidComponent dstName then
              [.err s .EINVAL]
            else
              match s.inodes.get srcDir, s.inodes.get dstDir with
              | some snode, some dnode =>
                match snode.data, dnode.data with
                | .dir sp ses, .dir dp des =>
                  if !checkPerm proc snode false true true || !checkPerm proc dnode false true true then
                    [.err s .EACCES]
                  else
                    match ses.get srcName with
                    | none => [.err s .ENOENT]
                    | some srcIno =>
                      if srcIno == FSState.rootIno then [.err s .EBUSY]
                      else
                        match s.inodes.get srcIno with
                        | none => [.err s .ENOENT]
                        | some srcNode =>
                          if !checkSticky prof.traits proc snode srcNode then [.err s .EPERM]
                          else if srcSlash && srcNode.kind != .dir then [.err s .ENOTDIR]
                          else if dstSlash && srcNode.kind != .dir && !flags.exchange then [.err s .ENOTDIR]
                          else if flags.exchange then
                            -- Atomic `RENAME_EXCHANGE`: both entries must exist; swap cleanly.
                            match des.get dstName with
                            | none => [.err s .ENOENT]
                            | some dstIno =>
                              if dstIno == srcIno then [.ok s .okUnit]
                              else if dstIno == FSState.rootIno then [.err s .EBUSY]
                              else
                                match s.inodes.get dstIno with
                                | none => [.err s .ENOENT]
                                | some dstNode =>
                                  if !checkSticky prof.traits proc dnode dstNode then [.err s .EPERM]
                                  else if dstSlash && dstNode.kind != .dir then [.err s .ENOTDIR]
                                  else if srcSlash && dstNode.kind != .dir then [.err s .ENOTDIR]
                                  else
                                    let badSrcAnc := srcNode.kind == .dir && srcDir != dstDir && isSubtreeOf s srcIno dstDir s.nextIno
                                    let badDstAnc := dstNode.kind == .dir && srcDir != dstDir && isSubtreeOf s dstIno srcDir s.nextIno
                                    if badSrcAnc || badDstAnc then [.err s .EINVAL]
                                    else
                                      let (st, ts) := s.tickClock
                                      let s1 :=
                                        if srcDir == dstDir then
                                          st.setInode srcDir { snode with data := .dir sp ((ses.set srcName dstIno).set dstName srcIno), mtime := ts, ctime := ts }
                                        else
                                          (st.setInode srcDir { snode with data := .dir sp (ses.set srcName dstIno), mtime := ts, ctime := ts }).setInode
                                            dstDir { dnode with data := .dir dp (des.set dstName srcIno), mtime := ts, ctime := ts }
                                      let s2 :=
                                        match srcNode.data with
                                        | .dir _ srcEs => s1.setInode srcIno { srcNode with data := .dir (some dstDir) srcEs, ctime := ts }
                                        | _ => s1.setInode srcIno { srcNode with ctime := ts }
                                      let s3 :=
                                        match dstNode.data with
                                        | .dir _ dstEs => s2.setInode dstIno { dstNode with data := .dir (some srcDir) dstEs, ctime := ts }
                                        | _ => s2.setInode dstIno { dstNode with ctime := ts }
                                      [.ok s3 .okUnit]
                          else
                            -- Standard `rename` / `RENAME_NOREPLACE`
                            match des.get dstName with
                            | some dstIno =>
                              if flags.noreplace then [.err s .EEXIST]
                              else if dstIno == srcIno then [.ok s .okUnit]
                              else if dstIno == FSState.rootIno then [.err s .EBUSY]
                              else
                                match s.inodes.get dstIno with
                                | none => [.err s .ENOENT]
                                | some dstNode =>
                                  if !checkSticky prof.traits proc dnode dstNode then [.err s .EPERM]
                                  else
                                    match srcNode.data, dstNode.data with
                                    | .dir _ srcEs, .dir _ dstEs =>
                                      if isSubtreeOf s srcIno dstDir s.nextIno then [.err s .EINVAL]
                                      else if !dstEs.isEmpty then prof.traits.rmdirNotEmptyErrnos.map (.err s)
                                      else
                                        let (st, ts) := s.tickClock
                                        let s1 :=
                                          if srcDir == dstDir then
                                            st.setInode srcDir { snode with data := .dir sp ((ses.erase srcName).set dstName srcIno), mtime := ts, ctime := ts }
                                          else
                                            (st.setInode srcDir { snode with data := .dir sp (ses.erase srcName), mtime := ts, ctime := ts }).setInode
                                              dstDir { dnode with data := .dir dp (des.set dstName srcIno), mtime := ts, ctime := ts }
                                        let s2 := s1.setInode srcIno { srcNode with data := .dir (some dstDir) srcEs, ctime := ts }
                                        [.ok s2 .okUnit]
                                    | .dir _ _, _ =>
                                      if isSubtreeOf s srcIno dstDir s.nextIno then [.err s .EINVAL]
                                      else [.err s .ENOTDIR]
                                    | _, .dir _ _ => [.err s .EISDIR]
                                    | _, _ =>
                                      let (st, ts) := s.tickClock
                                      let s1 :=
                                        if srcDir == dstDir then
                                          st.setInode srcDir { snode with data := .dir sp ((ses.erase srcName).set dstName srcIno), mtime := ts, ctime := ts }
                                        else
                                          (st.setInode srcDir { snode with data := .dir sp (ses.erase srcName), mtime := ts, ctime := ts }).setInode
                                            dstDir { dnode with data := .dir dp (des.set dstName srcIno), mtime := ts, ctime := ts }
                                      let s2 := s1.setInode srcIno { srcNode with ctime := ts }
                                      [.ok s2 .okUnit]
                            | none =>
                              if !s.isLinkedDir dstDir then [.err s .ENOENT]
                              else
                                match srcNode.data with
                                | .dir _ srcEs =>
                                  if isSubtreeOf s srcIno dstDir s.nextIno then [.err s .EINVAL]
                                  else
                                    let (st, ts) := s.tickClock
                                    let s1 :=
                                      if srcDir == dstDir then
                                        st.setInode srcDir { snode with data := .dir sp ((ses.erase srcName).set dstName srcIno), mtime := ts, ctime := ts }
                                      else
                                        (st.setInode srcDir { snode with data := .dir sp (ses.erase srcName), mtime := ts, ctime := ts }).setInode
                                          dstDir { dnode with data := .dir dp (des.set dstName srcIno), mtime := ts, ctime := ts }
                                    let s2 := s1.setInode srcIno { srcNode with data := .dir (some dstDir) srcEs, ctime := ts }
                                    [.ok s2 .okUnit]
                                | _ =>
                                  let (st, ts) := s.tickClock
                                  let s1 :=
                                    if srcDir == dstDir then
                                      st.setInode srcDir { snode with data := .dir sp ((ses.erase srcName).set dstName srcIno), mtime := ts, ctime := ts }
                                    else
                                      (st.setInode srcDir { snode with data := .dir sp (ses.erase srcName), mtime := ts, ctime := ts }).setInode
                                        dstDir { dnode with data := .dir dp (des.set dstName srcIno), mtime := ts, ctime := ts }
                                  let s2 := s1.setInode srcIno { srcNode with ctime := ts }
                                  [.ok s2 .okUnit]
                | _, _ => [.err s .ENOTDIR]
              | _, _ => [.err s .ENOTDIR]

def evalSetLock (s : FSState) (ino : InodeId) (ofd : OpenFileDesc)
    (owner : LockOwner) (ltype : LockType) (range : LockRange) : List (Outcome FSState PosixResult) :=
  match ltype with
  | .unlck =>
    let locks' := splitLocksOut s.locks ino owner range
    [.ok (s.setLocks locks') .okUnit]
  | .rdlck =>
    if !ofd.canRead then [.err s .EBADF]
    else
      let req : PosixLock := ⟨.rdlck, range, owner⟩
      let conflict := s.locks.any fun (i, lk) => i == ino && locksConflict req lk
      if conflict then [.err s .EAGAIN]
      else
        let kept := splitLocksOut s.locks ino owner range
        [.ok (s.setLocks ((ino, req) :: kept)) .okUnit]
  | .wrlck =>
    if !ofd.canWrite then [.err s .EBADF]
    else
      let req : PosixLock := ⟨.wrlck, range, owner⟩
      let conflict := s.locks.any fun (i, lk) => i == ino && locksConflict req lk
      if conflict then [.err s .EAGAIN]
      else
        let kept := splitLocksOut s.locks ino owner range
        [.ok (s.setLocks ((ino, req) :: kept)) .okUnit]

def evalGetLock (s : FSState) (ino : InodeId)
    (owner : LockOwner) (ltype : LockType) (range : LockRange) : List (Outcome FSState PosixResult) :=
  let req : PosixLock := ⟨ltype, range, owner⟩
  let found := s.locks.find? fun (i, lk) => i == ino && locksConflict req lk
  [.ok s (.okLock (found.map Prod.snd))]


end BashLean.PosixFS
