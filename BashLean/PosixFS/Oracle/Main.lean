-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Semantics.Ops

/-!
# Executable Oracle for Differential Validation (`posix-oracle`)

Runs our clean-room POSIX.1-2024 + Linux specification (`evalOp` / `execOp`)
over a tab-separated stdin/stdout protocol so Python/C/Rust harnesses can
validate every step differentially against the live Linux kernel and SibylFS
traces under any `OsProfile` (`linux`, `posix`, `macos`, `freebsd`).

Special control commands:
- `PROFILE\t<linux|posix|macos|freebsd>` — switch active `OsProfile`
- `OUTCOMES\t<op...>` — emit all nondeterministic `evalOp` outcomes (without mutating state)
- `DUMP` — emit canonical sorted filesystem tree dump (paths, kinds, modes, nlinks, sizes)
- `RESET` — reset state to `FSState.init`
- `QUIT` — terminate cleanly

This module is ONLY part of the `posix-oracle` executable and is NOT imported
by the pure `BashLean.PosixFS` library.
-/

open BashLean.PosixFS

private def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def bytesToHex (bs : List UInt8) : String :=
  String.ofList <| bs.flatMap fun b =>
    [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

private def hexToBytes (s : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | c1 :: c2 :: rest => do
      let h1 ← hexVal? c1
      let h2 ← hexVal? c2
      let tl ← go rest
      some (UInt8.ofNat (h1 * 16 + h2) :: tl)
    | [_] => none
  go s.toList

private def pctDecode (s : String) : Option String :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | '%' :: c1 :: c2 :: rest => do
      let h1 ← hexVal? c1
      let h2 ← hexVal? c2
      let tl ← go rest
      some (UInt8.ofNat (h1 * 16 + h2) :: tl)
    | c :: rest => do
      let tl ← go rest
      some (c.toString.toByteArray.data.toList ++ tl)
  match go s.toList with
  | none => none
  | some bs => String.fromUTF8? (ByteArray.mk (Array.mk bs))

private def pctEncode (s : String) : String :=
  String.ofList <| s.toByteArray.data.toList.flatMap fun b =>
    let n := b.toNat
    if (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
       n == 45 || n == 46 || n == 47 || n == 95 then
      [Char.ofNat n]
    else
      ['%', hexDigit (n / 16), hexDigit (n % 16)]

private def parseProfile : String → Option OsProfile
  | "linux"   => some .linux
  | "posix"   => some .posix
  | "macos"   => some .macos
  | "freebsd" => some .freebsd
  | _         => none

private def parseFlags (s : String) : OpenFlags :=
  let toks := s.splitOn ","
  let acc :=
    if toks.contains "rdwr" then AccessMode.rdwr
    else if toks.contains "wronly" then AccessMode.wronly
    else AccessMode.rdonly
  { access    := acc
    creat     := toks.contains "creat"
    excl      := toks.contains "excl"
    trunc     := toks.contains "trunc"
    append    := toks.contains "append"
    noFollow  := toks.contains "nofollow"
    directory := toks.contains "directory"
    cloexec   := toks.contains "cloexec"
    nonblock  := toks.contains "nonblock"
    sync      := toks.contains "sync" || toks.contains "dsync" }

private def parseAtFlags (s : String) : AtFlags :=
  let toks := s.splitOn ","
  { symlinkNoFollow := toks.contains "nofollow"
    symlinkFollow   := toks.contains "follow"
    emptyPath       := toks.contains "empty"
    removeDir       := toks.contains "removedir"
    eaccess         := toks.contains "eaccess" }

private def parseRenameFlags (s : String) : RenameFlags :=
  let toks := s.splitOn ","
  { noreplace := toks.contains "noreplace"
    exchange  := toks.contains "exchange" }

private def parseXattrFlags : String → Option XattrFlags
  | "default" => some .default
  | "create"  => some .create
  | "replace" => some .replace
  | "0"       => some .default
  | "1"       => some .create
  | "2"       => some .replace
  | _         => none

private def parseAccessMask (s : String) : AccessMask :=
  let toks := s.splitOn ","
  { wantR := toks.contains "r"
    wantW := toks.contains "w"
    wantX := toks.contains "x" }

private def parseTimespecArg (s : String) : Option TimespecArg :=
  if s == "omit" then some .omit
  else if s == "now" then some .now
  else
    match s.splitOn ":" with
    | [secS, nsecS] => do
      let sec ← secS.toNat?
      let nsec ← nsecS.toNat?
      some (.set ⟨sec, nsec⟩)
    | _ => none

private def parseOptFd (s : String) : Option (Option Fd) :=
  if s == "AT_FDCWD" || s == "-100" || s == "cwd" then some none
  else (s.toNat?).map some

private def parseOptNat (s : String) : Option (Option Nat) :=
  if s == "-1" || s == "-" || s == "NONE" then some none
  else (s.toNat?).map some

private def parseBoolArg (s : String) : Option Bool :=
  if s == "1" || s == "true" then some true
  else if s == "0" || s == "false" || s == "" then some false
  else none

private def parseOptStr (s : String) : Option (Option String) :=
  if s == "-" || s == "NONE" then some none
  else (pctDecode s).map some

private def parseGroups (s : String) : Option (List Gid) :=
  if s == "" || s == "-" then some []
  else (s.splitOn ",").mapM String.toNat?

private def parseWhence : String → Option SeekWhence
  | "set"  => some .set
  | "cur"  => some .cur
  | "end"  => some .end_
  | "data" => some .data
  | "hole" => some .hole
  | "0"    => some .set
  | "1"    => some .cur
  | "2"    => some .end_
  | "3"    => some .data
  | "4"    => some .hole
  | _      => none

private def parseLockType : String → Option LockType
  | "rdlck" => some .rdlck
  | "wrlck" => some .wrlck
  | "unlck" => some .unlck
  | _       => none

private def accessModeStr : AccessMode → String
  | .rdonly => "rdonly"
  | .wronly => "wronly"
  | .rdwr   => "rdwr"

private def formatResult : PosixResult → String
  | .okUnit        => "OK\tUNIT"
  | .okBool b      => s!"OK\tBOOL\t{if b then "1" else "0"}"
  | .okStatusFlags acc app nb sy =>
    s!"OK\tFLAGS\t{accessModeStr acc},{if app then "1" else "0"},{if nb then "1" else "0"},{if sy then "1" else "0"}"
  | .okFd fd       => s!"OK\tFD\t{fd}"
  | .okNat n       => s!"OK\tNAT\t{n}"
  | .okBytes bs    => s!"OK\tBYTES\t{bytesToHex bs}"
  | .okString str  => s!"OK\tSTR\t{pctEncode str}"
  | .okStrings ss  =>
    s!"OK\tSTRS\t{String.intercalate "," (ss.map pctEncode)}"
  | .okStat st     =>
    s!"OK\tSTAT\t{st.kind.toShortString}\t{st.mode.toNat}\t{st.nlink}\t{st.uid}\t{st.gid}\t{st.size}\t{st.atime.sec}:{st.atime.nsec}\t{st.mtime.sec}:{st.mtime.nsec}\t{st.ctime.sec}:{st.ctime.nsec}"
  | .okEntries es  =>
    let items := es.map fun e => s!"{pctEncode e.name}:{e.kind.toShortString}"
    s!"OK\tENTRIES\t{String.intercalate "," items}"
  | .okLock none   => "OK\tLOCK\tNONE"
  | .okLock (some lk) =>
    s!"OK\tLOCK\t{lk.ltype.toShortString}\t{lk.range.start}\t{lk.range.length}\t{lk.owner.toShortString}"
  | .err e         => s!"ERR\t{e.name}"

private def formatOutcome : Outcome FSState PosixResult → String
  | .ok _ res        => formatResult res
  | .err _ e         => s!"ERR\t{e.name}"
  | .unspecified msg => s!"UNSPEC\t{pctEncode msg}"

private partial def collectTree (s : FSState) (fuel : Nat) (ino : InodeId) (path : String) :
    List String :=
  match fuel, s.inodes.get ino with
  | 0, _ => []
  | _, none => []
  | fuel + 1, some node =>
    let line :=
      s!"{pctEncode path}:{node.kind.toShortString}:{node.mode.toNat}:{s.linkCount ino}:{node.size}"
    match node.data with
    | .dir _ es =>
      let childEntries := es.mergeSort fun a b => a.1 ≤ b.1
      let children := childEntries.flatMap fun (name, cino) =>
        let cpath := if path == "/" then "/" ++ name else path ++ "/" ++ name
        collectTree s fuel cino cpath
      line :: children
    | _ => [line]

private def parseCommand (parts : List String) : Option (Pid × PosixOp) :=
  match parts with
  | ["CREATE_PROC", pid, uid, gid, um] => do
    some (0, .createProc (← pid.toNat?) (← uid.toNat?) (← gid.toNat?) (UInt32.ofNat (← um.toNat?)) [])
  | ["CREATE_PROC", pid, uid, gid, um, grps] => do
    some (0, .createProc (← pid.toNat?) (← uid.toNat?) (← gid.toNat?) (UInt32.ofNat (← um.toNat?)) (← parseGroups grps))
  | ["ADD_GROUP", pid, gid] => do
    some (← pid.toNat?, .addGroup (← gid.toNat?))
  | ["CHDIR", pid, path] => do
    some (← pid.toNat?, .chdir (← pctDecode path))
  | ["FCHDIR", pid, fd] => do
    some (← pid.toNat?, .fchdir (← fd.toNat?))
  | ["UMASK", pid, mask] => do
    some (← pid.toNat?, .umask (UInt32.ofNat (← mask.toNat?)))
  | ["EXECVE", pid] => do
    some (← pid.toNat?, .execve)
  | ["OPEN", pid, path, flags, mode] => do
    some (← pid.toNat?, .open (← pctDecode path) (parseFlags flags) (UInt32.ofNat (← mode.toNat?)))
  | ["OPENAT", pid, dfd, path, flags, mode] => do
    some (← pid.toNat?, .openat (← parseOptFd dfd) (← pctDecode path) (parseFlags flags) (UInt32.ofNat (← mode.toNat?)))
  | ["CLOSE", pid, fd] => do
    some (← pid.toNat?, .close (← fd.toNat?))
  | ["DUP", pid, fd] => do
    some (← pid.toNat?, .dup (← fd.toNat?))
  | ["DUP2", pid, oldfd, newfd] => do
    some (← pid.toNat?, .dup2 (← oldfd.toNat?) (← newfd.toNat?))
  | ["DUP3", pid, oldfd, newfd, clox] => do
    let b ← if clox == "1" || clox == "true" || clox == "cloexec" then some true
            else if clox == "0" || clox == "false" || clox == "" then some false
            else none
    some (← pid.toNat?, .dup3 (← oldfd.toNat?) (← newfd.toNat?) b)
  | ["READ", pid, fd, len] => do
    some (← pid.toNat?, .read (← fd.toNat?) (← len.toNat?))
  | ["PREAD", pid, fd, len, off] => do
    some (← pid.toNat?, .pread (← fd.toNat?) (← len.toNat?) (← off.toInt?))
  | ["WRITE", pid, fd, hex] => do
    some (← pid.toNat?, .write (← fd.toNat?) (← hexToBytes hex))
  | ["PWRITE", pid, fd, off, hex] => do
    some (← pid.toNat?, .pwrite (← fd.toNat?) (← off.toInt?) (← hexToBytes hex))
  | ["LSEEK", pid, fd, w, off] => do
    some (← pid.toNat?, .lseek (← fd.toNat?) (← parseWhence w) (← off.toInt?))
  | ["FTRUNCATE", pid, fd, sz] => do
    some (← pid.toNat?, .ftruncate (← fd.toNat?) (← sz.toNat?))
  | ["TRUNCATE", pid, path, sz] => do
    some (← pid.toNat?, .truncate (← pctDecode path) (← sz.toNat?))
  | ["FSYNC", pid, fd] => do
    some (← pid.toNat?, .fsync (← fd.toNat?))
  | ["FDATASYNC", pid, fd] => do
    some (← pid.toNat?, .fdatasync (← fd.toNat?))
  | ["FDUPFD", pid, fd, minFd, clox] => do
    some (← pid.toNat?, .fdupfd (← fd.toNat?) (← minFd.toNat?) (← parseBoolArg clox))
  | ["FGETFD", pid, fd] => do
    some (← pid.toNat?, .fgetfd (← fd.toNat?))
  | ["FSETFD", pid, fd, clox] => do
    some (← pid.toNat?, .fsetfd (← fd.toNat?) (← parseBoolArg clox))
  | ["FGETFL", pid, fd] => do
    some (← pid.toNat?, .fgetfl (← fd.toNat?))
  | ["FSETFL", pid, fd, app, nb] => do
    some (← pid.toNat?, .fsetfl (← fd.toNat?) (← parseBoolArg app) (← parseBoolArg nb))
  | ["STAT", pid, path] => do
    some (← pid.toNat?, .stat (← pctDecode path))
  | ["LSTAT", pid, path] => do
    some (← pid.toNat?, .lstat (← pctDecode path))
  | ["FSTAT", pid, fd] => do
    some (← pid.toNat?, .fstat (← fd.toNat?))
  | ["FSTATAT", pid, dfd, path, flags] => do
    some (← pid.toNat?, .fstatat (← parseOptFd dfd) (← pctDecode path) (parseAtFlags flags))
  | ["CHMOD", pid, path, mode] => do
    some (← pid.toNat?, .chmod (← pctDecode path) (UInt32.ofNat (← mode.toNat?)))
  | ["FCHMOD", pid, fd, mode] => do
    some (← pid.toNat?, .fchmod (← fd.toNat?) (UInt32.ofNat (← mode.toNat?)))
  | ["FCHMODAT", pid, dfd, path, mode, flags] => do
    some (← pid.toNat?, .fchmodat (← parseOptFd dfd) (← pctDecode path) (UInt32.ofNat (← mode.toNat?)) (parseAtFlags flags))
  | ["CHOWN", pid, path, uid, gid] => do
    some (← pid.toNat?, .chown (← pctDecode path) (← uid.toNat?) (← gid.toNat?))
  | ["FCHOWN", pid, fd, uid, gid] => do
    some (← pid.toNat?, .fchown (← fd.toNat?) (← uid.toNat?) (← gid.toNat?))
  | ["FCHOWNAT", pid, dfd, path, uid, gid, flags] => do
    some (← pid.toNat?, .fchownat (← parseOptFd dfd) (← pctDecode path) (← parseOptNat uid) (← parseOptNat gid) (parseAtFlags flags))
  | ["UTIMENSAT", pid, dfd, path, atS, mtS, flags] => do
    some (← pid.toNat?, .utimensat (← parseOptFd dfd) (← parseOptStr path)
      (← parseTimespecArg atS) (← parseTimespecArg mtS) (parseAtFlags flags))
  | ["ACCESS", pid, path, mask] => do
    some (← pid.toNat?, .access (← pctDecode path) (parseAccessMask mask))
  | ["FACCESSAT", pid, dfd, path, mask, flags] => do
    some (← pid.toNat?, .faccessat (← parseOptFd dfd) (← pctDecode path) (parseAccessMask mask) (parseAtFlags flags))
  | ["MKDIR", pid, path, mode] => do
    some (← pid.toNat?, .mkdir (← pctDecode path) (UInt32.ofNat (← mode.toNat?)))
  | ["MKDIRAT", pid, dfd, path, mode] => do
    some (← pid.toNat?, .mkdirat (← parseOptFd dfd) (← pctDecode path) (UInt32.ofNat (← mode.toNat?)))
  | ["RMDIR", pid, path] => do
    some (← pid.toNat?, .rmdir (← pctDecode path))
  | ["UNLINK", pid, path] => do
    some (← pid.toNat?, .unlink (← pctDecode path))
  | ["UNLINKAT", pid, dfd, path, flags] => do
    some (← pid.toNat?, .unlinkat (← parseOptFd dfd) (← pctDecode path) (parseAtFlags flags))
  | ["LINK", pid, oldP, newP] => do
    some (← pid.toNat?, .link (← pctDecode oldP) (← pctDecode newP))
  | ["LINKAT", pid, odfd, oldP, ndfd, newP, flags] => do
    some (← pid.toNat?, .linkat (← parseOptFd odfd) (← pctDecode oldP)
      (← parseOptFd ndfd) (← pctDecode newP) (parseAtFlags flags))
  | ["SYMLINK", pid, tgt, lp] => do
    some (← pid.toNat?, .symlink (← pctDecode tgt) (← pctDecode lp))
  | ["SYMLINKAT", pid, tgt, ndfd, lp] => do
    some (← pid.toNat?, .symlinkat (← pctDecode tgt) (← parseOptFd ndfd) (← pctDecode lp))
  | ["READLINK", pid, path] => do
    some (← pid.toNat?, .readlink (← pctDecode path))
  | ["READLINKAT", pid, dfd, path] => do
    some (← pid.toNat?, .readlinkat (← parseOptFd dfd) (← pctDecode path))
  | ["RENAME", pid, oldP, newP] => do
    some (← pid.toNat?, .rename (← pctDecode oldP) (← pctDecode newP))
  | ["RENAMEAT", pid, odfd, oldP, ndfd, newP] => do
    some (← pid.toNat?, .renameat (← parseOptFd odfd) (← pctDecode oldP)
      (← parseOptFd ndfd) (← pctDecode newP))
  | ["RENAMEAT2", pid, odfd, oldP, ndfd, newP, flags] => do
    some (← pid.toNat?, .renameat2 (← parseOptFd odfd) (← pctDecode oldP)
      (← parseOptFd ndfd) (← pctDecode newP) (parseRenameFlags flags))
  | ["READDIR", pid, fd] => do
    some (← pid.toNat?, .readdir (← fd.toNat?))
  | ["REWINDDIR", pid, fd] => do
    some (← pid.toNat?, .rewinddir (← fd.toNat?))
  | ["SETLOCK", pid, fd, lt, start, len] => do
    some (← pid.toNat?, .setLock (← fd.toNat?) (← parseLockType lt) ⟨← start.toNat?, ← len.toNat?⟩)
  | ["GETLOCK", pid, fd, lt, start, len] => do
    some (← pid.toNat?, .getLock (← fd.toNat?) (← parseLockType lt) ⟨← start.toNat?, ← len.toNat?⟩)
  | ["SETOFDLOCK", pid, fd, lt, start, len] => do
    some (← pid.toNat?, .setOfdLock (← fd.toNat?) (← parseLockType lt) ⟨← start.toNat?, ← len.toNat?⟩)
  | ["GETOFDLOCK", pid, fd, lt, start, len] => do
    some (← pid.toNat?, .getOfdLock (← fd.toNat?) (← parseLockType lt) ⟨← start.toNat?, ← len.toNat?⟩)
  | ["SETXATTR", pid, path, name, hex, flags] => do
    some (← pid.toNat?, .setxattr (← pctDecode path) (← pctDecode name) (← hexToBytes hex) (← parseXattrFlags flags))
  | ["GETXATTR", pid, path, name] => do
    some (← pid.toNat?, .getxattr (← pctDecode path) (← pctDecode name))
  | ["LISTXATTR", pid, path] => do
    some (← pid.toNat?, .listxattr (← pctDecode path))
  | ["REMOVEXATTR", pid, path, name] => do
    some (← pid.toNat?, .removexattr (← pctDecode path) (← pctDecode name))
  | _ => none

private partial def loop (stdin stdout : IO.FS.Stream) (prof : OsProfile) (s : FSState) : IO Unit := do
  let raw ← stdin.getLine
  if raw.isEmpty then return ()
  let line := (raw.dropEndWhile fun c => c == '\n' || c == '\r').toString
  if line == "" then
    loop stdin stdout prof s
  else if line == "QUIT" then
    stdout.putStrLn "OK\tBYE"
    stdout.flush
  else if line == "RESET" then
    stdout.putStrLn "OK\tUNIT"
    stdout.flush
    loop stdin stdout prof FSState.init
  else if line == "DUMP" then
    let items := collectTree s 256 FSState.rootIno "/"
    stdout.putStrLn s!"OK\tDUMP\t{String.intercalate "," items}"
    stdout.flush
    loop stdin stdout prof s
  else
    let parts := line.splitOn "\t"
    match parts with
    | ["PROFILE", p] =>
      match parseProfile p with
      | some prof' =>
        stdout.putStrLn "OK\tUNIT"
        stdout.flush
        loop stdin stdout prof' s
      | none =>
        stdout.putStrLn "ERR\tPARSE"
        stdout.flush
        loop stdin stdout prof s
    | ["OUTCOMES", "LSEEK", _, _, w, _] =>
      match parseWhence w with
      | some _ =>
        match parseCommand (parts.drop 1) with
        | none =>
          stdout.putStrLn "ERR\tPARSE"
          stdout.flush
          loop stdin stdout prof s
        | some (pid, op) =>
          let outs := (evalOp prof pid op s).map formatOutcome
          stdout.putStrLn s!"OK\tOUTCOMES\t{String.intercalate "|" outs}"
          stdout.flush
          loop stdin stdout prof s
      | none =>
        if w.toInt?.isSome then
          stdout.putStrLn "OK\tOUTCOMES\tERR\tEINVAL"
        else
          stdout.putStrLn "ERR\tPARSE"
        stdout.flush
        loop stdin stdout prof s
    | "OUTCOMES" :: rest =>
      match parseCommand rest with
      | none =>
        stdout.putStrLn "ERR\tPARSE"
        stdout.flush
        loop stdin stdout prof s
      | some (pid, op) =>
        let outs := (evalOp prof pid op s).map formatOutcome
        stdout.putStrLn s!"OK\tOUTCOMES\t{String.intercalate "|" outs}"
        stdout.flush
        loop stdin stdout prof s
    | ["LSEEK", _, _, w, _] =>
      match parseWhence w with
      | some _ =>
        match parseCommand parts with
        | none =>
          stdout.putStrLn "ERR\tPARSE"
          stdout.flush
          loop stdin stdout prof s
        | some (pid, op) =>
          let (s', res) := execOp prof s pid op
          stdout.putStrLn (formatResult res)
          stdout.flush
          loop stdin stdout prof s'
      | none =>
        if w.toInt?.isSome then
          stdout.putStrLn "ERR\tEINVAL"
        else
          stdout.putStrLn "ERR\tPARSE"
        stdout.flush
        loop stdin stdout prof s
    | _ =>
      match parseCommand parts with
      | none =>
        stdout.putStrLn "ERR\tPARSE"
        stdout.flush
        loop stdin stdout prof s
      | some (pid, op) =>
        let (s', res) := execOp prof s pid op
        stdout.putStrLn (formatResult res)
        stdout.flush
        loop stdin stdout prof s'

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout .linux FSState.init
