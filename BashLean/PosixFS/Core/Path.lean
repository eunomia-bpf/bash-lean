-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Core.Permissions

/-!
# POSIX.1-2024 Path Parsing, Resolution, Fuel Threading, and Subtree Checking

Handles:
- Empty path rejection (`ENOENT`), NUL byte rejection (`EINVAL`)
- `OsTraits`-aware `PATH_MAX` (4095 bytes max on Linux including NUL) and `NAME_MAX` (255) checks
- Leading `/` (absolute vs relative to `baseDir`), `startsWithDoubleSlash`, and trailing `/`
- `.` and `..` traversal (root `..` stays at root `0`, detached dirs retain stored `parent`)
- Directory `+x` search permission check (`EACCES`)
- Symlink expansion (absolute and relative targets) returning **remaining fuel** so callers
  such as `open(O_CREAT)` share ONE `SYMLOOP_MAX = 40` budget across the entire syscall
- `isSubtreeOf` cycle detection for `rename` / `renameat2` (`EINVAL`)
-/

namespace BashLean.PosixFS

structure ParsedPath where
  isAbs         : Bool
  components    : List String
  trailingSlash : Bool
  deriving DecidableEq, Repr

/-- Detect paths starting with *exactly* two slashes (`//` or `//foo`, not `/` or `///`).
POSIX marks leading double-slash handling implementation-defined. -/
def startsWithDoubleSlash (raw : String) : Bool :=
  match raw.toList with
  | '/' :: '/' :: '/' :: _ => false
  | '/' :: '/' :: _        => true
  | _                      => false

private def splitSlashChars (cs : List Char) : List String :=
  let rec go (acc : List Char) (res : List String) : List Char → List String
    | [] =>
      let res' := if acc.isEmpty then res else String.ofList acc.reverse :: res
      res'.reverse
    | '/' :: rest =>
      let res' := if acc.isEmpty then res else String.ofList acc.reverse :: res
      go [] res' rest
    | c :: rest => go (c :: acc) res rest
  go [] [] cs

def parsePath (traits : OsTraits) (raw : String) : Except Errno ParsedPath := do
  if raw == "" then throw .ENOENT
  let cs := raw.toList
  if cs.any (· == '\x00') then throw .EINVAL
  let tooLong :=
    if traits.pathMaxIncludesNul then raw.utf8ByteSize ≥ PATH_MAX
    else raw.utf8ByteSize > PATH_MAX
  if tooLong then throw .ENAMETOOLONG
  let isAbs := cs.head? == some '/'
  let trailingSlash := cs.getLast? == some '/'
  let parts := splitSlashChars cs
  for p in parts do
    if p.utf8ByteSize > NAME_MAX then
      throw .ENAMETOOLONG
  pure { isAbs, components := parts, trailingSlash }

/-- Returns `true` iff `anc` is equal to `cand` or is an ancestor of `cand`
via stored directory `parent` links (fuel-bounded for termination). -/
def isSubtreeOf (s : FSState) (anc cand : InodeId) : Nat → Bool
  | 0 => cand == anc
  | fuel + 1 =>
    if cand == anc then true
    else
      match s.dirParent cand with
      | none => false
      | some p =>
        if p == cand then false
        else isSubtreeOf s anc p fuel

/-- Step through a component list with shared symlink expansion fuel.
Returns `(resolvedInode, remainingFuel)`. -/
def resolveAux (traits : OsTraits) (s : FSState) (proc : ProcState) (fuel : Nat)
    (cur : InodeId) (comps : List String) (followLast mustBeDir : Bool) :
    Except Errno (InodeId × Nat) :=
  match comps with
  | [] =>
    match s.inodes.get cur with
    | none => throw .ENOENT
    | some n =>
      if mustBeDir && n.kind != .dir then
        throw .ENOTDIR
      else
        pure (cur, fuel)
  | c :: rest =>
    match s.inodes.get cur with
    | none => throw .ENOENT
    | some curNode =>
      match curNode.data with
      | .dir parent entries =>
        if !checkPerm proc curNode false false true then
          throw .EACCES
        else if c == "." then
          resolveAux traits s proc fuel cur rest followLast mustBeDir
        else if c == ".." then
          let next := parent.getD cur
          resolveAux traits s proc fuel next rest followLast mustBeDir
        else
          match entries.get c with
          | none => throw .ENOENT
          | some child =>
            match s.inodes.get child with
            | none => throw .ENOENT
            | some childNode =>
              match childNode.data with
              | .symlink target =>
                let isLast := rest.isEmpty
                if isLast && !followLast then
                  if mustBeDir then throw .ENOTDIR
                  else pure (child, fuel)
                else
                  match fuel with
                  | 0 => throw .ELOOP
                  | f + 1 =>
                    match parsePath traits target with
                    | .error e => throw e
                    | .ok tp =>
                      let base := if tp.isAbs then FSState.rootIno else cur
                      let expanded := tp.components ++ rest
                      -- A slash on an intermediate link constrains the target,
                      -- not the last component of the remaining path.
                      let nextMustDir := mustBeDir || (isLast && tp.trailingSlash)
                      resolveAux traits s proc f base expanded followLast nextMustDir
              | .dir _ _ =>
                resolveAux traits s proc fuel child rest followLast mustBeDir
              | .file _ =>
                if rest.isEmpty then
                  if mustBeDir then throw .ENOTDIR
                  else pure (child, fuel)
                else
                  throw .ENOTDIR
      | _ => throw .ENOTDIR

/-- Resolve `raw` relative to `baseDir` (or root `0` if absolute) with explicit symlink fuel. -/
def resolveAtFuel (traits : OsTraits) (s : FSState) (proc : ProcState) (baseDir : InodeId)
    (raw : String) (followLast : Bool) (fuel : Nat) : Except Errno (InodeId × Nat) := do
  let pp ← parsePath traits raw
  let start := if pp.isAbs then FSState.rootIno else baseDir
  let forceDir := pp.trailingSlash
  if pp.components.isEmpty then
    match s.inodes.get start with
    | some n =>
      if n.kind == .dir then pure (start, fuel) else throw .ENOTDIR
    | none => throw .ENOENT
  else
    resolveAux traits s proc fuel start pp.components (followLast || forceDir) forceDir

def resolveAt (traits : OsTraits) (s : FSState) (proc : ProcState) (baseDir : InodeId)
    (raw : String) (followLast : Bool) : Except Errno InodeId :=
  (resolveAtFuel traits s proc baseDir raw followLast SYMLOOP_MAX).map Prod.fst

/-- Resolve `raw` to `(parentDirIno, finalComponent, hadTrailingSlash, remainingFuel)`.
Returns `EBUSY` if the path refers to `/` itself (no final component). -/
def resolveParentAtFuel (traits : OsTraits) (s : FSState) (proc : ProcState) (baseDir : InodeId)
    (raw : String) (fuel : Nat) : Except Errno (InodeId × String × Bool × Nat) := do
  let pp ← parsePath traits raw
  let start := if pp.isAbs then FSState.rootIno else baseDir
  match pp.components.reverse with
  | [] => throw .EBUSY
  | last :: revInit =>
    let init := revInit.reverse
    let (parent, remFuel) ←
      if init.isEmpty then pure (start, fuel)
      else resolveAux traits s proc fuel start init true true
    match s.inodes.get parent with
    | some ⟨.dir, _, _, _, .dir _ _, _, _, _, _⟩ =>
      pure (parent, last, pp.trailingSlash, remFuel)
    | some _ => throw .ENOTDIR
    | none => throw .ENOENT

def resolveParentAt (traits : OsTraits) (s : FSState) (proc : ProcState) (baseDir : InodeId)
    (raw : String) : Except Errno (InodeId × String × Bool) :=
  (resolveParentAtFuel traits s proc baseDir raw SYMLOOP_MAX).map fun (p, n, sl, _) => (p, n, sl)

theorem parsePath_empty_enoent (traits : OsTraits) :
    parsePath traits "" = .error .ENOENT := by
  simp [parsePath, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]

theorem parsePath_nul_einval (traits : OsTraits) :
    parsePath traits "\x00" = .error .EINVAL := by
  simp [parsePath, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]

end BashLean.PosixFS
