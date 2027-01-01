-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

/-!
# Core POSIX.1-2024 and Linux Filesystem Types, Profile Traits, and Lock Algebra

Clean-room formalization of:
- `OsProfile` (`posix`, `linux`, `macos`, `freebsd`) and declarative `OsTraits`
- `Errno` with bijective generic Linux errno numbering (incl. `ENODATA`)
- `Timestamp`, `TimespecArg`, mode bits, and path limits (`NAME_MAX`, `PATH_MAX`, `SYMLOOP_MAX`)
- `ObjKind`, `AccessMode`, `OpenFlags` (incl. `cloexec`, `nonblock`), `AtFlags`, `RenameFlags`,
  `XattrFlags`, `AccessMask`, `SeekWhence` (incl. `data`, `hole`), `Stat` (with timestamps), `DirEntry`
- Unified advisory byte-range lock algebra (`LockOwner`: process `pid` locks AND open-file-description
  `ofd` locks), `LockRange.containsByte`, exact range-splitting `LockRange.subtract`, and proved
  pointwise set-theoretic and conflict laws
- `isValidComponent` filename predicate
-/

namespace BashLean.PosixFS

/-! ## Error Codes (Generic Linux Numbering) -/

inductive Errno where
  | EPERM
  | ENOENT
  | EIO
  | ENXIO
  | EBADF
  | EAGAIN
  | EACCES
  | EBUSY
  | EEXIST
  | EXDEV
  | ENOTDIR
  | EISDIR
  | EINVAL
  | EMFILE
  | ENOSPC
  | ESPIPE
  | EPIPE
  | EROFS
  | EMLINK
  | ERANGE
  | ENAMETOOLONG
  | ENOLCK
  | ENOTEMPTY
  | ELOOP
  | ENODATA
  | EOPNOTSUPP
  deriving DecidableEq, Repr

namespace Errno

def toLinuxNat : Errno → Nat
  | .EPERM        => 1
  | .ENOENT       => 2
  | .EIO          => 5
  | .ENXIO        => 6
  | .EBADF        => 9
  | .EAGAIN       => 11
  | .EACCES       => 13
  | .EBUSY        => 16
  | .EEXIST       => 17
  | .EXDEV        => 18
  | .ENOTDIR      => 20
  | .EISDIR       => 21
  | .EINVAL       => 22
  | .EMFILE       => 24
  | .ENOSPC       => 28
  | .ESPIPE       => 29
  | .EPIPE        => 32
  | .EROFS        => 30
  | .EMLINK       => 31
  | .ERANGE       => 34
  | .ENAMETOOLONG => 36
  | .ENOLCK       => 37
  | .ENOTEMPTY    => 39
  | .ELOOP        => 40
  | .ENODATA      => 61
  | .EOPNOTSUPP   => 95

def ofLinuxNat? : Nat → Option Errno
  | 1  => some .EPERM
  | 2  => some .ENOENT
  | 5  => some .EIO
  | 6  => some .ENXIO
  | 9  => some .EBADF
  | 11 => some .EAGAIN
  | 13 => some .EACCES
  | 16 => some .EBUSY
  | 17 => some .EEXIST
  | 18 => some .EXDEV
  | 20 => some .ENOTDIR
  | 21 => some .EISDIR
  | 22 => some .EINVAL
  | 24 => some .EMFILE
  | 28 => some .ENOSPC
  | 29 => some .ESPIPE
  | 32 => some .EPIPE
  | 30 => some .EROFS
  | 31 => some .EMLINK
  | 34 => some .ERANGE
  | 36 => some .ENAMETOOLONG
  | 37 => some .ENOLCK
  | 39 => some .ENOTEMPTY
  | 40 => some .ELOOP
  | 61 => some .ENODATA
  | 95 => some .EOPNOTSUPP
  | _  => none

def name : Errno → String
  | .EPERM        => "EPERM"
  | .ENOENT       => "ENOENT"
  | .EIO          => "EIO"
  | .ENXIO        => "ENXIO"
  | .EBADF        => "EBADF"
  | .EAGAIN       => "EAGAIN"
  | .EACCES       => "EACCES"
  | .EBUSY        => "EBUSY"
  | .EEXIST       => "EEXIST"
  | .EXDEV        => "EXDEV"
  | .ENOTDIR      => "ENOTDIR"
  | .EISDIR       => "EISDIR"
  | .EINVAL       => "EINVAL"
  | .EMFILE       => "EMFILE"
  | .ENOSPC       => "ENOSPC"
  | .ESPIPE       => "ESPIPE"
  | .EPIPE        => "EPIPE"
  | .EROFS        => "EROFS"
  | .EMLINK       => "EMLINK"
  | .ERANGE       => "ERANGE"
  | .ENAMETOOLONG => "ENAMETOOLONG"
  | .ENOLCK       => "ENOLCK"
  | .ENOTEMPTY    => "ENOTEMPTY"
  | .ELOOP        => "ELOOP"
  | .ENODATA      => "ENODATA"
  | .EOPNOTSUPP   => "EOPNOTSUPP"

theorem ofLinuxNat?_toLinuxNat (e : Errno) : ofLinuxNat? e.toLinuxNat = some e := by
  cases e <;> rfl

theorem toLinuxNat_injective {a b : Errno} (h : a.toLinuxNat = b.toLinuxNat) : a = b := by
  have ha := ofLinuxNat?_toLinuxNat a
  rw [h, ofLinuxNat?_toLinuxNat] at ha
  exact Option.some.inj ha.symm

end Errno

/-! ## OS Profile and Behavioral Traits -/

inductive OsProfile where
  | posix
  | linux
  | macos
  | freebsd
  deriving DecidableEq, Repr

/-- Declarative matrix of POSIX implementation-defined and OS-divergent behaviors.
Under `.posix`, ambiguous cases yield nondeterministic choices in `FSM`. -/
structure OsTraits where
  multiErrorNondet             : Bool
  unlinkDirErrnos              : List Errno
  rmdirNotEmptyErrnos          : List Errno
  linkFollowsSymlinkDefault    : Option Bool
  openCreatTrailingSlashErrnos : List Errno
  openCreatDirectoryEinval     : Bool
  openRdonlyTruncAllowed       : Bool
  stickyAllowsWritable         : Bool
  groupFromParentDir           : Bool
  pathMaxIncludesNul           : Bool
  mkdirTrailingSlashFileEexist : Bool
  dirSeekDataHoleMaxLfs        : Bool
  deriving DecidableEq, Repr

namespace OsProfile

def traits : OsProfile → OsTraits
  | .posix =>
    { multiErrorNondet             := true
      unlinkDirErrnos              := [.EPERM, .EISDIR]
      rmdirNotEmptyErrnos          := [.ENOTEMPTY, .EEXIST]
      linkFollowsSymlinkDefault    := none
      openCreatTrailingSlashErrnos := [.ENOTDIR, .EISDIR]
      openCreatDirectoryEinval     := false
      openRdonlyTruncAllowed       := false
      stickyAllowsWritable         := true
      groupFromParentDir           := false
      pathMaxIncludesNul           := false
      mkdirTrailingSlashFileEexist := false
      dirSeekDataHoleMaxLfs        := false }
  | .linux =>
    { multiErrorNondet             := false
      unlinkDirErrnos              := [.EISDIR]
      rmdirNotEmptyErrnos          := [.ENOTEMPTY]
      linkFollowsSymlinkDefault    := some false
      openCreatTrailingSlashErrnos := [.EISDIR]
      openCreatDirectoryEinval     := true
      openRdonlyTruncAllowed       := true
      stickyAllowsWritable         := false
      groupFromParentDir           := false
      pathMaxIncludesNul           := true
      mkdirTrailingSlashFileEexist := true
      dirSeekDataHoleMaxLfs        := true }
  | .macos =>
    { multiErrorNondet             := false
      unlinkDirErrnos              := [.EPERM]
      rmdirNotEmptyErrnos          := [.ENOTEMPTY]
      linkFollowsSymlinkDefault    := some true
      openCreatTrailingSlashErrnos := [.EISDIR]
      openCreatDirectoryEinval     := false
      openRdonlyTruncAllowed       := false
      stickyAllowsWritable         := false
      groupFromParentDir           := true
      pathMaxIncludesNul           := true
      mkdirTrailingSlashFileEexist := true
      dirSeekDataHoleMaxLfs        := false }
  | .freebsd =>
    { multiErrorNondet             := false
      unlinkDirErrnos              := [.EPERM]
      rmdirNotEmptyErrnos          := [.ENOTEMPTY]
      linkFollowsSymlinkDefault    := some true
      openCreatTrailingSlashErrnos := [.ENOTDIR]
      openCreatDirectoryEinval     := false
      openRdonlyTruncAllowed       := false
      stickyAllowsWritable         := false
      groupFromParentDir           := true
      pathMaxIncludesNul           := true
      mkdirTrailingSlashFileEexist := true
      dirSeekDataHoleMaxLfs        := false }

end OsProfile

/-! ## Identity Spaces -/

abbrev InodeId := Nat
abbrev OpenFileId := Nat
abbrev Fd := Nat
abbrev Pid := Nat
abbrev Uid := Nat
abbrev Gid := Nat

/-! ## Limits and Mode Bits -/

def NAME_MAX : Nat := 255
def PATH_MAX : Nat := 4096
def SYMLOOP_MAX : Nat := 40
def NSEC_PER_SEC : Nat := 1000000000

namespace Mode
  def S_ISUID : UInt32 := 0x0800 -- 0o4000
  def S_ISGID : UInt32 := 0x0400 -- 0o2000
  def S_ISVTX : UInt32 := 0x0200 -- 0o1000

  def S_IRUSR : UInt32 := 0x0100 -- 0o0400
  def S_IWUSR : UInt32 := 0x0080 -- 0o0200
  def S_IXUSR : UInt32 := 0x0040 -- 0o0100

  def S_IRGRP : UInt32 := 0x0020 -- 0o0040
  def S_IWGRP : UInt32 := 0x0010 -- 0o0020
  def S_IXGRP : UInt32 := 0x0008 -- 0o0010

  def S_IROTH : UInt32 := 0x0004 -- 0o0004
  def S_IWOTH : UInt32 := 0x0002 -- 0o0002
  def S_IXOTH : UInt32 := 0x0001 -- 0o0001

  def ANY_EXEC  : UInt32 := 0x0049 -- 0o0111
  def RWX_MASK  : UInt32 := 0x01FF -- 0o0777
  def PERM_MASK : UInt32 := 0x0FFF -- 0o7777
end Mode

/-! ## Timestamps -/

structure Timestamp where
  sec  : Nat
  nsec : Nat
  deriving DecidableEq, Repr

namespace Timestamp

def zero : Timestamp := ⟨0, 0⟩

def valid (t : Timestamp) : Prop := t.nsec < NSEC_PER_SEC

def tick (t : Timestamp) : Timestamp :=
  if t.nsec + 1 < NSEC_PER_SEC then ⟨t.sec, t.nsec + 1⟩
  else ⟨t.sec + 1, 0⟩

theorem tick_valid (t : Timestamp) : t.tick.valid := by
  unfold tick valid
  split
  · assumption
  · exact Nat.zero_lt_succ 999999999

theorem zero_valid : zero.valid :=
  Nat.zero_lt_succ 999999999

end Timestamp

inductive TimespecArg where
  | omit
  | now
  | set (ts : Timestamp)
  deriving DecidableEq, Repr

/-! ## Filesystem Object & Operation Parameter Types -/

inductive ObjKind where
  | file
  | dir
  | symlink
  deriving DecidableEq, Repr

namespace ObjKind

def toShortString : ObjKind → String
  | .file    => "file"
  | .dir     => "dir"
  | .symlink => "symlink"

end ObjKind

inductive AccessMode where
  | rdonly
  | wronly
  | rdwr
  deriving DecidableEq, Repr

structure OpenFlags where
  access    : AccessMode := .rdonly
  creat     : Bool := false
  excl      : Bool := false
  trunc     : Bool := false
  append    : Bool := false
  noFollow  : Bool := false
  directory : Bool := false
  cloexec   : Bool := false
  nonblock  : Bool := false
  sync      : Bool := false
  deriving DecidableEq, Repr

namespace OpenFlags

def wantsRead (f : OpenFlags) : Bool :=
  f.access == .rdonly || f.access == .rdwr

def wantsWrite (f : OpenFlags) : Bool :=
  f.access == .wronly || f.access == .rdwr

end OpenFlags

structure AtFlags where
  symlinkNoFollow : Bool := false
  symlinkFollow   : Bool := false
  removeDir       : Bool := false
  emptyPath       : Bool := false
  eaccess         : Bool := false
  deriving DecidableEq, Repr

structure RenameFlags where
  noreplace : Bool := false
  exchange  : Bool := false
  deriving DecidableEq, Repr

inductive XattrFlags where
  | default
  | create
  | replace
  deriving DecidableEq, Repr

structure AccessMask where
  wantR : Bool := false
  wantW : Bool := false
  wantX : Bool := false
  deriving DecidableEq, Repr

inductive SeekWhence where
  | set
  | cur
  | end_
  | data
  | hole
  deriving DecidableEq, Repr

structure Stat where
  ino   : InodeId
  kind  : ObjKind
  mode  : UInt32
  nlink : Nat
  uid   : Uid
  gid   : Gid
  size  : Nat
  atime : Timestamp := ⟨1, 0⟩
  mtime : Timestamp := ⟨1, 0⟩
  ctime : Timestamp := ⟨1, 0⟩
  deriving DecidableEq, Repr

structure DirEntry where
  name : String
  ino  : InodeId
  kind : ObjKind
  deriving DecidableEq, Repr

/-! ## Filename Component Validity -/

/-- Valid single directory entry name: non-empty, not `.` or `..`, no `'/'`,
no NUL byte, and at most `NAME_MAX` (255) UTF-8 bytes. -/
def isValidComponent (s : String) : Bool :=
  let cs := s.toList
  s != "" && s != "." && s != ".." &&
  !cs.any (· == '/') && !cs.any (· == '\x00') &&
  decide (s.utf8ByteSize ≤ NAME_MAX)

/-! ## Unified POSIX & OFD Advisory Byte-Range Lock Algebra -/

inductive LockOwner where
  | pid (p : Pid)
  | ofd (o : OpenFileId)
  deriving DecidableEq, Repr

namespace LockOwner

def toShortString : LockOwner → String
  | .pid p => s!"pid:{p}"
  | .ofd o => s!"ofd:{o}"

end LockOwner

inductive LockType where
  | rdlck
  | wrlck
  | unlck
  deriving DecidableEq, Repr

namespace LockType

def toShortString : LockType → String
  | .rdlck => "rdlck"
  | .wrlck => "wrlck"
  | .unlck => "unlck"

end LockType

/-- Byte range `[start, start + length)`, or `[start, ∞)` when `length = 0`. -/
structure LockRange where
  start  : Nat
  length : Nat
  deriving DecidableEq, Repr

namespace LockRange

def containsByte (r : LockRange) (x : Nat) : Bool :=
  decide (r.start ≤ x) && (r.length == 0 || decide (x < r.start + r.length))

def overlaps (a b : LockRange) : Bool :=
  let aEnd : Option Nat := if a.length = 0 then none else some (a.start + a.length)
  let bEnd : Option Nat := if b.length = 0 then none else some (b.start + b.length)
  let aBeforeB : Bool := match aEnd with
    | none    => false
    | some ae => decide (ae ≤ b.start)
  let bBeforeA : Bool := match bEnd with
    | none    => false
    | some be => decide (be ≤ a.start)
  !(aBeforeB || bBeforeA)

/-- Exact set-difference `a \ b` as 0, 1, or 2 disjoint non-empty `LockRange` intervals.
Used by POSIX `F_SETLK` and Linux/POSIX.1-2024 `F_OFD_SETLK` when partially unlocking
or overwriting a held lock range. -/
def subtract (a b : LockRange) : List LockRange :=
  let left : List LockRange :=
    if a.start < b.start then
      if a.length = 0 then [⟨a.start, b.start - a.start⟩]
      else
        let len := min a.length (b.start - a.start)
        if len = 0 then [] else [⟨a.start, len⟩]
    else []
  let right : List LockRange :=
    if b.length = 0 then []
    else
      let bEnd := b.start + b.length
      if a.length = 0 then [⟨max a.start bEnd, 0⟩]
      else
        let aEnd := a.start + a.length
        if bEnd < aEnd then
          let rStart := max a.start bEnd
          [⟨rStart, aEnd - rStart⟩]
        else []
  left ++ right

theorem overlaps_symm (a b : LockRange) : a.overlaps b = b.overlaps a := by
  unfold overlaps
  by_cases hA : a.length = 0 <;> by_cases hB : b.length = 0 <;> simp [hA, hB, Bool.or_comm]

theorem overlaps_self (a : LockRange) : a.overlaps a = true := by
  unfold overlaps
  by_cases h : a.length = 0
  · simp [h]
  · simp [h]; omega

theorem overlaps_iff_exists_byte (a b : LockRange) :
    a.overlaps b = true ↔ ∃ x, a.containsByte x = true ∧ b.containsByte x = true := by
  constructor
  · intro hov
    unfold overlaps at hov
    refine ⟨max a.start b.start, ?_, ?_⟩
    · unfold containsByte
      by_cases hA : a.length = 0 <;> by_cases hB : b.length = 0 <;> simp_all <;> omega
    · unfold containsByte
      by_cases hA : a.length = 0 <;> by_cases hB : b.length = 0 <;> simp_all <;> omega
  · rintro ⟨x, ha, hb⟩
    unfold overlaps
    unfold containsByte at ha hb
    by_cases hA : a.length = 0 <;> by_cases hB : b.length = 0 <;> simp_all <;> omega

theorem subtract_containsByte_iff (a b : LockRange) (x : Nat) :
    (∃ r ∈ a.subtract b, r.containsByte x = true) ↔
    (a.containsByte x = true ∧ b.containsByte x = false) := by
  constructor
  · rintro ⟨r, hr, hrx⟩
    unfold subtract at hr
    unfold containsByte at hrx ⊢
    simp only [List.mem_append] at hr
    rcases hr with hl | hr
    · by_cases hlt : a.start < b.start
      · simp only [hlt, ↓reduceIte] at hl
        by_cases hA : a.length = 0
        · simp only [hA, ↓reduceIte, List.mem_singleton] at hl
          subst hl; simp_all <;> omega
        · simp only [hA, ↓reduceIte] at hl
          by_cases hlen : min a.length (b.start - a.start) = 0
          · simp [hlen] at hl
          · simp only [hlen, ↓reduceIte, List.mem_singleton] at hl
            subst hl; simp_all <;> omega
      · simp [hlt] at hl
    · by_cases hB : b.length = 0
      · simp [hB] at hr
      · simp only [hB, ↓reduceIte] at hr
        by_cases hA : a.length = 0
        · simp only [hA, ↓reduceIte, List.mem_singleton] at hr
          subst hr; simp_all <;> omega
        · simp only [hA, ↓reduceIte] at hr
          by_cases hba : b.start + b.length < a.start + a.length
          · simp only [hba, ↓reduceIte, List.mem_singleton] at hr
            subst hr; simp_all <;> omega
          · simp [hba] at hr
  · rintro ⟨ha, hb⟩
    unfold subtract
    unfold containsByte at ha hb
    by_cases hlt : x < b.start
    · have has : a.start < b.start := by simp_all; omega
      by_cases hA : a.length = 0
      · refine ⟨⟨a.start, b.start - a.start⟩, ?_, ?_⟩
        · simp [has, hA]
        · unfold containsByte; simp_all <;> omega
      · have hlen : min a.length (b.start - a.start) ≠ 0 := by simp_all; omega
        refine ⟨⟨a.start, min a.length (b.start - a.start)⟩, ?_, ?_⟩
        · simp [has, hA, hlen]
        · unfold containsByte; simp_all <;> omega
    · have hB : b.length ≠ 0 := by intro h0; simp_all
      have hxge : b.start + b.length ≤ x := by simp_all
      by_cases hA : a.length = 0
      · refine ⟨⟨max a.start (b.start + b.length), 0⟩, ?_, ?_⟩
        · simp [hB, hA]
        · unfold containsByte; simp_all <;> omega
      · have hba : b.start + b.length < a.start + a.length := by simp_all; omega
        refine ⟨⟨max a.start (b.start + b.length), (a.start + a.length) - max a.start (b.start + b.length)⟩, ?_, ?_⟩
        · simp [hB, hA, hba]
        · unfold containsByte; simp_all <;> omega

theorem subtract_disjoint (a b r : LockRange) (hr : r ∈ a.subtract b) :
    r.overlaps b = false := by
  cases hov : r.overlaps b with
  | false => rfl
  | true =>
    rcases (overlaps_iff_exists_byte r b).mp hov with ⟨x, hrx, hbx⟩
    have h := (subtract_containsByte_iff a b x).mp ⟨r, hr, hrx⟩
    rw [h.2] at hbx; cases hbx

theorem subtract_subset_overlaps (a b r c : LockRange) (hr : r ∈ a.subtract b)
    (hov : r.overlaps c = true) : a.overlaps c = true := by
  rcases (overlaps_iff_exists_byte r c).mp hov with ⟨x, hrx, hcx⟩
  have h := (subtract_containsByte_iff a b x).mp ⟨r, hr, hrx⟩
  exact (overlaps_iff_exists_byte a c).mpr ⟨x, h.1, hcx⟩

end LockRange

structure PosixLock where
  ltype : LockType
  range : LockRange
  owner : LockOwner
  deriving DecidableEq, Repr

/-- Two advisory record locks conflict iff owned by distinct owners (`LockOwner`),
neither is `unlck`, at least one is `wrlck`, and their byte ranges overlap. -/
def locksConflict (a b : PosixLock) : Bool :=
  (a.owner != b.owner) &&
  (a.ltype != .unlck) &&
  (b.ltype != .unlck) &&
  (a.ltype == .wrlck || b.ltype == .wrlck) &&
  a.range.overlaps b.range

theorem locksConflict_same_owner_false (a b : PosixLock) (ho : a.owner = b.owner) :
    locksConflict a b = false := by
  simp [locksConflict, ho]

theorem locksConflict_symm (a b : PosixLock) :
    locksConflict a b = locksConflict b a := by
  unfold locksConflict
  rw [LockRange.overlaps_symm a.range b.range]
  have hown : (a.owner == b.owner) = (b.owner == a.owner) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨Eq.symm, Eq.symm⟩
  simp only [bne, hown]
  cases a.ltype <;> cases b.ltype <;>
    simp [show (LockType.rdlck == LockType.unlck) = false from rfl,
          show (LockType.wrlck == LockType.unlck) = false from rfl]

end BashLean.PosixFS
