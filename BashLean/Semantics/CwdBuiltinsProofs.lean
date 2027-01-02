import BashLean.Semantics.CwdBuiltins

/-! # Proofs for the `cd` and `pwd` builtins

The definitions pin the syscall-level contract: a `cd` that the OS
accepts reports `0` and returns the world the `chdir` produced, one
it refuses reports `1` and does not move the process, and a malformed
call fails closed. `pwd` reports `2` on an unrecognised argument, as
Bash 5.2 does, and writes through the OS write path otherwise. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- `cd` with a path the OS accepts reports `0` and returns exactly
the world the `chdir` syscall produced. -/
theorem runCd_ok {w : World} {path : String} {w' : World}
    (hn : path.startsWith "~" = false) (hd : path ≠ "-")
    (h : w.syscall (.chdir path) = (.ok .okUnit, w')) :
    runCd w [path] = some (0, w') := by
  simp [runCd, hn, hd, h]

/-- `cd` with a path the OS refuses reports `1` and returns the
pre-`chdir` world unchanged. -/
theorem runCd_error {w : World} {path : String} {e : Errno}
    (hn : path.startsWith "~" = false) (hd : path ≠ "-")
    (h : w.syscall (.chdir path) = (.error e, w)) :
    runCd w [path] = some (1, w) := by
  simp [runCd, hn, hd, h]

/-- A blocked `chdir` fails closed instead of reporting a status. -/
theorem runCd_blocked {w : World} {path : String} {w' : World}
    (hn : path.startsWith "~" = false) (hd : path ≠ "-")
    (h : w.syscall (.chdir path) = (.blocked, w')) :
    runCd w [path] = none := by
  simp [runCd, hn, hd, h]

/-- An unsupported `chdir` fails closed instead of reporting a status. -/
theorem runCd_unsupported {w : World} {path : String} {why : String} {w' : World}
    (hn : path.startsWith "~" = false) (hd : path ≠ "-")
    (h : w.syscall (.chdir path) = (.unsupported why, w')) :
    runCd w [path] = none := by
  simp [runCd, hn, hd, h]

/-- `cd` without an argument fails closed: the home directory is not
tracked, so no target can be named. -/
theorem runCd_noArgs (w : World) : runCd w [] = none := rfl

/-- `cd` with two arguments fails closed, as Bash would refuse the
extra argument. -/
theorem runCd_twoArgs (w : World) (a b : String) :
    runCd w [a, b] = none := rfl

/-- `cd ~` fails closed: the home directory is not tracked, so the
tilde has no expansion to resolve. -/
theorem runCd_tilde (w : World) : runCd w ["~"] = none := by
  simp [runCd]

/-- `pwd` with an unrecognised argument reports `2` and leaves the
world alone, as Bash 5.2 does for `pwd -x` and for extra operands. -/
theorem runPwd_badArgs (w : World) (args : List String) (h : args ≠ [])
    (ho : args ≠ ["-L"] ∧ args ≠ ["-P"]) :
    runPwd w args = some (2, w) := by
  have : pwdNoArgs args = false := by simp [pwdNoArgs, h, ho.1, ho.2]
  simp [runPwd, this]

/-- The root directory names itself. -/
theorem cwdName_root (fs : FSState) (h : fs.inodes.length ≠ 0) :
    cwdName fs 0 = some "/" := by
  unfold cwdName
  cases hlen : fs.inodes.length with
  | zero => exact absurd hlen h
  | succ _ => rfl

/-- A missing non-root inode has no name. -/
theorem cwdName_missing (fs : FSState) {ino : InodeId} (h0 : ino ≠ 0)
    (h : fs.inodes.get ino = none) :
    cwdName fs ino = none := by
  unfold cwdName
  cases ino with
  | zero => exact absurd rfl h0
  | succ n =>
    cases fs.inodes.length with
    | zero => rfl
    | succ m => simp only [cwdPath, h]

/-- A non-directory has no name: `pwd` needs a directory. -/
theorem cwdName_nonDir {fs : FSState} {ino : InodeId} {node : Inode}
    (h0 : ino ≠ 0) (h : fs.inodes.get ino = some node) (hk : node.kind ≠ .dir) :
    cwdName fs ino = none := by
  unfold cwdName
  cases ino with
  | zero => exact absurd rfl h0
  | succ n =>
    cases fs.inodes.length with
    | zero => rfl
    | succ m =>
      simp only [cwdPath]
      rw [h]
      obtain ⟨kind, mode, uid, gid, data, atime, mtime, ctime, xattrs⟩ := node
      cases kind with
      | dir => exact absurd rfl hk
      | file => rfl
      | symlink => rfl

end BashLean.Semantics
