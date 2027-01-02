import BashLean.Semantics.ControlFlow

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## `cd` builtin -/

/-- The root directory has physical path `"/"` with any positive
fuel. -/
theorem inodePath_root {fuel : Nat} (h : 0 < fuel) :
    inodePath FSState.init fuel FSState.rootIno = some "/" := by
  cases fuel with
  | zero => omega
  | succ _ => rfl

/-- The root's stored parent is itself, so the walk terminates at
the root instead of descending forever. -/
theorem inodePathAux_root_self {s : FSState} {fuel : Nat}
    (h : 0 < fuel) (hroot : s.inodes.get FSState.rootIno =
      some ⟨.dir, 0x01ED, 0, 0, .dir (some FSState.rootIno) [], ⟨1, 0⟩,
        ⟨1, 0⟩, ⟨1, 0⟩, []⟩) :
    inodePathAux s fuel FSState.rootIno [] = some [] := by
  cases fuel with
  | zero => omega
  | succ _ =>
    unfold inodePathAux
    rw [hroot]
    rfl

/-- A directory whose parent chain has no root reports `none`
rather than inventing a path. -/
theorem inodePathAux_noParent {s : FSState} {fuel : Nat} {ino : InodeId}
    (h : s.inodes.get ino =
      some ⟨.dir, 0x01ED, 0, 0, .dir none [], ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, []⟩) :
    inodePathAux s fuel ino [] = none := by
  cases fuel with
  | zero => rfl
  | succ n => simp [inodePathAux, h]

/-- `cd` with no arguments and no `HOME` reports `1` and leaves
the state unchanged. -/
theorem evalCd_home_unset {w : World} {env : Env}
    (h : Env.lookup env "HOME" = none) :
    evalCd (w, env) [] = some (.normal 1, (w, env)) := by
  simp [evalCd, h]

/-- `cd -` with no `OLDPWD` reports `1` and leaves the state
unchanged. -/
theorem evalCd_oldpwd_unset {w : World} {env : Env}
    (h : Env.lookup env "OLDPWD" = none) :
    evalCd (w, env) ["-"] = some (.normal 1, (w, env)) := by
  simp [evalCd, h]

/-- `cd` with two arguments reports `2` and leaves the state
unchanged. -/
theorem evalCd_two_args (w : World) (env : Env) (a b : String)
    (ha : a ≠ "-") (hb : a ≠ "--") :
    evalCd (w, env) [a, b] = some (.normal 2, (w, env)) := by
  simp [evalCd, ha, hb]

/-- `cd --` is dropped once, at the front, before the remaining
arguments are read. -/
theorem evalCd_dashdash (w : World) (env : Env) :
    evalCd (w, env) ["--", "-"] = evalCd (w, env) ["-"] := rfl

/-- A failed `chdir` reports `1` with the state unchanged: the
target is resolved by the OS model, not approximated here. -/
theorem evalCdTarget_error {w : World} {env : Env} {target : String}
    (h : w.syscall (.chdir target) = (.error .ENOENT, w)) :
    evalCdTarget (w, env) target = some (.normal 1, (w, env)) := by
  simp [evalCdTarget, h]

/-- `cd` is no longer rejected as an unmodelled builtin. -/
theorem cd_not_unmodelled : "cd" ∉ unmodelledBuiltins := by decide

end BashLean.Semantics
