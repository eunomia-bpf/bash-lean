import BashLean.Semantics.Umask

/-! # Proofs about the `umask` builtin

The theorems pin the observable contract of `runUmask`: an octal
set goes through the `umask` syscall and lands in the active
process's entry (and nowhere else), a symbolic set is validated
before anything is set, and an invalid mode or option leaves the
world exactly unchanged. `restoreShellWorld` carries the active
process's mask across a command boundary, so a set survives the
descriptor restoration a simple or compound command runs, while
other processes keep their masks. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- The syscall result for a `umask` set in a world whose active
process is present: the world is unchanged except for the active
process's mask, masked to nine bits, and the result is the
previous mask. -/
theorem syscall_umask {w : World} {p : ProcState} {mask : UInt32}
    (hp : w.fs.procs.get w.pid = some p) :
    w.syscall (.umask mask) =
      (.ok (.okNat p.umask.toNat),
        { w with fs := w.fs.setProc w.pid { p with umask := mask &&& Mode.RWX_MASK } }) := by
  have plain : w.pipeOp? (.umask mask) = none := rfl
  simp [World.syscall, requiresProcessRequest, plain, World.linux, evalOp,
    lookupProc, hp]

/-- Setting an octal mode lands in the active process's entry
with the syscall's nine-bit masking, and reports `0`. -/
theorem runUmask_octal {w : World} {p : ProcState} {mode : String} {v : UInt32}
    (hp : w.fs.procs.get w.pid = some p)
    (hmode : octalMode? mode = some v)
    (hnot : parseUmaskOpts {} [mode] = .args {} [mode]) :
    runUmask w [mode] =
      some (0, { w with fs := w.fs.setProc w.pid { p with umask := v &&& Mode.RWX_MASK } }) := by
  simp [runUmask, hnot, hmode, syscall_umask hp]

/-- A query against the active process writes its four octal
digits to descriptor `1`; a successful write reports `0` in the
world `writeAll` produced. -/
theorem runUmask_query {w w' : World} {p : ProcState}
    (hp : w.fs.procs.get w.pid = some p)
    (hw : writeAll w 1 (octalDigits p.umask ++ [10]) = (.ok (), w')) :
    runUmask w [] = some (0, w') := by
  simp [runUmask, parseUmaskOpts, activeMask, hp, umaskQueryBytes, hw]

/-- An invalid option reports `2` with the world unchanged. -/
theorem runUmask_badOption (w : World) (args : List String)
    (h : parseUmaskOpts {} args = .badOption) :
    runUmask w args = some (2, w) := by
  simp [runUmask, h]

/-- An invalid symbolic mode reports `1` with the world
unchanged: the whole mode is validated before the syscall runs. -/
theorem runUmask_invalid_symbolic {w : World} {mode : String}
    (h : octalMode? mode = none)
    (hbad : ∀ mask : UInt32, applySymbolicMode (allowedOf mask) mode = none)
    (hscan : parseUmaskOpts {} [mode] = .args {} [mode]) :
    runUmask w [mode] = some (1, w) := by
  simp only [runUmask, hscan, h]
  cases hmask : activeMask w with
  | none => rfl
  | some mask => simp [hbad mask]

/-- The mask whose allowed bits are the classes of a mask below
`0o1000` is the mask itself: the symbolic layer sets the mask
it reads back. -/
theorem maskOf_allowedOf {mask : UInt32} (h : mask.toNat ≤ 0o777) :
    maskOf (allowedOf mask) = mask := by
  have hn : mask.toNat < 2 ^ 9 := by omega
  have hx : 0o777 ^^^ mask.toNat < 2 ^ 9 :=
    Nat.xor_lt_two_pow (by decide) hn
  have h1 : (0o777 ^^^ mask.toNat) >>> 6 &&& 7 = (0o777 ^^^ mask.toNat) / 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    have e : (0o777 ^^^ mask.toNat) / 2 ^ 6 &&& 7 = (0o777 ^^^ mask.toNat) / 2 ^ 6 := by
      have e' : (0o777 ^^^ mask.toNat) / 2 ^ 6 &&& (2 ^ 3 - 1) =
          (0o777 ^^^ mask.toNat) / 2 ^ 6 % 2 ^ 3 :=
        Nat.and_two_pow_sub_one_eq_mod _ _
      rw [show (2 ^ 3 - 1 : Nat) = 7 by decide] at e'
      rw [e']
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]
  have h2 : (0o777 ^^^ mask.toNat) >>> 3 &&& 7 =
      ((0o777 ^^^ mask.toNat) / 8) % 8 := by
    rw [Nat.shiftRight_eq_div_pow]
    have e : (0o777 ^^^ mask.toNat) / 2 ^ 3 &&& 7 =
        (0o777 ^^^ mask.toNat) / 2 ^ 3 % 2 ^ 3 := by
      have e' := Nat.and_two_pow_sub_one_eq_mod ((0o777 ^^^ mask.toNat) / 2 ^ 3) 3
      rw [show (2 ^ 3 - 1 : Nat) = 7 by decide] at e'
      exact e'
    rw [e]
  have h3 : (0o777 ^^^ mask.toNat) &&& 7 = (0o777 ^^^ mask.toNat) % 8 := by
    have e : (0o777 ^^^ mask.toNat) &&& 7 = (0o777 ^^^ mask.toNat) % 2 ^ 3 := by
      have e' := Nat.and_two_pow_sub_one_eq_mod (0o777 ^^^ mask.toNat) 3
      rw [show (2 ^ 3 - 1 : Nat) = 7 by decide] at e'
      exact e'
    rw [e]
  have hsplit : ((0o777 ^^^ mask.toNat) >>> 6 &&& 7) <<< 6 |||
      (((0o777 ^^^ mask.toNat) >>> 3 &&& 7) <<< 3) |||
      ((0o777 ^^^ mask.toNat) &&& 7) = 0o777 ^^^ mask.toNat := by
    rw [h1, h2, h3, Nat.or_assoc]
    have hlow : ((0o777 ^^^ mask.toNat) / 8 % 8) <<< 3 ||| (0o777 ^^^ mask.toNat) % 8 =
        ((0o777 ^^^ mask.toNat) / 8 % 8) * 8 + (0o777 ^^^ mask.toNat) % 8 := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (show (0o777 ^^^ mask.toNat) % 8 < 2 ^ 3 by omega) _]
      rw [Nat.shiftLeft_eq]
    rw [hlow, ← Nat.shiftLeft_add_eq_or_of_lt
      (show ((0o777 ^^^ mask.toNat) / 8 % 8) * 8 + (0o777 ^^^ mask.toNat) % 8 < 2 ^ 6 by omega)
      ((0o777 ^^^ mask.toNat) / 64)]
    rw [Nat.shiftLeft_eq]
    omega
  have hxx : 0o777 ^^^ (0o777 ^^^ mask.toNat) = mask.toNat := by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have htoNat : (0o777 ^^^ (0o777 ^^^ mask.toNat)).toUInt32 = mask := by
    rw [hxx]
    exact UInt32.toNat_inj.1 (by simp)
  show maskOf (allowedOf mask) = mask
  unfold maskOf
  show (0o777 ^^^ (((allowedOf mask).1 <<< 6) ||| ((allowedOf mask).2.1 <<< 3) ||| (allowedOf mask).2.2)).toUInt32 = mask
  unfold allowedOf
  simp only
  rw [hsplit, htoNat]

/-- After a successful set, the active process's entry carries
the new mask and every other entry keeps its old value. -/
theorem runUmask_octal_active {w : World} {p : ProcState} {mode : String} {v : UInt32}
    (hp : w.fs.procs.get w.pid = some p)
    (hmode : octalMode? mode = some v)
    (hscan : parseUmaskOpts {} [mode] = .args {} [mode]) :
    ∃ w' : World, runUmask w [mode] = some (0, w') ∧
      w'.fs.procs.get w.pid = some { p with umask := v &&& Mode.RWX_MASK } := by
  refine ⟨_, runUmask_octal hp hmode hscan, ?_⟩
  exact AssocMap.get_set_eq _ _ _

/-- A set made in a world survives `restoreShellWorld`: the
restored world's active process carries the new mask, while
every other process keeps its pre-command entry. -/
theorem restoreShellWorld_keeps_set {before after : World} {p bp : ProcState}
    (ha : after.fs.procs.get before.pid = some p)
    (hb : before.fs.procs.get before.pid = some bp)
    (hne : p.umask ≠ bp.umask) :
    (restoreShellWorld before after).fs.procs.get before.pid =
        some { bp with umask := p.umask } ∧
      ∀ pid ≠ before.pid, (restoreShellWorld before after).fs.procs.get pid =
        before.fs.procs.get pid := by
  constructor
  · exact restoreShellWorld_active_mask ha hb
  · intro pid hpid
    rw [restoreShellWorld_procs ha hb]
    by_cases h : p.umask == bp.umask
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact AssocMap.get_set_ne _ _ hpid

/-- A subshell's `umask` set does not leak into the parent: the
child's entry is dropped with the pre-command table, and the
parent keeps its own mask. -/
theorem restoreShellWorld_drops_child {before after : World} {bp : ProcState}
    (ha : after.fs.procs.get before.pid = none)
    (hb : before.fs.procs.get before.pid = some bp) :
    (restoreShellWorld before after).fs.procs.get before.pid = some bp ∧
      (restoreShellWorld before after).fs.procs = before.fs.procs := by
  exact ⟨restoreShellWorld_active_mask_missing ha hb,
    restoreShellWorld_procs_noAfter ha⟩

end BashLean.Semantics
