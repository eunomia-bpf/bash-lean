import BashLean.Semantics.ControlFlow
import BashLean.Semantics.Umask

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## The `umask` builtin -/

/-- Octal numerals parse by their value, with leading zeroes
allowed, and the width bound rejects numerals over `0o7777`. -/
theorem parseOctalMode_values :
    parseOctalMode "022" = some 18 ∧ parseOctalMode "0" = some 0 ∧
      parseOctalMode "7777" = some 4095 ∧ parseOctalMode "010" = some 8 ∧
      parseOctalMode "0002" = some 2 ∧ parseOctalMode "777" = some 511 := by
  decide

/-- An empty mode, a digit `8` or `9`, a non-octal character, a
numeral over `0o7777`, and a numeral with more than four digits
are all rejected. -/
theorem parseOctalMode_reject :
    parseOctalMode "" = none ∧ parseOctalMode "888" = none ∧
      parseOctalMode "8" = none ∧ parseOctalMode "10000" = none ∧
      parseOctalMode "00022" = none ∧ parseOctalMode "22x" = none := by
  decide

/-- `umask` options are the `S` and `p` clusters only, in any
order, and a leading `-` word that is not a cluster is rejected. -/
theorem parseUmaskArgs_cases :
    parseUmaskArgs [] = some (false, false, []) ∧
      parseUmaskArgs ["-S"] = some (true, false, []) ∧
      parseUmaskArgs ["-p", "-S", "022"] = some (true, true, ["022"]) ∧
      parseUmaskArgs ["-Sp", "077"] = some (true, true, ["077"]) ∧
      parseUmaskArgs ["-x"] = none ∧ parseUmaskArgs ["-"] = none := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [parseUmaskArgs, parseUmaskArgsAux] <;> simp [isUmaskCluster]

/-- The plain and `-p` renderings are four-digit zero-padded
octal; `-p` prefixes `umask ` and `-S` takes precedence over
the plain form. -/
theorem renderUmask_octal :
    renderUmask false false 18 = "0022" ∧ renderUmask false true 18 = "umask 0022" ∧
      renderUmask false false 0 = "0000" ∧ renderUmask false false 511 = "0777" ∧
      renderUmask false false 4095 = "7777" ∧
      renderUmask false false 2 = "0002" := by
  decide

/-- The `-S` rendering lists the permitted bits of each class
and omits the masked ones, including the all-masked and
all-permitted extremes. -/
theorem renderUmask_symbolic :
    renderUmask true false 18 = "u=rwx,g=rx,o=rx" ∧
      renderUmask true false 63 = "u=rwx,g=,o=" ∧
      renderUmask true false 511 = "u=,g=,o=" ∧
      renderUmask true false 4095 = "u=,g=,o=" ∧
      renderUmask true false 0 = "u=rwx,g=rwx,o=rwx" ∧
      renderUmask true false 27 = "u=rwx,g=r,o=r" ∧
      renderUmask true false 2 = "u=rwx,g=rwx,o=rx" := by
  decide

/-- Printing a mask writes the rendering and a newline through
`writeAll` on descriptor `1`: success reports `0` and a failed
write reports `1`, keeping the world `writeAll` left. -/
theorem printUmask_ok {w w' : World} {sym sh : Bool} {m : Nat}
    (h : writeAll w 1 ((renderUmask sym sh m).toByteArray.toList ++ [10]) = (.ok (), w')) :
    printUmask w sym sh m = some (0, w') := by
  simp [printUmask, h]

theorem printUmask_error {w w' : World} {sym sh : Bool} {m : Nat} {e : Errno}
    (h : writeAll w 1 ((renderUmask sym sh m).toByteArray.toList ++ [10]) = (.error e, w')) :
    printUmask w sym sh m = some (1, w') := by
  simp [printUmask, h]

/-- An invalid option reports `2` and leaves the world alone. -/
theorem runUmask_bad_option (w : World) :
    runUmask w ["-x"] = some (2, w) ∧ runUmask w ["-"] = some (2, w) := by
  constructor <;> simp only [runUmask, parseUmaskArgs, parseUmaskArgsAux] <;>
    simp [isUmaskCluster]

/-- A bad mode reports `1` and leaves the world alone. -/
theorem runUmask_bad_mode (w : World) :
    runUmask w ["888"] = some (1, w) ∧ runUmask w ["10000"] = some (1, w) ∧
      runUmask w [""] = some (1, w) := by
  have h1 : parseUmaskArgs ["888"] = some (false, false, ["888"]) := by
    simp only [parseUmaskArgs, parseUmaskArgsAux] <;> simp [isUmaskCluster]
  have h2 : parseUmaskArgs ["10000"] = some (false, false, ["10000"]) := by
    simp only [parseUmaskArgs, parseUmaskArgsAux] <;> simp [isUmaskCluster]
  have h3 : parseUmaskArgs [""] = some (false, false, [""]) := by
    simp only [parseUmaskArgs, parseUmaskArgsAux] <;> simp [isUmaskCluster]
  refine ⟨?_, ?_, ?_⟩
  · simp only [runUmask, h1, show parseOctalMode "888" = none from by decide]
  · simp only [runUmask, h2, show parseOctalMode "10000" = none from by decide]
  · simp only [runUmask, h3, show parseOctalMode "" = none from by decide]

/-- Setting a mode runs the syscall and prints nothing for a
plain set: the result is `0` in the world the syscall
produced, and a syscall failure fails closed. -/
theorem runUmask_set {w w' : World} {old : Nat}
    (hs : w.syscall (.umask 18) = (.ok (.okNat old), w')) :
    runUmask w ["022"] = some (0, w') := by
  have hp : parseUmaskArgs ["022"] = some (false, false, ["022"]) := by
    simp only [parseUmaskArgs, parseUmaskArgsAux] <;> simp [isUmaskCluster]
  have hm : parseOctalMode "022" = some 18 := by decide
  simp only [runUmask, hp, hm, hs]
  rfl

/-- Setting a mode with `-S` prints the new mask symbolically,
not the previous one: the result is whatever `printUmask`
does for the new mask in the world the syscall produced.
With `-p`, a set prints nothing, as a plain set does. -/
theorem runUmask_set_print {w w' : World} {old : Nat}
    (hs : w.syscall (.umask 18) = (.ok (.okNat old), w')) :
    runUmask w ["-S", "022"] = printUmask w' true false 18 ∧
      runUmask w ["-p", "022"] = some (0, w') := by
  have hp : parseUmaskArgs ["-S", "022"] = some (true, false, ["022"]) := by
    simp only [parseUmaskArgs, parseUmaskArgsAux] <;> simp [isUmaskCluster]
  have hp' : parseUmaskArgs ["-p", "022"] = some (false, true, ["022"]) := by
    simp only [parseUmaskArgs, parseUmaskArgsAux] <;> simp [isUmaskCluster]
  have hm : parseOctalMode "022" = some 18 := by decide
  constructor <;> simp only [runUmask, hp, hp', hm, hs] <;> rfl

theorem runUmask_set_fail {w w' : World} {e : Errno}
    (hs : w.syscall (.umask 18) = (.error e, w')) :
    runUmask w ["022"] = none := by
  have hp : parseUmaskArgs ["022"] = some (false, false, ["022"]) := by
    simp only [parseUmaskArgs, parseUmaskArgsAux] <;> simp [isUmaskCluster]
  have hm : parseOctalMode "022" = some 18 := by decide
  simp only [runUmask, hp, hm, hs]

/-- Querying reads the mask from the process table and prints
it in the same world. -/
theorem runUmask_query {w : World} {m : UInt32}
    (hp : w.fs.procs.get w.pid = some ⟨0, 0, m, 0, [], []⟩) :
    runUmask w [] = printUmask w false false m.toNat := by
  have hq : parseUmaskArgs [] = some (false, false, []) := rfl
  have hc : currentUmask w = some m := by simp [currentUmask, hp]
  simp only [runUmask, hq, hc]

/-- The mask a `umask` set installs is the one the next query
reads, for any world whose process table has an entry for its
pid. The new entry keeps the old process's credentials, cwd
and descriptors; only the mask changes, as the `umask`
syscall does. -/
theorem currentUmask_after_syscall {w w' : World} {m : UInt32} {proc : ProcState}
    (hp : w.fs.procs.get w.pid = some proc)
    (hs : w.syscall (.umask m) = (.ok (.okNat proc.umask.toNat), w')) :
    currentUmask w' = some (m &&& Mode.RWX_MASK) ∧
      w'.fs.procs.get w'.pid = some { proc with umask := m &&& Mode.RWX_MASK } := by
  have hpipe : w.pipeOp? (.umask m) = none := rfl
  have hreq : requiresProcessRequest (.umask m) = false := rfl
  have heval : evalOp .linux w.pid (.umask m) w.fs =
      [.ok (w.fs.setProc w.pid { proc with umask := m &&& Mode.RWX_MASK })
        (.okNat proc.umask.toNat)] := by
    simp [evalOp, lookupProc, hp]
  simp only [World.syscall, hreq, if_false, hpipe, World.linux, heval] at hs
  have hw' : w' = { w with fs := w.fs.setProc w.pid { proc with umask := m &&& Mode.RWX_MASK } } :=
    Prod.ext_iff.mp hs |>.2.symm
  subst hw'
  simp [currentUmask, FSState.setProc]

/-- Restoring a `umask` result keeps the new mask while
restoring the descriptor table: the restored world's current
process is the post-command process, and every other field
follows `restoreShellWorld`. -/
theorem restoreUmaskWorld_mask {before after : World} {proc : ProcState}
    (hp : after.fs.procs.get after.pid = some proc) :
    (restoreUmaskWorld before after).fs.procs.get after.pid = some proc ∧
      (restoreUmaskWorld before after).fs.procs =
        (restoreShellWorld before after).fs.procs.set after.pid proc := by
  simp [restoreUmaskWorld, hp]


end BashLean.Semantics
