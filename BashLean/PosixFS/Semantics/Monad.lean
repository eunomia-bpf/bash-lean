-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 LW-54
-- Adapted from LW-54/lean-posixfs. See NOTICE.

import BashLean.PosixFS.Core.State

/-!
# Nondeterministic Filesystem Monad (`FSM`)

Represents POSIX.1-2024 nondeterminism directly inside pure Lean 4 Core:
- Multiple valid error codes when several error conditions hold simultaneously
  (`checkErrors` yields one outcome per true condition under `.posix`, and the
  single Linux-precedence outcome under `.linux`)
- Implementation-defined behavior choices (`choose`, `raises`)
- Unspecified behavior markers (`unspecified`)

Proves generic monadic meta-theorems so invariant preservation and error purity
compose cleanly across every syscall.
-/

namespace BashLean.PosixFS

inductive Outcome (S α : Type) where
  | ok          (s : S) (val : α)
  | err         (s : S) (e : Errno)
  | unspecified (msg : String)
  deriving DecidableEq, Repr

abbrev FSM (α : Type) := FSState → List (Outcome FSState α)

namespace FSM

def pure {α : Type} (a : α) : FSM α :=
  fun s => [.ok s a]

def bind {α β : Type} (u : FSM α) (f : α → FSM β) : FSM β :=
  fun s => (u s).flatMap fun
    | .ok s' a        => f a s'
    | .err s' e       => [.err s' e]
    | .unspecified m  => [.unspecified m]

instance : Monad FSM where
  pure := FSM.pure
  bind := FSM.bind

def get : FSM FSState :=
  fun s => [.ok s s]

def put (s' : FSState) : FSM Unit :=
  fun _ => [.ok s' ()]

def modify (f : FSState → FSState) : FSM Unit :=
  fun s => [.ok (f s) ()]

def raise {α : Type} (e : Errno) : FSM α :=
  fun s => [.err s e]

def raises {α : Type} (es : List Errno) : FSM α :=
  fun s => es.map (.err s)

def unspecified {α : Type} (msg : String) : FSM α :=
  fun _ => [.unspecified msg]

def choose {α : Type} (xs : List α) : FSM α :=
  fun s => xs.map (.ok s)

/-- Check a list of `(errno, condition)` pairs.
- If no condition holds, succeeds with `()`.
- Under `traits.multiErrorNondet = true` (POSIX.1-2024), emits every triggered errno.
- Otherwise (Linux/macOS/FreeBSD), emits the first triggered errno (kernel precedence). -/
def checkErrors (prof : OsProfile) (checks : List (Errno × Bool)) : FSM Unit :=
  let triggered := checks.filterMap fun (e, cond) => if cond then some e else none
  match triggered with
  | [] => FSM.pure ()
  | e :: rest =>
    if prof.traits.multiErrorNondet then
      raises (e :: rest)
    else
      raise e

/-- Extract a single deterministic result (used by `execOp` and the Linux oracle). -/
def runDet {α : Type} (s : FSState) (m : FSM α) (fallback : Errno := .EIO) :
    FSState × Except Errno α :=
  match m s with
  | .ok s' a :: _  => (s', .ok a)
  | .err s' e :: _ => (s', .error e)
  | _              => (s, .error fallback)

/-! ## Generic Monadic Meta-Properties -/

def PreservesWF {α : Type} (m : FSM α) : Prop :=
  ∀ s, s.WF → ∀ out ∈ m s,
    match out with
    | .ok s' _       => s'.WF
    | .err s' _      => s'.WF
    | .unspecified _ => True

def ErrPure {α : Type} (m : FSM α) : Prop :=
  ∀ s s' e, .err s' e ∈ m s → s' = s

def ReadOnly {α : Type} (m : FSM α) : Prop :=
  ∀ s out, out ∈ m s →
    match out with
    | .ok s' _       => s' = s
    | .err s' _      => s' = s
    | .unspecified _ => True

theorem pure_preservesWF {α : Type} (a : α) : PreservesWF (FSM.pure a) := by
  intro s hwf out hout
  simp only [FSM.pure, List.mem_singleton] at hout
  subst hout; exact hwf

theorem get_preservesWF : PreservesWF FSM.get := by
  intro s hwf out hout
  simp only [FSM.get, List.mem_singleton] at hout
  subst hout; exact hwf

theorem raise_preservesWF {α : Type} (e : Errno) : PreservesWF (FSM.raise (α := α) e) := by
  intro s hwf out hout
  simp only [FSM.raise, List.mem_singleton] at hout
  subst hout; exact hwf

theorem raises_preservesWF {α : Type} (es : List Errno) : PreservesWF (FSM.raises (α := α) es) := by
  intro s hwf out hout
  simp only [FSM.raises, List.mem_map] at hout
  rcases hout with ⟨_, _, rfl⟩
  exact hwf

theorem unspecified_preservesWF {α : Type} (msg : String) :
    PreservesWF (FSM.unspecified (α := α) msg) := by
  intro s _ out hout
  simp only [FSM.unspecified, List.mem_singleton] at hout
  subst hout; trivial

theorem choose_preservesWF {α : Type} (xs : List α) : PreservesWF (FSM.choose xs) := by
  intro s hwf out hout
  simp only [FSM.choose, List.mem_map] at hout
  rcases hout with ⟨_, _, rfl⟩
  exact hwf

theorem checkErrors_preservesWF (prof : OsProfile) (checks : List (Errno × Bool)) :
    PreservesWF (checkErrors prof checks) := by
  unfold checkErrors
  cases htr : checks.filterMap (fun p => if p.2 then some p.1 else none) with
  | nil =>
    exact pure_preservesWF ()
  | cons e rest =>
    split
    · exact raises_preservesWF _
    · exact raise_preservesWF _

theorem bind_preservesWF {α β : Type} {u : FSM α} {f : α → FSM β}
    (hu : PreservesWF u) (hf : ∀ a, PreservesWF (f a)) :
    PreservesWF (FSM.bind u f) := by
  intro s hwf out hout
  simp only [FSM.bind, List.mem_flatMap] at hout
  rcases hout with ⟨o1, ho1, ho2⟩
  have h1 := hu s hwf o1 ho1
  cases o1 with
  | ok s1 a => exact hf a s1 h1 out ho2
  | err s1 e =>
    simp only [List.mem_singleton] at ho2
    subst ho2; exact h1
  | unspecified msg =>
    simp only [List.mem_singleton] at ho2
    subst ho2; trivial

theorem pure_errPure {α : Type} (a : α) : ErrPure (FSM.pure a) := by
  intro s s' e h
  simp [FSM.pure] at h

theorem get_readOnly : ReadOnly FSM.get := by
  intro s out h
  simp only [FSM.get, List.mem_singleton] at h
  subst h; rfl

theorem raise_errPure {α : Type} (e : Errno) : ErrPure (FSM.raise (α := α) e) := by
  intro s s' e' h
  simp only [FSM.raise, List.mem_singleton] at h
  cases h; rfl

theorem raises_errPure {α : Type} (es : List Errno) : ErrPure (FSM.raises (α := α) es) := by
  intro s s' e' h
  simp only [FSM.raises, List.mem_map] at h
  rcases h with ⟨_, _, heq⟩
  cases heq; rfl

theorem checkErrors_readOnly (prof : OsProfile) (checks : List (Errno × Bool)) :
    ReadOnly (checkErrors prof checks) := by
  unfold checkErrors
  cases htr : checks.filterMap (fun p => if p.2 then some p.1 else none) with
  | nil =>
    intro s out h; simp only [FSM.pure, List.mem_singleton] at h; subst h; rfl
  | cons e rest =>
    split
    · intro s out h; simp only [FSM.raises, List.mem_map] at h; rcases h with ⟨_, _, rfl⟩; rfl
    · intro s out h; simp only [FSM.raise, List.mem_singleton] at h; subst h; rfl

theorem checkErrors_errPure (prof : OsProfile) (checks : List (Errno × Bool)) :
    ErrPure (checkErrors prof checks) := fun s s' e h =>
  checkErrors_readOnly prof checks s (.err s' e) h

theorem readOnly_bind_errPure {α β : Type} {u : FSM α} {f : α → FSM β}
    (hu : ReadOnly u) (hf : ∀ a, ErrPure (f a)) :
    ErrPure (FSM.bind u f) := by
  intro s s' e h
  simp only [FSM.bind, List.mem_flatMap] at h
  rcases h with ⟨o1, ho1, ho2⟩
  have hro := hu s o1 ho1
  cases o1 with
  | ok s1 a =>
    dsimp only at hro; subst hro
    exact hf a s1 s' e ho2
  | err s1 e1 =>
    simp only [List.mem_singleton] at ho2
    cases ho2; exact hro
  | unspecified _ =>
    simp only [List.mem_singleton] at ho2
    cases ho2

theorem readOnly_bind_readOnly {α β : Type} {u : FSM α} {f : α → FSM β}
    (hu : ReadOnly u) (hf : ∀ a, ReadOnly (f a)) :
    ReadOnly (FSM.bind u f) := by
  intro s out h
  simp only [FSM.bind, List.mem_flatMap] at h
  rcases h with ⟨o1, ho1, ho2⟩
  have hro := hu s o1 ho1
  cases o1 with
  | ok s1 a =>
    dsimp only at hro; subst hro
    exact hf a s1 out ho2
  | err s1 e1 =>
    simp only [List.mem_singleton] at ho2
    subst ho2; exact hro
  | unspecified _ =>
    simp only [List.mem_singleton] at ho2
    subst ho2; trivial

theorem readOnly_errPure {α : Type} {m : FSM α} (h : ReadOnly m) : ErrPure m :=
  fun s s' e hm => h s (.err s' e) hm

end FSM

end BashLean.PosixFS
