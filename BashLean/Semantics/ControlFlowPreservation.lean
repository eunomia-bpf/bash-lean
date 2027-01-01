import BashLean.Semantics.ControlFlow

/-! Preservation theorems for the control-flow evaluator. -/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Preservation

Every evaluation outcome leaves a well-formed world when the input
world was well-formed. Control flow never bypasses `OS.run` /
`runRedirs`, so the proof is one induction on the fuel over the
single dispatch, with the kernel base cases (`evalTest`, builtins,
external commands, `runRedirs`) following from
`OS.run_preserves_wf` / `World.syscall_wf`. -/

/-- One `runStep` preserves well-formedness. -/
theorem runStep_preserves_wf {w : World} {fresh : Option Fd} {step : RedirStep}
    (h : w.fs.WF) : (runStep w fresh step).2.fs.WF := by
  cases step
  · rename_i path flags
    simp only [runStep]
    cases hsc : w.syscall (.open path flags 0o666) with
    | mk res w' =>
      have h2 : (w.syscall (.open path flags 0o666)).2.fs.WF := World.syscall_wf h _
      rw [hsc] at h2
      cases res
      · cases ‹PosixResult› <;> exact h2
      · exact h2
      · exact h2
      · exact h2
  · rename_i src dst
    simp only [runStep]
    cases hsc : w.syscall (.dup2 (if src == freshFd then fresh.getD src else src)
        (if dst == freshFd then fresh.getD dst else dst)) with
    | mk res w' =>
      have h2 : (w.syscall (.dup2 (if src == freshFd then fresh.getD src else src)
          (if dst == freshFd then fresh.getD dst else dst))).2.fs.WF := World.syscall_wf h _
      rw [hsc] at h2
      cases res <;> exact h2
  · rename_i fd
    simp only [runStep]
    cases hsc : w.syscall (.close (if fd == freshFd then fresh.getD fd else fd)) with
    | mk res w' =>
      have h2 : (w.syscall (.close (if fd == freshFd then fresh.getD fd else fd))).2.fs.WF :=
        World.syscall_wf h _
      rw [hsc] at h2
      cases res <;> exact h2
  · simp only [runStep]
    cases hmk : w.makePipe false false with
    | mk res w' =>
      have h2 : (w.makePipe false false).2.fs.WF := World.makePipe_wf h false false
      rw [hmk] at h2
      cases res <;> exact h2

/-- The fold inside `runSteps` preserves well-formedness for any
accumulator whose world is well-formed. -/
theorem runSteps_fold_preserves_wf :
    ∀ (steps : List RedirStep) (acc : Result (Option Fd) × World),
      acc.2.fs.WF → (steps.foldl (fun acc step =>
        match acc with
        | (.error e, w') => (.error e, w')
        | (.unsupported why, w') => (.unsupported why, w')
        | (.blocked, w') => (.blocked, w')
        | (.ok fresh, w') => runStep w' fresh step) acc).2.fs.WF
  | [], acc, h => h
  | step :: steps, acc, h => by
    rw [List.foldl_cons]
    apply runSteps_fold_preserves_wf
    cases acc with
    | mk res w =>
      cases res
      · exact runStep_preserves_wf h
      · exact h
      · exact h
      · exact h

theorem runSteps_preserves_wf {w : World} {steps : List RedirStep}
    (h : w.fs.WF) : (runSteps w steps).2.fs.WF := by
  unfold runSteps
  exact runSteps_fold_preserves_wf steps (.ok none, w) h

theorem runRedirs_preserves_wf {w : World} {env : Env} {rs : List Redirection}
    (h : w.fs.WF) : (runRedirs w env rs).2.fs.WF := by
  unfold runRedirs
  split
  · exact h
  · exact runSteps_preserves_wf h

/-- The world a `testFile` probe returns is an `OS.run` result world,
so it is well-formed. -/
theorem testFile_preserves_wf {st : EvalState} {w : Word} {t : FileTest}
    (h : st.world.fs.WF) {b : Bool} {w' : World}
    (ht : testFile st w t = some (b, w')) : w'.fs.WF := by
  cases hw : expandWord st w with
  | none => rw [testFile, hw] at ht; cases ht
  | some path =>
    cases t
    · rw [testFile, hw] at ht
      cases hrun : OS.run st.world (.syscall (.stat path)) with
      | mk res evs =>
        have h2 := OS.run_preserves_wf st.world (.syscall (.stat path)) h
        rw [hrun] at h2
        cases res
        · cases ‹PosixResult› <;> simp only [hrun] at ht <;> rw [← (Prod.mk.inj (Option.some.inj ht)).2] <;> exact h2
        all_goals simp only [hrun] at ht
        all_goals rw [← (Prod.mk.inj (Option.some.inj ht)).2]
        all_goals exact h2
    · rw [testFile, hw] at ht
      cases hrun : OS.run st.world (.syscall (.stat path)) with
      | mk res evs =>
        have h2 := OS.run_preserves_wf st.world (.syscall (.stat path)) h
        rw [hrun] at h2
        cases res
        · cases ‹PosixResult› <;> simp only [hrun] at ht <;> rw [← (Prod.mk.inj (Option.some.inj ht)).2] <;> exact h2
        all_goals simp only [hrun] at ht
        all_goals rw [← (Prod.mk.inj (Option.some.inj ht)).2]
        all_goals exact h2
    · rw [testFile, hw] at ht
      cases hrun : OS.run st.world (.syscall (.stat path)) with
      | mk res evs =>
        have h2 := OS.run_preserves_wf st.world (.syscall (.stat path)) h
        rw [hrun] at h2
        cases res
        · cases ‹PosixResult› <;> simp only [hrun] at ht <;> rw [← (Prod.mk.inj (Option.some.inj ht)).2] <;> exact h2
        all_goals simp only [hrun] at ht
        all_goals rw [← (Prod.mk.inj (Option.some.inj ht)).2]
        all_goals exact h2
    · rw [testFile, hw] at ht
      cases hrun : OS.run st.world (.syscall (.stat path)) with
      | mk res evs =>
        have h2 := OS.run_preserves_wf st.world (.syscall (.stat path)) h
        rw [hrun] at h2
        cases res
        · cases ‹PosixResult› <;> simp only [hrun] at ht <;> rw [← (Prod.mk.inj (Option.some.inj ht)).2] <;> exact h2
        all_goals simp only [hrun] at ht
        all_goals rw [← (Prod.mk.inj (Option.some.inj ht)).2]
        all_goals exact h2
    · rw [testFile, hw] at ht
      cases hrun : OS.run st.world (.syscall (.stat path)) with
      | mk res evs =>
        have h2 := OS.run_preserves_wf st.world (.syscall (.stat path)) h
        rw [hrun] at h2
        cases res
        · cases ‹PosixResult› <;> simp only [hrun] at ht <;> rw [← (Prod.mk.inj (Option.some.inj ht)).2] <;> exact h2
        all_goals simp only [hrun] at ht
        all_goals rw [← (Prod.mk.inj (Option.some.inj ht)).2]
        all_goals exact h2
    · rw [testFile, accessMask, hw] at ht
      cases hrun : OS.run st.world (.syscall (.access path { wantR := true, wantW := false, wantX := false })) with
      | mk res evs =>
        have h2 := OS.run_preserves_wf st.world (.syscall (.access path { wantR := true, wantW := false, wantX := false })) h
        rw [hrun] at h2
        cases res
        · cases ‹PosixResult› <;> simp only [hrun] at ht <;> rw [← (Prod.mk.inj (Option.some.inj ht)).2] <;> exact h2
        all_goals simp only [hrun] at ht
        all_goals rw [← (Prod.mk.inj (Option.some.inj ht)).2]
        all_goals exact h2
    · rw [testFile, accessMask, hw] at ht
      cases hrun : OS.run st.world (.syscall (.access path { wantR := false, wantW := true, wantX := false })) with
      | mk res evs =>
        have h2 := OS.run_preserves_wf st.world (.syscall (.access path { wantR := false, wantW := true, wantX := false })) h
        rw [hrun] at h2
        cases res
        · cases ‹PosixResult› <;> simp only [hrun] at ht <;> rw [← (Prod.mk.inj (Option.some.inj ht)).2] <;> exact h2
        all_goals simp only [hrun] at ht
        all_goals rw [← (Prod.mk.inj (Option.some.inj ht)).2]
        all_goals exact h2
    · rw [testFile, accessMask, hw] at ht
      cases hrun : OS.run st.world (.syscall (.access path { wantR := false, wantW := false, wantX := true })) with
      | mk res evs =>
        have h2 := OS.run_preserves_wf st.world (.syscall (.access path { wantR := false, wantW := false, wantX := true })) h
        rw [hrun] at h2
        cases res
        · cases ‹PosixResult› <;> simp only [hrun] at ht <;> rw [← (Prod.mk.inj (Option.some.inj ht)).2] <;> exact h2
        all_goals simp only [hrun] at ht
        all_goals rw [← (Prod.mk.inj (Option.some.inj ht)).2]
        all_goals exact h2

/-- Every world an `evalTest` result can return is well-formed. -/
theorem evalTest_preserves_wf : ∀ (st : EvalState) (expr : Conditional Word),
    st.world.fs.WF → ∀ {b : Bool} {w' : World},
      evalTest st expr = some (b, w') → w'.fs.WF
  | st, .word w, h, _, _, ht => by
    cases hw : expandWord st w <;> simp [evalTest, hw] at ht <;> simp_all
  | st, .binary op lhs rhs, h, _, _, ht => by
    cases op <;> cases hl : expandWord st lhs <;> cases hr : expandWord st rhs <;>
      simp only [evalTest, hl, hr] at ht <;> (try split at ht) <;> cases ht <;> exact h
  | st, .unary op w, h, _, _, ht => by
    cases op
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_some] at ht
      exact testFile_preserves_wf h ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · cases hw : expandWord st w with
      | none => simp [evalTest, hw] at ht
      | some v =>
        simp [evalTest, hw] at ht
        rw [← ht.2]; exact h
    · simp only [evalTest, fileTestOf, Option.bind_none] at ht; cases ht
    · cases hw : expandWord st w with
      | none => simp [evalTest, hw] at ht
      | some v =>
        simp [evalTest, hw] at ht
        rw [← ht.2]; exact h
    · cases hw : expandWord st w with
      | none => simp [evalTest, hw] at ht
      | some v =>
        simp [evalTest, hw] at ht
        rw [← ht.2]; exact h
  | st, .negate arg, h, _, _, ht => by
    simp only [evalTest] at ht
    obtain ⟨v, hv, hmap⟩ := Option.map_eq_some_iff.mp ht
    rw [← (Prod.mk.inj hmap).2]
    exact evalTest_preserves_wf st arg h hv
  | st, .group arg, h, _, _, ht => evalTest_preserves_wf st arg h ht
  | st, .connect _ lhs rhs, h, _, _, ht => by
    cases hl : evalTest st lhs with
    | none => simp [evalTest, hl] at ht
    | some lv =>
      cases hr : evalTest st rhs with
      | none => simp [evalTest, hl, hr] at ht
      | some rv =>
        simp [evalTest, hl, hr] at ht
        rw [← ht.2]
        exact evalTest_preserves_wf st rhs h hr

/-- A builtin never produces an ill-formed world. -/
theorem evalBuiltin_preserves_wf {st : EvalState} {name : String} {args : List String}
    (h : st.world.fs.WF) {out : EvalOutcome}
    (hb : evalBuiltin st name args = some out) : out.state.world.fs.WF := by
  unfold evalBuiltin at hb
  split at hb <;> try split at hb <;> try split at hb
  all_goals
    first
      | (rw [← Option.some.inj hb]; exact h)
      | (by_cases hc : parseNatArg args 1 ≤ st.params.length <;> simp [hc] at hb
         <;> first | (rw [← Option.some.inj hb]; exact h) | (rw [← hb]; exact h))
      | (rw [← Option.some.inj hb]
         show (OS.run st.world
            (.syscall (.write 1 ((String.intercalate " " args) ++ "\n").toUTF8.toList))).2.snd.fs.WF
         exact OS.run_preserves_wf st.world
            (.syscall (.write 1 ((String.intercalate " " args) ++ "\n").toUTF8.toList)) h)
      | cases hb

end BashLean.Semantics
