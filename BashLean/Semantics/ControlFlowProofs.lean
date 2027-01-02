import BashLean.Semantics.ControlFlow
import BashLean.Semantics.BraceProofs
import BashLean.Semantics.StaticWordLength

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Sequencing laws -/

/-- The empty list preserves the incoming state and command status. -/
theorem evalList_nil (fuel : Nat) (state : ShellState) (prev : UInt8) :
    evalList (fuel + 2) state prev ⟨[], none⟩ = some (.normal prev, state) := by
  simp [evalList, evalListChains]

/-- A chain that runs nothing past its first pipeline keeps that
pipeline's status: with no further connectors, the rest is the
identity. -/
theorem evalAndOrRest_nil (fuel : Nat) (state : ShellState) (cur : UInt8) :
    evalAndOrRest (fuel + 1) state cur [] = some (.normal cur, state) := by
  simp [evalAndOrRest]

/-- A skipped connector leaves the status and state untouched: `&&`
after a nonzero status and `||` after a zero status both skip the
pipeline and continue with the same status. -/
theorem evalAndOrRest_skip_andThen {fuel : Nat} {state : ShellState}
    {cur : UInt8} {pipe : Pipeline} {more : List (LogicOp × Pipeline)}
    (h : cur != 0) :
    evalAndOrRest (fuel + 1) state cur ((.andThen, pipe) :: more) =
      evalAndOrRest fuel state cur more := by
  have h0 : (cur == 0) = false := by simpa using h
  simp [evalAndOrRest, h0]

theorem evalAndOrRest_skip_orElse {fuel : Nat} {state : ShellState}
    {cur : UInt8} {pipe : Pipeline} {more : List (LogicOp × Pipeline)}
    (h : cur == 0) :
    evalAndOrRest (fuel + 1) state cur ((.orElse, pipe) :: more) =
      evalAndOrRest fuel state cur more := by
  have h0 : (cur != 0) = false := by simpa using h
  simp [evalAndOrRest, h0]

/-- A taken `&&` runs the pipeline and continues with its status. -/
theorem evalAndOrRest_take_andThen {fuel : Nat} {state : ShellState}
    {st : UInt8} {state' : ShellState} {pipe : Pipeline}
    {more : List (LogicOp × Pipeline)}
    (h : evalPipeline fuel state 0 pipe = some (.normal st, state')) :
    evalAndOrRest (fuel + 1) state 0 ((.andThen, pipe) :: more) =
      evalAndOrRest fuel state' st more := by
  simp [evalAndOrRest, h, flowIsExit, flowStatus]

/-- A taken `||` runs the pipeline and continues with its status. -/
theorem evalAndOrRest_take_orElse {fuel : Nat} {state : ShellState}
    {st : UInt8} {state' : ShellState} {pipe : Pipeline}
    {more : List (LogicOp × Pipeline)}
    (h : evalPipeline fuel state 1 pipe = some (.normal st, state')) :
    evalAndOrRest (fuel + 1) state 1 ((.orElse, pipe) :: more) =
      evalAndOrRest fuel state' st more := by
  simp [evalAndOrRest, h, flowIsExit, flowStatus]

/-- The empty list keeps the world and the environment exactly, and
only reports the initial status. -/
theorem evalList_nil_world (fuel : Nat) (w : World) (env : Env) (prev : UInt8) :
    evalList (fuel + 2) (w, env) prev ⟨[], none⟩ = some (.normal prev, (w, env)) :=
  evalList_nil fuel (w, env) prev

/-- An assignment-only simple command reports `0` and leaves the
world unchanged, applying only its assignments. -/
theorem evalSimple_assign_only {fuel : Nat} {w : World} {env : Env}
    {a : Located (Assignment Word)} {env' : Env}
    (h : applyAssignment env a.value = some env') :
    evalSimple (fuel + 2) (w, env) 0 ⟨.assignment a, []⟩ = some (.normal 0, (w, env')) := by
  simp only [evalSimple, OneOrMore.toList, redirections, splitAssignmentPrefix,
    runRedirs, List.filterMap, SimplePartF.redirection?, List.foldl_nil,
    expandPrefix, h]

/-- The command words of a one-literal-word command are its
single literal. -/
theorem expandCommandWords_literal (env : Env) (s : String) (hs : s ≠ "") :
    expandCommandWords env ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩ [] = some [s] := by
  have hdf : dropEmptyFields [s] = [s] := by simp [dropEmptyFields, hs]
  simp [expandCommandWords, expandArgs, expandWordFields, staticWords?,
    expandPartsWords, expandPartsWordsAux, expandPartWords, expandPart,
    wordString?, fromUTF8?_toByteArray_toList, wordHasQuotedPart, hdf]

theorem expandCommandWords_literal_true (env : Env) :
    expandCommandWords env ⟨⟨0, 0⟩, [.literal "true".toUTF8]⟩ [] = some ["true"] :=
  expandCommandWords_literal env "true" (by simp)

theorem expandCommandWords_literal_false (env : Env) :
    expandCommandWords env ⟨⟨0, 0⟩, [.literal "false".toUTF8]⟩ [] = some ["false"] :=
  expandCommandWords_literal env "false" (by simp)

/-- `true` reports `0` in the same state. -/
theorem evalSimple_true (fuel : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 ⟨.word ⟨⟨0, 0⟩, [.literal "true".toUTF8]⟩, []⟩ =
      some (.normal 0, state) := by
  rw [evalSimple]
  simp only [OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix, expandPrefix,
    SimplePartF.redirection?, List.filterMap, List.foldl_nil]
  rw [expandCommandWords_literal_true]; simp

/-- `false` reports `1` in the same state. -/
theorem evalSimple_false (fuel : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 ⟨.word ⟨⟨0, 0⟩, [.literal "false".toUTF8]⟩, []⟩ =
      some (.normal 1, state) := by
  rw [evalSimple]
  simp only [OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix, expandPrefix,
    SimplePartF.redirection?, List.filterMap, List.foldl_nil]
  rw [expandCommandWords_literal_false]; simp

/-! ## Glob matching laws -/

/-- The empty pattern matches the empty subject. -/
theorem casePatternMatches_nil_nil :
    casePatternMatches [] ([] : List UInt8) = true := rfl

theorem casePatternMatches_nil_cons (b : UInt8) (bs : List UInt8) :
    casePatternMatches [] (b :: bs) = false := rfl

/-- A bare `*` matches every subject, including the empty one: the
matcher may stop consuming at any point. -/
theorem globMatchFuel_all {fuel : Nat} (bs : List UInt8)
    (hf : bs.length < fuel) :
    globMatchFuel fuel [.all] bs = true := by
  induction bs generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases fuel with
          | zero => rfl
          | succ fuel' =>
              show globMatchFuel (fuel' + 1) [] ([] : List UInt8) = true
              rfl
  | cons b bs ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          show globMatchFuel fuel [] (b :: bs) ||
              globMatchFuel fuel [.all] bs = true
          rw [ih (by simp at hf ⊢; omega)]
          simp

/-- A bare `*` matches every subject. -/
theorem casePatternMatches_all (bs : List UInt8) :
    casePatternMatches [.all] bs = true := by
  unfold casePatternMatches
  exact globMatchFuel_all bs (by omega)

/-- A literal-only pattern matches its own byte list. -/
theorem globMatchFuel_lits {fuel : Nat} (bs : List UInt8)
    (hf : bs.length < fuel) :
    globMatchFuel fuel (bs.map GlobTok.lit) bs = true := by
  induction bs generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp only [List.map_nil]; rfl
  | cons b bs ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          show tokMatches (.lit b) b &&
              globMatchFuel fuel (bs.map GlobTok.lit) bs = true
          rw [ih (by simp at hf ⊢; omega)]
          simp [tokMatches]

/-- A literal-only pattern matches exactly its byte list. -/
theorem casePatternMatches_lits (bs : List UInt8) :
    casePatternMatches (bs.map GlobTok.lit) bs = true := by
  unfold casePatternMatches
  exact globMatchFuel_lits bs (by omega)

/-- The status of an unknown command with no PATH entry is `127`
and the world is unchanged. -/
theorem evalSimple_unknown {fuel : Nat} {w : World} {env : Env}
    {name : String} (h : w.pathLookup env name = none) (hs : name ≠ "")
    (hn : name ≠ "true" ∧ name ≠ "false" ∧ name ≠ ":" ∧ name ≠ "exit" ∧
      name ≠ "return" ∧ name ≠ "break" ∧ name ≠ "continue") :
    evalSimple (fuel + 1) (w, env) 0
        ⟨.word ⟨⟨0, 0⟩, [.literal name.toUTF8]⟩, []⟩ =
      some (.normal 127, (w, env)) := by
  rw [evalSimple]
  simp only [OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix, expandPrefix,
    SimplePartF.redirection?, List.filterMap, List.foldl_nil]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  rw [expandCommandWords_literal env name hs]
  simp [runExternal, h, h2, h3, h4, h5, h6, h7]

/-! ## Case arm selection and status -/

section
variable {fuel : Nat} {state next : ShellState} {prev last st : UInt8}
  {subject : List UInt8} {arm : CaseArmF Command} {test : Bool}
  {ce : CaseEnd} {rest : List (CaseArmF Command × CaseEnd)}
  {final : Option (CaseArmF Command)}

/-- Skipping a prefix costs one unit of fuel per arm. Neither its
bodies nor its terminators affect the remainder. This also holds
when fuel runs out in the prefix. -/
theorem evalCaseArmsLast_skip (prefixArms : List (CaseArmF Command × CaseEnd))
    (miss : ∀ a ∈ prefixArms, caseArmMatches state.2 subject a.1.patterns = some false) :
    evalCaseArmsLast fuel state prev subject ⟨prefixArms ++ rest, final⟩ true last =
      evalCaseArmsLast (fuel - prefixArms.length) state prev subject ⟨rest, final⟩ true last := by
  induction prefixArms generalizing fuel with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨a, e⟩ := head
    cases fuel with
    | zero => simp [evalCaseArmsLast]
    | succ n =>
      have first := miss (a, e) (by simp)
      have later := ih (fuel := n) (fun b hb => miss b (List.mem_cons_of_mem _ hb))
      simpa only [evalCaseArmsLast, List.cons_append, List.length_cons,
        Nat.succ_sub_succ_eq_sub, first, ↓reduceIte] using later

/-- An unsuccessful search preserves the incoming case result, even
when the final arm omits its terminator. The bound is exact. -/
theorem evalCaseArmsLast_misses
    (miss : ∀ a ∈ rest, caseArmMatches state.2 subject a.1.patterns = some false)
    (missFinal : ∀ a ∈ final, caseArmMatches state.2 subject a.patterns = some false) :
    evalCaseArmsLast fuel state prev subject ⟨rest, final⟩ true last =
      if rest.length < fuel then some (.normal last, state) else none := by
  have skip := evalCaseArmsLast_skip (rest := []) (final := final) (last := last)
    (prev := prev) (fuel := fuel) rest miss
  rw [List.append_nil] at skip
  rw [skip]
  cases h : fuel - rest.length with
  | zero => rw [ite_eq_right (by omega)]; simp [evalCaseArmsLast]
  | succ n =>
    rw [ite_eq_left (by omega)]
    cases final with
    | none => simp [evalCaseArmsLast]
    | some a => simp [evalCaseArmsLast, missFinal a (by simp)]

/-- A selected arm passes its command status and state to the next
body. Only `;&` suppresses the next pattern test. -/
theorem evalCaseArmsLast_selected
    (hit : test = false ∨ caseArmMatches state.2 subject arm.patterns = some true)
    (run : evalList fuel state prev arm.body = some (.normal st, next)) :
    evalCaseArmsLast (fuel + 1) state prev subject ⟨(arm, ce) :: rest, final⟩ test last =
      match ce with
      | .stop => some (.normal (caseArmStatus arm.body st), next)
      | .fallThrough =>
        evalCaseArmsLast fuel next st subject ⟨rest, final⟩ false (caseArmStatus arm.body st)
      | .retest =>
        evalCaseArmsLast fuel next st subject ⟨rest, final⟩ true (caseArmStatus arm.body st) := by
  have sel : (if test then caseArmMatches state.2 subject arm.patterns else some true) =
      some true := by rcases hit with h | h <;> simp [h]
  rw [evalCaseArmsLast]
  cases ce <;> simp [sel, run, flowIsExit, flowStatus]

/-- An empty selected body contributes zero to the case result while
the next body still sees the actual previous command status. -/
theorem evalCaseArmsLast_empty_continue
    (hit : test = false ∨ caseArmMatches state.2 subject arm.patterns = some true)
    (empty : arm.body = ⟨[], none⟩) (cont : ce ≠ .stop) :
    evalCaseArmsLast (fuel + 3) state prev subject ⟨(arm, ce) :: rest, final⟩ test last =
      evalCaseArmsLast (fuel + 2) state prev subject ⟨rest, final⟩ (ce == .retest) 0 := by
  have run : evalList (fuel + 2) state prev arm.body = some (.normal prev, state) := by
    rw [empty, evalList_nil]
  rw [evalCaseArmsLast_selected hit run]
  cases ce with
  | stop => contradiction
  | _ => simp [empty, caseArmStatus] <;> rfl

/-- Reaching an unsupported test after any number of misses still
rejects the case. An earlier successful arm cannot mask this failure. -/
theorem evalCaseArmsLast_unsupported (prefixArms : List (CaseArmF Command × CaseEnd))
    (miss : ∀ a ∈ prefixArms, caseArmMatches state.2 subject a.1.patterns = some false)
    (unknown : caseArmMatches state.2 subject arm.patterns = none) :
    evalCaseArmsLast fuel state prev subject
      ⟨prefixArms ++ (arm, ce) :: rest, final⟩ true last = none := by
  rw [evalCaseArmsLast_skip prefixArms miss]
  cases fuel - prefixArms.length <;> simp [evalCaseArmsLast, unknown]

/-- Falling through into a final arm runs its body regardless of the
patterns. This includes patterns the evaluator cannot compile. -/
theorem evalCaseArmsLast_fallThrough_final {tail : CaseArmF Command}
    (hit : test = false ∨ caseArmMatches state.2 subject arm.patterns = some true)
    (run : evalList (fuel + 1) state prev arm.body = some (.normal st, next)) :
    evalCaseArmsLast (fuel + 2) state prev subject
      ⟨[(arm, .fallThrough)], some tail⟩ test last =
      (evalList fuel next st tail.body).map fun
        | (.normal rc, s) => (.normal (caseArmStatus tail.body rc), s)
        | (.exit rc, s) => (.exit rc, s) := by
  rw [evalCaseArmsLast_selected hit run]
  simp only [evalCaseArmsLast, Bool.false_eq_true, ↓reduceIte]
  cases evalList fuel next st tail.body with
  | none => rfl
  | some p => cases p with
    | mk flow s => cases flow <;> rfl

/-- If no arm matches, the case succeeds regardless of the previous
command status. -/
theorem evalCase_no_match {word : Word} {s : String}
    (expand : staticString? state.2 word = some s)
    (miss : ∀ a ∈ rest, caseArmMatches state.2 s.toUTF8.toList a.1.patterns = some false)
    (missFinal : ∀ a ∈ final, caseArmMatches state.2 s.toUTF8.toList a.patterns = some false)
    (enough : rest.length < fuel) :
    evalCase fuel state prev word ⟨rest, final⟩ = some (.normal 0, state) := by
  simp only [evalCase, expand, evalCaseArms, evalCaseArmsLast_misses miss missFinal,
    ite_eq_left enough]

/-- A selected `;;&` arm supplies the result if every subsequent test
misses. Test the suffix on the original subject with the updated
environment. The prefix and suffix can have arbitrary terminators. -/
theorem evalCase_retest_last {word : Word} {s : String}
    (prefixArms : List (CaseArmF Command × CaseEnd))
    (expand : staticString? state.2 word = some s)
    (before : ∀ a ∈ prefixArms,
      caseArmMatches state.2 s.toUTF8.toList a.1.patterns = some false)
    (hit : caseArmMatches state.2 s.toUTF8.toList arm.patterns = some true)
    (run : evalList fuel state prev arm.body = some (.normal st, next))
    (after : ∀ a ∈ rest, caseArmMatches next.2 s.toUTF8.toList a.1.patterns = some false)
    (missFinal : ∀ a ∈ final, caseArmMatches next.2 s.toUTF8.toList a.patterns = some false)
    (enough : rest.length < fuel) :
    evalCase (fuel + 1 + prefixArms.length) state prev word
      ⟨prefixArms ++ (arm, .retest) :: rest, final⟩ =
      some (.normal (caseArmStatus arm.body st), next) := by
  simp only [evalCase, expand, evalCaseArms]
  rw [evalCaseArmsLast_skip prefixArms before, Nat.add_sub_cancel,
    evalCaseArmsLast_selected (.inr hit) run]
  simp only [evalCaseArmsLast_misses after missFinal, ite_eq_left enough]

end

/-! ## Status threading laws -/

/-- An empty `for` list succeeds without running the body, whatever
the incoming status is. -/
theorem evalIterateValues_nil (fuel : Nat) (state : ShellState) (prev : UInt8)
    (varName : String) (body : CommandList) (last : UInt8) :
    evalIterateValues (fuel + 1) state prev varName [] body last = some (.normal last, state) := by
  simp [evalIterateValues]

/-- After the last iteration the loop reports that iteration's
body status, not the incoming one. -/
theorem evalIterateValues_last {fuel : Nat} {state state' : ShellState} {prev : UInt8}
    {varName : String} {body : CommandList} {v : String} {flow : ExitFlow}
    (h : evalList (fuel + 1) (state.1, Env.set state.2 varName v) prev body = some (flow, state')) :
    evalIterateValues (fuel + 2) state prev varName [v] body 0 =
      some (flow, state') := by
  cases flow with
  | normal st => simp [evalIterateValues, h, flowIsExit, flowStatus, evalIterateValues_nil]
  | exit st => simp [evalIterateValues, h, flowIsExit, flowStatus]

/-- A background separator rejects the whole list before any chain
runs, whatever the incoming status is. -/
theorem evalListChains_background (fuel : Nat) (state : ShellState) (prev : UInt8)
    {chain : AndOr} {rest : List (AndOr × Separator)} {final : Option AndOr} :
    evalListChains (fuel + 1) state prev ((chain, .background) :: rest) final = none := by
  simp [evalListChains]

/-- An even number of `!` prefixes leaves a pipeline's status
unchanged; an odd number inverts it. Here: two negations on a
zero status give zero back. -/
theorem evalPipeline_double_negate_zero {fuel : Nat} {state : ShellState}
    {first : Located Command}
    (h : evalCommand fuel state 0 first.value = some (.normal 0, state)) :
    evalPipeline (fuel + 1) state 0
        (.commands [.negate, .negate] first []) = some (.normal 0, state) := by
  simp [evalPipeline, h, flowIsExit, flowStatus]

/-- Two negations on a nonzero status give that status back. -/
theorem evalPipeline_double_negate_nonzero {fuel : Nat} {state : ShellState}
    {first : Located Command}
    (h : evalCommand fuel state 0 first.value = some (.normal 3, state)) :
    evalPipeline (fuel + 1) state 0
        (.commands [.negate, .negate] first []) = some (.normal 3, state) := by
  simp [evalPipeline, h, flowIsExit, flowStatus]

/-- Three negations invert a zero status exactly once. -/
theorem evalPipeline_triple_negate_zero {fuel : Nat} {state : ShellState}
    {first : Located Command}
    (h : evalCommand fuel state 0 first.value = some (.normal 0, state)) :
    evalPipeline (fuel + 1) state 0
        (.commands [.negate, .negate, .negate] first []) = some (.normal 1, state) := by
  simp [evalPipeline, h, flowIsExit, flowStatus]

/-- A bare `! !` prefix-only pipeline succeeds: an even number of
`!` prefixes reports `0`, whatever the incoming status is. -/
theorem evalPipeline_prefixOnly_double_negate (fuel : Nat) (state : ShellState) (prev : UInt8) :
    evalPipeline (fuel + 1) state prev (.prefixOnly ⟨.negate, [.negate]⟩) =
      some (.normal 0, state) := by
  simp [evalPipeline, OneOrMore.toList]

/-- A bare `!` prefix-only pipeline reports `1`, whatever the
incoming status is. -/
theorem evalPipeline_prefixOnly_single_negate (fuel : Nat) (state : ShellState) (prev : UInt8) :
    evalPipeline (fuel + 1) state prev (.prefixOnly ⟨.negate, []⟩) =
      some (.normal 1, state) := by
  simp [evalPipeline, OneOrMore.toList]

/-- A successful condition passes its status to the body: the body
runs with the condition's status, not the incoming one. -/
theorem evalIf_true_body_prev {fuel : Nat} {state state' : ShellState}
    {cond body : CommandList}
    (hcond : evalList fuel state 5 cond = some (.normal 0, state')) :
    evalIf (fuel + 1) state 5 ⟨⟨cond, body⟩, []⟩ none =
      evalList fuel state' 0 body := by
  simp [evalIf, hcond, flowIsExit, flowStatus]

/-- A failing condition with no `elif` passes its status to the
`else` body, not the incoming one. -/
theorem evalIf_else_body_prev {fuel : Nat} {state state' : ShellState}
    {cond body : CommandList}
    (hcond : evalList fuel state 5 cond = some (.normal 4, state')) :
    evalIf (fuel + 1) state 5 ⟨⟨cond, body⟩, []⟩ (some body) =
      evalList fuel state' 4 body := by
  simp [evalIf, hcond, flowIsExit, flowStatus]

/-- A failing condition passes its status to the next `elif`
condition, not the incoming one. -/
theorem evalIf_elif_prev {fuel : Nat} {state state' : ShellState}
    {cond : CommandList} {branch : BranchF Command}
    (hcond : evalList fuel state 5 cond = some (.normal 4, state')) :
    evalIf (fuel + 1) state 5 ⟨⟨cond, ⟨[], none⟩⟩, [branch]⟩ none =
      evalIf fuel state' 4 ⟨branch, []⟩ none := by
  simp [evalIf, hcond, flowIsExit, flowStatus]

/-- A `while` body runs with the condition's status, not the
incoming one; the next round then threads the body's status. -/
theorem evalLoopLast_body_prev {fuel : Nat} {state state' bodyState : ShellState}
    {condition body : CommandList}
    (hcond : evalList fuel state 5 condition = some (.normal 0, state'))
    (hbody : evalList fuel state' 0 body = some (.normal 2, bodyState))
    (hnext : evalLoopLast fuel bodyState 2 .whileTrue condition body 2 = some (.normal 7, bodyState)) :
    evalLoopLast (fuel + 1) state 5 .whileTrue condition body 9 = some (.normal 7, bodyState) := by
  simp [evalLoopLast, hcond, hbody, hnext, flowIsExit, flowStatus]

/-! ## `exit` ends the enclosing shell -/

/-- `exit` itself reports the `exit` flow with its status. -/
theorem evalSimple_exit {fuel : Nat} {state : ShellState} {prev : UInt8}
    {st : UInt8} (h : exitStatus prev ["3"] = some st) :
    evalSimple (fuel + 1) state prev
        ⟨.word ⟨⟨0, 0⟩, [.literal "exit".toUTF8]⟩,
          [.word ⟨⟨0, 0⟩, [.literal "3".toUTF8]⟩]⟩ =
      some (.exit st, state) := by
  rw [evalSimple]
  simp only [OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix, expandPrefix,
    SimplePartF.redirection?, List.filterMap, List.foldl_nil]
  have hwords : expandCommandWords state.2 ⟨⟨0, 0⟩, [.literal "exit".toUTF8]⟩
      [⟨⟨0, 0⟩, [.literal "3".toUTF8]⟩] = some ["exit", "3"] := by
    have hdf1 : dropEmptyFields ["exit"] = ["exit"] := by simp [dropEmptyFields]
    have hdf2 : dropEmptyFields ["3"] = ["3"] := by simp [dropEmptyFields]
    simp [expandCommandWords, expandArgs, expandWordFields, staticWords?,
      expandPartsWords, expandPartsWordsAux, expandPartWords, expandPart,
      wordString?, fromUTF8?_toByteArray_toList, wordHasQuotedPart, hdf1, hdf2]
  rw [hwords]
  simp [h]

/-- Once a chain ends in `exit`, the following chains do not run:
the `exit` flow propagates through `evalListChains` unchanged. -/
theorem evalListChains_exit {fuel : Nat} {state : ShellState} {prev : UInt8}
    {st : UInt8} {chain : AndOr} {sep : Separator}
    {rest : List (AndOr × Separator)} {final : Option AndOr}
    (hsep : sep ≠ .background)
    (h : evalAndOr fuel state prev chain = some (.exit st, state)) :
    evalListChains (fuel + 1) state prev ((chain, sep) :: rest) final =
      some (.exit st, state) := by
  cases sep with
  | background => exact absurd rfl hsep
  | semicolon => simp only [evalListChains, h, flowIsExit, flowStatus, ite_true]
  | newline => simp only [evalListChains, h, flowIsExit, flowStatus, ite_true]

/-! ## Field cardinality -/

/-- A word whose word-list expansion is one empty string yields no
field when unquoted and one empty field when quoted. -/
theorem expandWordFields_single_empty (env : Env) (w : Word)
    (h : staticWords? env w = some [[]]) :
    expandWordFields env w =
      if wordHasQuotedPart w then some [""] else some [] := by
  have hf : List.filterMap wordString? [[]] = [""] := by
    have h0 : wordString? [] = some "" := rfl
    simp only [List.filterMap_cons, List.filterMap_nil, h0]
  simp only [expandWordFields, h, hf, dropEmptyFields, List.filter_cons,
    List.filter_nil, Bool.and_self]
  cases hq : wordHasQuotedPart w <;> simp [hq]

/-- A word whose word-list expansion is one nonempty string yields
that one field, quoted or not. -/
theorem expandWordFields_single_nonempty (env : Env) (w : Word)
    {bs : List UInt8} {s : String}
    (h : staticWords? env w = some [bs]) (hs : wordString? bs = some s)
    (hne : s ≠ "") :
    expandWordFields env w = some [s] := by
  simp only [expandWordFields, h, List.filterMap_cons, List.filterMap_nil, hs,
    dropEmptyFields, List.filter_cons, List.filter_nil, Bool.and_self]
  split <;> simp [hne]



/-- The byte list of a rebuilt byte array is the original list. -/
theorem toByteArray_data_toList (bs : List UInt8) :
    (List.toByteArray bs).data.toList = bs := by
  have h : ∀ (bs : List UInt8) (r : ByteArray),
      (List.toByteArray.loop bs r).data.toList = r.data.toList ++ bs := by
    intro bs r
    fun_induction List.toByteArray.loop bs r with
    | case1 => simp [List.toByteArray.loop]
    | case2 =>
      rename_i b bs r ih
      have h2 : (List.toByteArray.loop bs (r.push b)).data.toList =
          (r.push b).data.toList ++ bs := ih
      simp only [ByteArray.push] at h2 ⊢
      rw [h2]
      simp
  simpa using h bs ByteArray.empty

/-- The byte list of `List.toByteArray bs` is `bs`. -/
theorem toByteArray_list (bs : List UInt8) : (List.toByteArray bs).data.toList = bs :=
  toByteArray_data_toList bs

/-- When a byte string decodes to the single-character string `"a"`,
its byte list is exactly `[97]`. -/
theorem byteList_single_a (bs : List UInt8)
    (h : String.fromUTF8? (List.toByteArray bs) = some "a") : bs = [97] := by
  have hvalid : (List.toByteArray bs).IsValidUTF8 := by
    unfold String.fromUTF8? at h
    split at h
    · assumption
    · simp at h
  have hstr : String.fromUTF8 (List.toByteArray bs) hvalid = "a" := by
    unfold String.fromUTF8? at h
    split at h
    · exact Option.some.inj h
    · exact Option.some.inj h
  have hsome : (List.toByteArray bs).utf8Decode?.isSome = true := by
    obtain ⟨m, hm⟩ := hvalid
    rw [hm, List.utf8Decode?_utf8Encode]
    rfl
  have hto : (String.fromUTF8 (List.toByteArray bs) hvalid).toList = ['a'] := by
    rw [hstr]; rfl
  have hdec : (List.toByteArray bs).utf8Decode? = some (['a']).toArray := by
    cases hval : (List.toByteArray bs).utf8Decode? with
    | none => simp [hval] at hsome
    | some arr =>
      unfold String.fromUTF8 String.toList String.Internal.toArray at hto
      simp only [hval, Option.get_some] at hto
      have harr : arr = (['a']).toArray := by
        have h1 : arr.toList = ['a'] := hto
        have h2 : arr.toList = (['a']).toArray.toList := by rw [h1]
        exact Array.toList_inj.mp h2
      rw [harr]
  obtain ⟨m, hm⟩ := hvalid
  rw [hm] at hdec
  rw [List.utf8Decode?_utf8Encode] at hdec
  have hm_eq : m = ['a'] := by
    have h1 : m.toArray = (['a']).toArray := Option.some.inj hdec
    have h2 : m = (['a']).toArray.toList := by rw [← h1]
    rwa [show (['a']).toArray.toList = ['a'] from rfl] at h2
  subst hm_eq
  have h1 : (['a']).utf8Encode.data.toList = [97] := by
    unfold List.utf8Encode
    simp [List.flatMap, String.utf8EncodeChar]
  have h2 : (List.toByteArray bs).data.toList = [97] := by
    rw [hm]; exact h1
  have h3 : (List.toByteArray bs).data.toList = bs :=
    toByteArray_data_toList bs
  rw [h3] at h2
  exact h2

/-- A byte string that decodes to the empty string is empty. -/
theorem byteList_empty_of_decode_empty (bs : List UInt8)
    (h : String.fromUTF8? (List.toByteArray bs) = some "") : bs = [] := by
  have hvalid : (List.toByteArray bs).IsValidUTF8 := by
    unfold String.fromUTF8? at h
    split at h
    · assumption
    · simp at h
  have hstr : String.fromUTF8 (List.toByteArray bs) hvalid = "" := by
    unfold String.fromUTF8? at h
    split at h
    · exact Option.some.inj h
    · exact Option.some.inj h
  have hsome : (List.toByteArray bs).utf8Decode?.isSome = true := by
    obtain ⟨m, hm⟩ := hvalid
    rw [hm, List.utf8Decode?_utf8Encode]
    rfl
  have hto : (String.fromUTF8 (List.toByteArray bs) hvalid).toList = [] := by
    rw [hstr]; rfl
  have hdec : (List.toByteArray bs).utf8Decode? = some ([] : List Char).toArray := by
    cases hval : (List.toByteArray bs).utf8Decode? with
    | none => simp [hval] at hsome
    | some arr =>
      unfold String.fromUTF8 String.toList String.Internal.toArray at hto
      simp only [hval, Option.get_some] at hto
      have harr : arr = ([] : List Char).toArray := by
        have h1 : arr.toList = [] := hto
        have h2 : arr.toList = ([] : List Char).toArray.toList := by rw [h1]
        exact Array.toList_inj.mp h2
      rw [harr]
  obtain ⟨m, hm⟩ := hvalid
  rw [hm] at hdec
  rw [List.utf8Decode?_utf8Encode] at hdec
  have hm_eq : m = [] := by
    have h1 : m.toArray = ([] : List Char).toArray := Option.some.inj hdec
    have h2 : m = ([] : List Char).toArray.toList := by rw [← h1]
    rwa [show ([] : List Char).toArray.toList = [] from rfl] at h2
  subst hm_eq
  have h1 : (List.toByteArray bs).data.toList = [] := by
    rw [hm]
    rfl
  rw [toByteArray_data_toList] at h1
  exact h1

/-- An unquoted word whose expansion is empty yields no field. -/
theorem expandArgs_unquoted_empty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "") (hq : wordHasQuotedPart w = false)
    (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some [] := by
  have hwords : staticWords? env w = some [[]] := by
    unfold staticString? staticWord? at h
    cases hsw : staticWords? env w with
    | none => simp [hsw] at h
    | some results =>
      cases results with
      | nil => simp [hsw] at h
      | cons bs rest =>
        cases rest with
        | nil =>
          have hutf : String.fromUTF8? (List.toByteArray bs) = some "" := by
            rw [hsw] at h
            simpa using h
          simp [byteList_empty_of_decode_empty bs hutf, hsw]
        | cons _ _ => simp [hsw] at h
  have hfields : expandWordFields env w = some [] := by
    simp only [expandWordFields_single_empty env w hwords, hq]
    rfl
  simp only [expandArgs, hfields, hrest, List.nil_append]

/-- A quoted word whose expansion is empty yields one empty field. -/
theorem expandArgs_quoted_empty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "") (hq : wordHasQuotedPart w = true)
    (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some [""] := by
  have hwords : staticWords? env w = some [[]] := by
    unfold staticString? staticWord? at h
    cases hsw : staticWords? env w with
    | none => simp [hsw] at h
    | some results =>
      cases results with
      | nil => simp [hsw] at h
      | cons bs rest =>
        cases rest with
        | nil =>
          have hutf : String.fromUTF8? (List.toByteArray bs) = some "" := by
            rw [hsw] at h
            simpa using h
          simp [byteList_empty_of_decode_empty bs hutf, hsw]
        | cons _ _ => simp [hsw] at h
  have hfields : expandWordFields env w = some [""] := by
    simp only [expandWordFields_single_empty env w hwords, hq]
    rfl
  simp only [expandArgs, hfields, hrest, List.cons_append, List.nil_append]

/-- A nonempty word yields one field with its expansion. -/
theorem expandArgs_nonempty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "a") (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some ["a"] := by
  have hwords : staticWords? env w = some ["a".toUTF8.toList] := by
    unfold staticString? staticWord? at h
    cases hsw : staticWords? env w with
    | none => simp [hsw] at h
    | some results =>
      cases results with
      | nil => simp [hsw] at h
      | cons bs rest =>
        cases rest with
        | nil =>
          have hutf : String.fromUTF8? (List.toByteArray bs) = some "a" := by
            rw [hsw] at h
            simpa using h
          have hbs : bs = "a".toUTF8.toList := by
            have h97 : bs = [97] := byteList_single_a bs hutf
            have ha : "a".toUTF8.toList = [97] := by
              rw [byteArray_toList_eq_data_toList]
              rfl
            rw [h97, ha]
          simp [hbs, hsw]
        | cons _ _ => simp [hsw] at h
  have hfields : expandWordFields env w = some ["a"] :=
    expandWordFields_single_nonempty env w hwords
      (by unfold wordString?; exact fromUTF8?_toList_toByteArray "a") (by simp)
  simp only [expandArgs, hfields, hrest, List.cons_append, List.nil_append]

/-- A word whose word-list expansion is two nonempty strings yields
both fields, in source order. -/
theorem expandWordFields_two_nonempty (env : Env) (w : Word)
    {bs₁ bs₂ : List UInt8} {s₁ s₂ : String}
    (h : staticWords? env w = some [bs₁, bs₂])
    (h₁ : wordString? bs₁ = some s₁) (h₂ : wordString? bs₂ = some s₂)
    (hne₁ : s₁ ≠ "") (hne₂ : s₂ ≠ "") :
    expandWordFields env w = some [s₁, s₂] := by
  simp only [expandWordFields, h, List.filterMap_cons, List.filterMap_nil,
    h₁, h₂, dropEmptyFields, List.filter_cons, List.filter_nil]
  split <;> simp [hne₁, hne₂]

/-- A word whose word-list expansion is two empty strings, wholly
unquoted, yields no fields. -/
theorem expandWordFields_two_empty_unquoted (env : Env) (w : Word)
    (h : staticWords? env w = some [[], []])
    (hq : wordHasQuotedPart w = false) :
    expandWordFields env w = some [] := by
  have hf : List.filterMap wordString? [[], []] = ["", ""] := by
    have h0 : wordString? [] = some "" := rfl
    simp only [List.filterMap_cons, List.filterMap_nil, h0]
  simp [expandWordFields, h, hf, hq, dropEmptyFields]

/-- A quoted word whose word-list expansion is two empty strings
yields two empty fields. -/
theorem expandWordFields_two_empty_quoted (env : Env) (w : Word)
    (h : staticWords? env w = some [[], []])
    (hq : wordHasQuotedPart w = true) :
    expandWordFields env w = some ["", ""] := by
  have hf : List.filterMap wordString? [[], []] = ["", ""] := by
    have h0 : wordString? [] = some "" := rfl
    simp only [List.filterMap_cons, List.filterMap_nil, h0]
  simp [expandWordFields, h, hf, hq]

/-- `expandArgs` concatenates the fields of each word in source
order: a two-field word followed by a one-field word yields the
three fields in that order. -/
theorem expandArgs_order (env : Env) {w₁ w₂ : Word}
    {f₁ : List String} {f₂ : List String}
    (h₁ : expandWordFields env w₁ = some f₁)
    (h₂ : expandWordFields env w₂ = some f₂) :
    expandArgs env [w₁, w₂] = some (f₁ ++ f₂) := by
  simp [expandArgs, h₁, h₂]

/-- A `for` list whose words expand to no fields runs no iteration:
the loop reports `0` and leaves the state untouched. -/
theorem evalIterate_explicit_none {fuel : Nat} {state : ShellState}
    {prev : UInt8} {name : ByteArray} {words : List Word} {body : CommandList}
    (hname : String.fromUTF8? name = some "i") (hwords : expandArgs state.2 words = some []) :
    evalIterate (fuel + 1) state prev .forEach name (.explicitWords words) body =
      some (.normal 0, state) := by
  simp [evalIterate, hname, assignNameOk, isVarName, hwords, evalIterateValues]

end BashLean.Semantics
