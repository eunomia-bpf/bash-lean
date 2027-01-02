import BashLean.Semantics.ControlFlow
import BashLean.Semantics.BraceProofs

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Sequencing laws -/

/-- The empty list preserves the incoming state and command status. -/
theorem evalList_nil (fuel : Nat) (depth : Nat) (state : ShellState) (prev : UInt8) :
    evalList (fuel + 2) state prev depth ⟨[], none⟩ = some (.normal prev, state) := by
  simp [evalList, evalListChains]

/-- A chain that runs nothing past its first pipeline keeps that
pipeline's status: with no further connectors, the rest is the
identity. -/
theorem evalAndOrRest_nil (fuel : Nat) (depth : Nat) (state : ShellState) (cur : UInt8) :
    evalAndOrRest (fuel + 1) state cur depth [] = some (.normal cur, state) := by
  simp [evalAndOrRest]

/-- A skipped connector leaves the status and state untouched: `&&`
after a nonzero status and `||` after a zero status both skip the
pipeline and continue with the same status. -/
theorem evalAndOrRest_skip_andThen {fuel : Nat} {depth : Nat} {state : ShellState}
    {cur : UInt8} {pipe : Pipeline} {more : List (LogicOp × Pipeline)}
    (h : cur != 0) :
    evalAndOrRest (fuel + 1) state cur depth ((.andThen, pipe) :: more) =
      evalAndOrRest fuel state cur depth more := by
  have h0 : (cur == 0) = false := by simpa using h
  simp [evalAndOrRest, h0]

theorem evalAndOrRest_skip_orElse {fuel : Nat} {depth : Nat} {state : ShellState}
    {cur : UInt8} {pipe : Pipeline} {more : List (LogicOp × Pipeline)}
    (h : cur == 0) :
    evalAndOrRest (fuel + 1) state cur depth ((.orElse, pipe) :: more) =
      evalAndOrRest fuel state cur depth more := by
  have h0 : (cur != 0) = false := by simpa using h
  simp [evalAndOrRest, h0]

/-- A taken `&&` runs the pipeline and continues with its status. -/
theorem evalAndOrRest_take_andThen {fuel : Nat} {depth : Nat} {state : ShellState}
    {st : UInt8} {state' : ShellState} {pipe : Pipeline}
    {more : List (LogicOp × Pipeline)}
    (h : evalPipeline fuel state 0 depth pipe = some (.normal st, state')) :
    evalAndOrRest (fuel + 1) state 0 depth ((.andThen, pipe) :: more) =
      evalAndOrRest fuel state' st depth more := by
  simp [evalAndOrRest, h, flowIsExit, flowIsJump, flowStatus]

/-- A taken `||` runs the pipeline and continues with its status. -/
theorem evalAndOrRest_take_orElse {fuel : Nat} {depth : Nat} {state : ShellState}
    {st : UInt8} {state' : ShellState} {pipe : Pipeline}
    {more : List (LogicOp × Pipeline)}
    (h : evalPipeline fuel state 1 depth pipe = some (.normal st, state')) :
    evalAndOrRest (fuel + 1) state 1 depth ((.orElse, pipe) :: more) =
      evalAndOrRest fuel state' st depth more := by
  simp [evalAndOrRest, h, flowIsExit, flowIsJump, flowStatus]

/-- The empty list keeps the world and the environment exactly, and
only reports the initial status. -/
theorem evalList_nil_world (fuel : Nat) (depth : Nat) (w : World) (env : Env) (prev : UInt8) :
    evalList (fuel + 2) (w, env) prev depth ⟨[], none⟩ = some (.normal prev, (w, env)) :=
  evalList_nil fuel depth (w, env) prev

/-- An assignment-only simple command reports `0` and leaves the
world unchanged, applying only its assignments. -/
theorem evalSimple_assign_only {fuel : Nat} {depth : Nat} {w : World} {env : Env}
    {a : Located (Assignment Word)} {env' : Env}
    (h : applyAssignment env a.value = some env') :
    evalSimple (fuel + 2) (w, env) 0 depth ⟨.assignment a, []⟩ = some (.normal 0, (w, env')) := by
  simp only [evalSimple, OneOrMore.toList, redirections, splitAssignmentPrefix,
    runRedirs, List.filterMap, SimplePartF.redirection?, List.foldl_nil,
    expandPrefix, h, restoreShellWorld_self]

/-- `true` reports `0` in the same state. -/
theorem evalSimple_true (fuel : Nat) (depth : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 depth ⟨.word ⟨⟨0, 0⟩, [.literal "true".toUTF8]⟩, []⟩ =
      some (.normal 0, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs,
    fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, restoreShellWorld_self]

/-- `false` reports `1` in the same state. -/
theorem evalSimple_false (fuel : Nat) (depth : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 depth ⟨.word ⟨⟨0, 0⟩, [.literal "false".toUTF8]⟩, []⟩ =
      some (.normal 1, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs,
    fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, restoreShellWorld_self]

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
theorem evalSimple_unknown {fuel : Nat} {depth : Nat} {w : World} {env : Env}
    {name : String} (h : w.pathLookup env name = none)
    (hn : name ≠ "true" ∧ name ≠ "false" ∧ name ≠ ":" ∧ name ≠ "exit" ∧
      name ≠ "return" ∧ name ≠ "break" ∧ name ≠ "continue") :
    evalSimple (fuel + 1) (w, env) 0 depth
        ⟨.word ⟨⟨0, 0⟩, [.literal name.toUTF8]⟩, []⟩ =
      some (.normal 127, (w, env)) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs,
    runExternal, h, fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, fromUTF8?_toUTF8, restoreShellWorld_self]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  simp [h1, h2, h3, h4, h5, h6, h7]

/-! ## Case arm selection and status -/

section
variable {fuel : Nat} {depth : Nat} {state next : ShellState} {prev last st : UInt8}
  {subject : List UInt8} {arm : CaseArmF Command} {test : Bool}
  {ce : CaseEnd} {rest : List (CaseArmF Command × CaseEnd)}
  {final : Option (CaseArmF Command)}

/-- Skipping a prefix costs one unit of fuel per arm. Neither its
bodies nor its terminators affect the remainder. This also holds
when fuel runs out in the prefix. -/
theorem evalCaseArmsLast_skip (prefixArms : List (CaseArmF Command × CaseEnd))
    (miss : ∀ a ∈ prefixArms, caseArmMatches state.2 subject a.1.patterns = some false) :
    evalCaseArmsLast fuel state prev depth subject ⟨prefixArms ++ rest, final⟩ true last =
      evalCaseArmsLast (fuel - prefixArms.length) state prev depth subject ⟨rest, final⟩ true last := by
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
    evalCaseArmsLast fuel state prev depth subject ⟨rest, final⟩ true last =
      if rest.length < fuel then some (.normal last, state) else none := by
  have skip := evalCaseArmsLast_skip (rest := []) (final := final) (last := last)
    (prev := prev) (fuel := fuel) (depth := depth) rest miss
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
    (run : evalList fuel state prev depth arm.body = some (.normal st, next)) :
    evalCaseArmsLast (fuel + 1) state prev depth subject ⟨(arm, ce) :: rest, final⟩ test last =
      match ce with
      | .stop => some (.normal (caseArmStatus arm.body st), next)
      | .fallThrough =>
        evalCaseArmsLast fuel next st depth subject ⟨rest, final⟩ false (caseArmStatus arm.body st)
      | .retest =>
        evalCaseArmsLast fuel next st depth subject ⟨rest, final⟩ true (caseArmStatus arm.body st) := by
  have sel : (if test then caseArmMatches state.2 subject arm.patterns else some true) =
      some true := by rcases hit with h | h <;> simp [h]
  rw [evalCaseArmsLast]
  cases ce <;> simp [sel, run, flowIsExit, flowIsJump, flowStatus]

/-- An empty selected body contributes zero to the case result while
the next body still sees the actual previous command status. -/
theorem evalCaseArmsLast_empty_continue
    (hit : test = false ∨ caseArmMatches state.2 subject arm.patterns = some true)
    (empty : arm.body = ⟨[], none⟩) (cont : ce ≠ .stop) :
    evalCaseArmsLast (fuel + 3) state prev depth subject ⟨(arm, ce) :: rest, final⟩ test last =
      evalCaseArmsLast (fuel + 2) state prev depth subject ⟨rest, final⟩ (ce == .retest) 0 := by
  have run : evalList (fuel + 2) state prev depth arm.body = some (.normal prev, state) := by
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
    evalCaseArmsLast fuel state prev depth subject
      ⟨prefixArms ++ (arm, ce) :: rest, final⟩ true last = none := by
  rw [evalCaseArmsLast_skip prefixArms miss]
  cases fuel - prefixArms.length <;> simp [evalCaseArmsLast, unknown]

/-- Falling through into a final arm runs its body regardless of the
patterns. This includes patterns the evaluator cannot compile. -/
theorem evalCaseArmsLast_fallThrough_final {tail : CaseArmF Command}
    (hit : test = false ∨ caseArmMatches state.2 subject arm.patterns = some true)
    (run : evalList (fuel + 1) state prev depth arm.body = some (.normal st, next)) :
    evalCaseArmsLast (fuel + 2) state prev depth subject
      ⟨[(arm, .fallThrough)], some tail⟩ test last =
      (evalList fuel next st depth tail.body).map fun
        | (.normal rc, s) => (.normal (caseArmStatus tail.body rc), s)
        | (.exit rc, s) => (.exit rc, s)
        | (.jump kind rc, s) => (.jump kind rc, s) := by
  rw [evalCaseArmsLast_selected hit run]
  simp only [evalCaseArmsLast, Bool.false_eq_true, ↓reduceIte]
  cases evalList fuel next st depth tail.body with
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
    evalCase fuel state prev depth word ⟨rest, final⟩ = some (.normal 0, state) := by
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
    (run : evalList fuel state prev depth arm.body = some (.normal st, next))
    (after : ∀ a ∈ rest, caseArmMatches next.2 s.toUTF8.toList a.1.patterns = some false)
    (missFinal : ∀ a ∈ final, caseArmMatches next.2 s.toUTF8.toList a.patterns = some false)
    (enough : rest.length < fuel) :
    evalCase (fuel + 1 + prefixArms.length) state prev depth word
      ⟨prefixArms ++ (arm, .retest) :: rest, final⟩ =
      some (.normal (caseArmStatus arm.body st), next) := by
  simp only [evalCase, expand, evalCaseArms]
  rw [evalCaseArmsLast_skip prefixArms before, Nat.add_sub_cancel,
    evalCaseArmsLast_selected (.inr hit) run]
  simp only [evalCaseArmsLast_misses after missFinal, ite_eq_left enough]

end

/-! ## Status threading laws -/

/-- An omitted `in` iterates over the positional parameters, which
the environment model does not carry, so the loop rejects instead
of reporting success with the body unrun. -/
theorem evalIterate_positional (fuel : Nat) (depth : Nat) (state : ShellState) (prev : UInt8)
    (name : ByteArray) (body : CommandList) :
    evalIterate fuel state prev depth .forEach name .positional body = none := by
  cases hname : String.fromUTF8? name <;> simp [evalIterate, hname]

/-- An empty `for` list succeeds without running the body, whatever
the incoming status is. -/
theorem evalIterateValues_nil (fuel : Nat) (depth : Nat) (state : ShellState) (prev : UInt8)
    (varName : String) (body : CommandList) (last : UInt8) :
    evalIterateValues (fuel + 1) state prev depth varName [] body last = some (.normal last, state) := by
  simp [evalIterateValues]

/-- After the last iteration the loop reports that iteration's
body status, not the incoming one. A loop jump is converted by the
loop instead of passing through verbatim. -/
theorem evalIterateValues_last {fuel : Nat} {depth : Nat} {state state' : ShellState} {prev : UInt8}
    {varName : String} {body : CommandList} {v : String} {st : UInt8}
    (h : evalList (fuel + 1) (state.1, Env.set state.2 varName v) prev depth body = some (.normal st, state')) :
    evalIterateValues (fuel + 2) state prev depth varName [v] body 0 =
      some (.normal st, state') := by
  simp [evalIterateValues, h, flowIsExit, flowIsJump, flowStatus, evalIterateValues_nil]

/-- A `break 1` in the last iteration ends the loop with status `0`. -/
theorem evalIterateValues_break1 {fuel : Nat} {depth : Nat} {state state' : ShellState} {prev : UInt8}
    {varName : String} {body : CommandList} {v : String} {st : UInt8}
    (h : evalList (fuel + 1) (state.1, Env.set state.2 varName v) prev depth body =
      some (.jump (.break 1) st, state')) :
    evalIterateValues (fuel + 2) state prev depth varName [v] body 0 =
      some (.normal 0, state') := by
  simp [evalIterateValues, h, flowIsExit, flowIsJump, flowStatus]

/-- A `break 0` in the last iteration ends the loop with status `1`. -/
theorem evalIterateValues_break0 {fuel : Nat} {depth : Nat} {state state' : ShellState} {prev : UInt8}
    {varName : String} {body : CommandList} {v : String} {st : UInt8}
    (h : evalList (fuel + 1) (state.1, Env.set state.2 varName v) prev depth body =
      some (.jump (.break 0) st, state')) (hdepth : depth = 1) :
    evalIterateValues (fuel + 2) state prev depth varName [v] body 0 =
      some (.normal 1, state') := by
  rw [hdepth] at h ⊢
  simp [evalIterateValues, h, flowIsExit, flowIsJump, flowStatus]

/-- A `break` above level 1 in the last iteration rethrows with the
count decremented. -/
theorem evalIterateValues_break_above {fuel : Nat} {depth : Nat} {state state' : ShellState} {prev : UInt8}
    {varName : String} {body : CommandList} {v : String} {st : UInt8} {n : Nat}
    (h : evalList (fuel + 1) (state.1, Env.set state.2 varName v) prev depth body =
      some (.jump (.break (n + 2)) st, state')) (hdepth : 2 ≤ depth) :
    evalIterateValues (fuel + 2) state prev depth varName [v] body 0 =
      some (.jump (.break (n + 1)) 0, state') := by
  have hne : depth ≠ 1 := by omega
  simp [evalIterateValues, h, flowIsExit, flowIsJump, flowStatus, hne]

/-- A background separator rejects the whole list before any chain
runs, whatever the incoming status is. -/
theorem evalListChains_background (fuel : Nat) (depth : Nat) (state : ShellState) (prev : UInt8)
    {chain : AndOr} {rest : List (AndOr × Separator)} {final : Option AndOr} :
    evalListChains (fuel + 1) state prev depth ((chain, .background) :: rest) final = none := by
  simp [evalListChains]

/-- An even number of `!` prefixes leaves a pipeline's status
unchanged; an odd number inverts it. Here: two negations on a
zero status give zero back. -/
theorem evalPipeline_double_negate_zero {fuel : Nat} {depth : Nat} {state : ShellState}
    {first : Located Command}
    (h : evalCommand fuel state 0 depth first.value = some (.normal 0, state)) :
    evalPipeline (fuel + 1) state 0 depth
        (.commands [.negate, .negate] first []) = some (.normal 0, state) := by
  simp [evalPipeline, h, flowIsExit, flowIsJump, flowStatus]

/-- Two negations on a nonzero status give that status back. -/
theorem evalPipeline_double_negate_nonzero {fuel : Nat} {depth : Nat} {state : ShellState}
    {first : Located Command}
    (h : evalCommand fuel state 0 depth first.value = some (.normal 3, state)) :
    evalPipeline (fuel + 1) state 0 depth
        (.commands [.negate, .negate] first []) = some (.normal 3, state) := by
  simp [evalPipeline, h, flowIsExit, flowIsJump, flowStatus]

/-- Three negations invert a zero status exactly once. -/
theorem evalPipeline_triple_negate_zero {fuel : Nat} {depth : Nat} {state : ShellState}
    {first : Located Command}
    (h : evalCommand fuel state 0 depth first.value = some (.normal 0, state)) :
    evalPipeline (fuel + 1) state 0 depth
        (.commands [.negate, .negate, .negate] first []) = some (.normal 1, state) := by
  simp [evalPipeline, h, flowIsExit, flowIsJump, flowStatus]

/-- A bare `! !` prefix-only pipeline succeeds: an even number of
`!` prefixes reports `0`, whatever the incoming status is. -/
theorem evalPipeline_prefixOnly_double_negate (fuel : Nat) (depth : Nat) (state : ShellState) (prev : UInt8) :
    evalPipeline (fuel + 1) state prev depth (.prefixOnly ⟨.negate, [.negate]⟩) =
      some (.normal 0, state) := by
  simp [evalPipeline, OneOrMore.toList]

/-- A bare `!` prefix-only pipeline reports `1`, whatever the
incoming status is. -/
theorem evalPipeline_prefixOnly_single_negate (fuel : Nat) (depth : Nat) (state : ShellState) (prev : UInt8) :
    evalPipeline (fuel + 1) state prev depth (.prefixOnly ⟨.negate, []⟩) =
      some (.normal 1, state) := by
  simp [evalPipeline, OneOrMore.toList]

/-- A successful condition passes its status to the body: the body
runs with the condition's status, not the incoming one. -/
theorem evalIf_true_body_prev {fuel : Nat} {depth : Nat} {state state' : ShellState}
    {cond body : CommandList}
    (hcond : evalList fuel state 5 depth cond = some (.normal 0, state')) :
    evalIf (fuel + 1) state 5 depth ⟨⟨cond, body⟩, []⟩ none =
      evalList fuel state' 0 depth body := by
  simp [evalIf, hcond, flowIsExit, flowIsJump, flowStatus]

/-- A failing condition with no `elif` passes its status to the
`else` body, not the incoming one. -/
theorem evalIf_else_body_prev {fuel : Nat} {depth : Nat} {state state' : ShellState}
    {cond body : CommandList}
    (hcond : evalList fuel state 5 depth cond = some (.normal 4, state')) :
    evalIf (fuel + 1) state 5 depth ⟨⟨cond, body⟩, []⟩ (some body) =
      evalList fuel state' 4 depth body := by
  simp [evalIf, hcond, flowIsExit, flowIsJump, flowStatus]

/-- A failing condition passes its status to the next `elif`
condition, not the incoming one. -/
theorem evalIf_elif_prev {fuel : Nat} {depth : Nat} {state state' : ShellState}
    {cond : CommandList} {branch : BranchF Command}
    (hcond : evalList fuel state 5 depth cond = some (.normal 4, state')) :
    evalIf (fuel + 1) state 5 depth ⟨⟨cond, ⟨[], none⟩⟩, [branch]⟩ none =
      evalIf fuel state' 4 depth ⟨branch, []⟩ none := by
  simp [evalIf, hcond, flowIsExit, flowIsJump, flowStatus]

/-- A `while` body runs with the condition's status, not the
incoming one; the next round then threads the body's status. -/
theorem evalLoopLast_body_prev {fuel : Nat} {depth : Nat} {state state' bodyState : ShellState}
    {condition body : CommandList}
    (hcond : evalList fuel state 5 depth condition = some (.normal 0, state'))
    (hbody : evalList fuel state' 0 depth body = some (.normal 2, bodyState))
    (hnext : evalLoopLast fuel bodyState 2 depth .whileTrue condition body 2 = some (.normal 7, bodyState)) :
    evalLoopLast (fuel + 1) state 5 depth .whileTrue condition body 9 = some (.normal 7, bodyState) := by
  simp [evalLoopLast, hcond, hbody, hnext, flowIsExit, flowIsJump, flowStatus]

/-! ## `exit` ends the enclosing shell -/

/-- `exit` itself reports the `exit` flow with its status. -/
theorem evalSimple_exit {fuel : Nat} {depth : Nat} {state : ShellState} {prev : UInt8}
    {st : UInt8} (h : exitStatus prev ["3"] = some st) :
    evalSimple (fuel + 1) state prev depth
        ⟨.word ⟨⟨0, 0⟩, [.literal "exit".toUTF8]⟩,
          [.word ⟨⟨0, 0⟩, [.literal "3".toUTF8]⟩]⟩ =
      some (.exit st, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs,
    splitAssignmentPrefix, expandPrefix, staticString?, staticWord?, staticWords?,
    expandPartsWords, expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,     expandParts, expandPart, expandArgs, h,
    fromUTF8?_toByteArray_toList,
    SimplePartF.redirection?, List.filterMap, restoreShellWorld_self]

/-- Once a chain ends in `exit`, the following chains do not run:
the `exit` flow propagates through `evalListChains` unchanged. -/
theorem evalListChains_exit {fuel : Nat} {depth : Nat} {state : ShellState} {prev : UInt8}
    {st : UInt8} {chain : AndOr} {sep : Separator}
    {rest : List (AndOr × Separator)} {final : Option AndOr}
    (hsep : sep ≠ .background)
    (h : evalAndOr fuel state prev depth chain = some (.exit st, state)) :
    evalListChains (fuel + 1) state prev depth ((chain, sep) :: rest) final =
      some (.exit st, state) := by
  cases sep with
  | background => exact absurd rfl hsep
  | semicolon => simp [evalListChains, h, flowIsExit, flowIsJump, flowStatus]
  | newline => simp [evalListChains, h, flowIsExit, flowIsJump, flowStatus]

/-! ## Field cardinality -/

/-- An unquoted word whose expansion is empty yields no field. -/
theorem expandArgs_unquoted_empty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "") (hq : wordHasQuotedPart w = false)
    (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some [] := by
  simp [expandArgs, h, hq, hrest]

/-- A quoted word whose expansion is empty yields one empty field. -/
theorem expandArgs_quoted_empty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "") (hq : wordHasQuotedPart w = true)
    (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some [""] := by
  simp [expandArgs, h, hq, hrest]

/-- A nonempty word yields one field with its expansion. -/
theorem expandArgs_nonempty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "a") (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some ["a"] := by
  simp [expandArgs, h, hrest]

/-! ## Arithmetic commands and the reached environment -/

/-- An arithmetic error reports status `1`, keeps the environment
reached at the failure, and leaves the OS world unchanged: the
`(( ... ))` command performs no syscall, so only the assignment
effects completed before the error survive. -/
theorem evalArithCommand_err {w : World} {env env' : Env} {word : Word} {src : String}
    (hs : staticString? env word = some src)
    (he : evalArithText env src = .err env') :
    evalArithCommand (w, env) 0 word = some (.normal 1, (w, env')) := by
  simp only [evalArithCommand, hs, he]

/-! ## Loop jumps -/

/-- A level-1 `break` in a `for` body ends the loop with status `0`,
regardless of the depth of enclosing loops. -/
theorem evalIterateValues_break1_depth {fuel : Nat} {depth : Nat} {state state' : ShellState} {prev : UInt8}
    {varName : String} {body : CommandList} {v : String} {st : UInt8}
    (h : evalList (fuel + 1) (state.1, Env.set state.2 varName v) prev depth body =
      some (.jump (.break 1) st, state')) :
    evalIterateValues (fuel + 2) state prev depth varName [v] body 0 =
      some (.normal 0, state') := by
  simp [evalIterateValues, h, flowIsExit, flowIsJump, flowStatus]

/-- A level-2 `break` in the outermost loop (depth `1`) ends the
loop with status `0`: counts above the enclosing depth clamp to
the outermost loop. -/
theorem evalIterateValues_break_above_outer {fuel : Nat} {state state' : ShellState} {prev : UInt8}
    {varName : String} {body : CommandList} {v : String} {st : UInt8} {n : Nat}
    (h : evalList (fuel + 1) (state.1, Env.set state.2 varName v) prev 1 body =
      some (.jump (.break (n + 2)) st, state')) :
    evalIterateValues (fuel + 2) state prev 1 varName [v] body 0 =
      some (.normal 0, state') := by
  simp [evalIterateValues, h, flowIsExit, flowIsJump, flowStatus]

/-- A `continue` in a `for` body at level 1 moves to the next
iteration, threading the body status. -/
theorem evalIterateValues_continue1 {fuel : Nat} {depth : Nat} {state state' : ShellState} {prev : UInt8}
    {varName : String} {body : CommandList} {v : String} {st : UInt8}
    {rest : List String} {last : UInt8} {next : ShellState}
    (h : evalList (fuel + 1) (state.1, Env.set state.2 varName v) prev depth body =
      some (.jump (.continue 1) st, state'))
    (hnext : evalIterateValues (fuel + 1) state' st depth varName rest body st =
      some (.normal last, next)) :
    evalIterateValues (fuel + 2) state prev depth varName (v :: rest) body 0 =
      some (.normal last, next) := by
  simp [evalIterateValues, h, hnext, flowIsExit, flowIsJump, flowStatus]


end BashLean.Semantics
