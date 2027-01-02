import BashLean.Semantics.ControlFlow
import BashLean.Semantics.BraceProofs
import BashLean.Semantics.ByteList
import BashLean.Semantics.NameFieldsProofs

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
  simp only [evalSimple, OneOrMore.toList, redirections, leadingAssignments,
    runRedirs, List.filterMap, SimplePartF.redirection?, List.foldl_nil,
    expandArgs, expandPrefix, h, restoreShellWorld_self]

/-- Without a command word, a redirection sees the new environment, and its
file effects remain. -/
theorem evalSimple_assign_redirect_ok {fuel : Nat} {w wSetup : World} {env env' : Env}
    {prev : UInt8} {a : Located (Assignment Word)} {r : Redirection}
    (h : applyAssignment env a.value = some env')
    (hr : runRedirs w env' [r] = (.ok (), wSetup)) :
    evalSimple (fuel + 2) (w, env) prev ⟨.assignment a, [.redirection r]⟩ =
      some (.normal 0, (restoreShellWorld w wSetup, env')) := by
  simp [evalSimple, OneOrMore.toList, redirections, leadingAssignments,
    List.filterMap_cons, SimplePartF.redirection?, expandArgs, expandPrefix, h, hr]

/-- A redirection that fails keeps the assignments too. The order of the two
parts in the source does not matter. -/
theorem evalSimple_redirect_assign_error {fuel : Nat} {w wSetup : World} {env env' : Env}
    {prev : UInt8} {a : Located (Assignment Word)} {r : Redirection} {e : Errno}
    (h : applyAssignment env a.value = some env')
    (hr : runRedirs w env' [r] = (.error e, wSetup)) :
    evalSimple (fuel + 2) (w, env) prev ⟨.assignment a, [.redirection r]⟩ =
        some (.normal 1, (restoreShellWorld w wSetup, env')) ∧
      evalSimple (fuel + 2) (w, env) prev ⟨.redirection r, [.assignment a]⟩ =
        some (.normal 1, (restoreShellWorld w wSetup, env')) := by
  constructor <;> simp [evalSimple, OneOrMore.toList, redirections, leadingAssignments,
    List.filterMap_cons, SimplePartF.redirection?, expandArgs, expandPrefix, h, hr]

/-- `true` reports `0` in the same state. -/
theorem evalSimple_true (fuel : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 ⟨.word ⟨⟨0, 0⟩, [.literal "true".toUTF8]⟩, []⟩ =
      some (.normal 0, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, leadingAssignments,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs, expandWordArgs, wordMultiField, partMultiField,
    fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, restoreShellWorld_self]

/-- `false` reports `1` in the same state. -/
theorem evalSimple_false (fuel : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 ⟨.word ⟨⟨0, 0⟩, [.literal "false".toUTF8]⟩, []⟩ =
      some (.normal 1, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, leadingAssignments,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs, expandWordArgs, wordMultiField, partMultiField,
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
theorem evalSimple_unknown {fuel : Nat} {w : World} {env : Env}
    {name : String} (h : w.pathLookup env name = none)
    (hn : name ≠ "true" ∧ name ≠ "false" ∧ name ≠ ":" ∧ name ≠ "exit" ∧
      name ≠ "let" ∧ name ≠ "return")
    (hb : unmodelledBuiltins.contains name = false) (he : name ≠ "") :
    evalSimple (fuel + 1) (w, env) 0
        ⟨.word ⟨⟨0, 0⟩, [.literal name.toUTF8]⟩, []⟩ =
      some (.normal 127, (w, env)) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, leadingAssignments,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs, expandWordArgs, wordMultiField, partMultiField,
    runExternal, h, he, fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, fromUTF8?_toUTF8, restoreShellWorld_self]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  have hm : name ∉ unmodelledBuiltins := by simpa using hb
  simp [h1, h2, h3, h4, h5, h6, hm]

/-- A builtin that the evaluator does not model rejects, also if `PATH` has a
command with its name. -/
theorem evalSimple_unmodelled {fuel : Nat} {w : World} {env : Env} {prev : UInt8}
    {name : String} (hb : name ∈ unmodelledBuiltins) :
    evalSimple (fuel + 1) (w, env) prev
      ⟨.word ⟨⟨0, 0⟩, [.literal name.toUTF8]⟩, []⟩ = none := by
  have hn : name ≠ "true" ∧ name ≠ "false" ∧ name ≠ ":" ∧ name ≠ "exit" ∧
      name ≠ "let" ∧ name ≠ "return" := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert hb <;> decide
  have he : name ≠ "" := by rintro rfl; revert hb; decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, leadingAssignments,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs, expandWordArgs, wordMultiField, partMultiField,
    he, fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, fromUTF8?_toUTF8]
  simp [h1, h2, h3, h4, h5, h6, hb]

/-! ## `let` and `return` builtins -/

/-- A `let` with no arguments reports `1` and keeps the environment. -/
theorem evalLetArgs_nil (env : Env) :
    evalLetArgs env [] = (1, env) := rfl

/-- An empty `let` argument is an error before evaluation: it
reports `1` and keeps the environment, without touching the
remaining arguments. -/
theorem evalLetArgs_errorArg {env : Env} {a : String} {rest : List String}
    (h : letArgIsError a = true) :
    evalLetArgs env (a :: rest) = (1, env) := by
  simp [evalLetArgs, h]

/-- A single successful `let` argument reports `0` when nonzero and
`1` when zero, keeping the environment it reached. -/
theorem evalLetArgs_single_ok {env : Env} {a : String} {v : Int} {env' : Env}
    (he : letArgIsError a = false) (hv : evalArithText env a = .ok v env') :
    evalLetArgs env [a] = ((if v == 0 then 1 else 0), env') := by
  simp [evalLetArgs, he, hv]

/-- A single failing `let` argument reports `1` and keeps the
environment reached at the failure. -/
theorem evalLetArgs_single_err {env : Env} {a : String} {env' : Env}
    (he : letArgIsError a = false) (hv : evalArithText env a = .err env') :
    evalLetArgs env [a] = (1, env') := by
  simp [evalLetArgs, he, hv]

/-- `return` with no argument outside a function reports `2` with
the world and environment unchanged. -/
theorem evalSimple_return {fuel : Nat} {w : World} {env : Env} {prev : UInt8} :
    evalSimple (fuel + 1) (w, env) prev
        ⟨.word ⟨⟨0, 0⟩, [.literal "return".toUTF8]⟩, []⟩ =
      some (.normal 2, (w, env)) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, leadingAssignments,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs,
    fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, fromUTF8?_toUTF8, restoreShellWorld_self]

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

/-- An omitted `in` iterates over the positional parameters, which
the environment model does not carry, so the loop rejects instead
of reporting success with the body unrun. -/
theorem evalIterate_positional (fuel : Nat) (state : ShellState) (prev : UInt8)
    (name : ByteArray) (body : CommandList) :
    evalIterate fuel state prev .forEach name .positional body = none := by
  cases hname : String.fromUTF8? name <;> simp [evalIterate, hname]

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
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs,
    leadingAssignments, expandPrefix, staticString?, staticWord?, staticWords?,
    expandPartsWords, expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,     expandParts, expandPart, expandArgs, expandWordArgs, wordMultiField, partMultiField, h,
    fromUTF8?_toByteArray_toList,
    SimplePartF.redirection?, List.filterMap, restoreShellWorld_self]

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

/-- A word with no quoted `${!prefix@}` expands through the ordinary
single-word path: its fields are its single expansion, or none when
it is an unquoted empty expansion whose operand cannot quote. -/
theorem expandWordArgs_of_not_multiField {env : Env} {w : Word}
    (hm : wordMultiField w = false) :
    expandWordArgs env w =
      match staticString? env w with
      | none => none
      | some s =>
          if s.isEmpty && !wordHasQuotedPart w then
            if operandMayQuote w then none else some []
          else some [s] := by
  unfold expandWordArgs
  simp only [hm, Bool.false_eq_true, ite_false]
  cases h : staticString? env w with
  | none => rfl
  | some s =>
    by_cases hs : s.isEmpty && !wordHasQuotedPart w
    · by_cases ho : operandMayQuote w <;> simp [hs, ho]
    · simp [hs]

/-- An unquoted word whose expansion is empty yields no field. -/
theorem expandArgs_unquoted_empty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "") (hq : wordHasQuotedPart w = false)
    (hm : wordMultiField w = false)
    (ho : operandMayQuote w = false) (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some [] := by
  simp [expandArgs, expandWordArgs_of_not_multiField hm, h, hq, ho, hrest]

/-- An empty expansion that an operand can quote rejects. -/
theorem expandArgs_operand_may_quote (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "") (hq : wordHasQuotedPart w = false)
    (hm : wordMultiField w = false)
    (ho : operandMayQuote w = true) : expandArgs env (w :: ws) = none := by
  cases hr : expandArgs env ws <;> simp [expandArgs, expandWordArgs_of_not_multiField hm, h, hq, ho, hr]

/-- A quoted word whose expansion is empty yields one empty field. -/
theorem expandArgs_quoted_empty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "") (hq : wordHasQuotedPart w = true)
    (hm : wordMultiField w = false)
    (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some [""] := by
  simp [expandArgs, expandWordArgs_of_not_multiField hm, h, hq, hrest]

/-- A nonempty word yields one field with its expansion. -/
theorem expandArgs_nonempty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "a") (hm : wordMultiField w = false)
    (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some ["a"] := by
  simp [expandArgs, expandWordArgs_of_not_multiField hm, h, hrest]

/-! ## Quoted `${!prefix@}` field counts -/

/-- A quoted `${!prefix@}` with two matches yields two argument
fields, one per matching name. -/
theorem expandArgs_quoted_at_two :
    expandArgs [("ZZ_A", "1"), ("ZZ_B", "2")]
        [⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩] =
      some ["ZZ_A", "ZZ_B"] := by
  have hm : wordMultiField
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ = true := by decide
  simp only [expandArgs, expandWordArgs, hm, ite_true]
  unfold staticFields? expandWordFields expandPartFields expandDoubleQuotedFields
    expandQuotedPartsFields combineFields expandQuotedPartFields
  simp only [List.map_cons, List.map_nil, quotedPartsOk, quotedPartOk, Bool.and_self, ite_true]
  rw [expandNamesFields_at_two]
  simp [combineFields, fromUTF8?_toByteArray_toList]

/-- A quoted `${!prefix@}` with no matches yields no argument
fields: the word disappears instead of supplying one empty field. -/
theorem expandArgs_quoted_at_none :
    expandArgs ([] : Env)
        [⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩] = some [] := by
  have hm : wordMultiField
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ = true := by decide
  simp only [expandArgs, expandWordArgs, hm, ite_true]
  unfold staticFields? expandWordFields expandPartFields expandDoubleQuotedFields
    expandQuotedPartsFields combineFields expandQuotedPartFields
  simp only [List.map_cons, List.map_nil, quotedPartsOk, quotedPartOk, Bool.and_self, ite_true]
  rw [expandNamesFields_at_none]
  simp [combineFields]

/-- A quoted `${!prefix@}` with one match yields one field. -/
theorem expandArgs_quoted_at_one :
    expandArgs [("ZZ_A", "1")]
        [⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩] =
      some ["ZZ_A"] := by
  have hm : wordMultiField
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ = true := by decide
  simp only [expandArgs, expandWordArgs, hm, ite_true]
  unfold staticFields? expandWordFields expandPartFields expandDoubleQuotedFields
    expandQuotedPartsFields combineFields expandQuotedPartFields
  simp only [List.map_cons, List.map_nil, quotedPartsOk, quotedPartOk, Bool.and_self, ite_true]
  rw [expandNamesFields_at_one]
  simp [combineFields, fromUTF8?_toByteArray_toList]

/-- A quoted `${!prefix@}` followed by a literal word keeps the
fields in order, the literal word contributing its own field. -/
theorem expandArgs_quoted_at_then_literal :
    expandArgs [("ZZ_A", "1"), ("ZZ_B", "2")]
        [⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩,
         ⟨⟨0, 0⟩, [.literal "tail".toUTF8]⟩] =
      some ["ZZ_A", "ZZ_B", "tail"] := by
  have hm : wordMultiField
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ = true := by decide
  have hm2 : wordMultiField ⟨⟨0, 0⟩, [.literal "tail".toUTF8]⟩ = false := by decide
  simp only [expandArgs, expandWordArgs, hm, hm2, ite_true]
  unfold staticFields? expandWordFields expandPartFields expandDoubleQuotedFields
    expandQuotedPartsFields combineFields expandQuotedPartFields
  simp only [List.map_cons, List.map_nil, quotedPartsOk, quotedPartOk, Bool.and_self, ite_true]
  rw [expandNamesFields_at_two]
  simp [combineFields, fromUTF8?_toByteArray_toList, staticString?, staticWord?, staticWords?,
    expandPartsWords, expandPartsWordsAux, expandPartWords, expandParts, expandPart,
    fromUTF8?_toByteArray, fromUTF8?_toByteArray_toList, wordHasQuotedPart, operandMayQuote]

/-- A quoted `${!prefix*}` still yields one field: the names
joined by the unset-`IFS` separator. -/
theorem expandArgs_quoted_star_two_unset :
    expandArgs [("ZZ_A", "1"), ("ZZ_B", "2")]
        [⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .star)]]⟩] =
      some ["ZZ_A ZZ_B"] := by
  have hm : wordMultiField
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .star)]]⟩ = false := by decide
  unfold expandArgs
  rw [expandWordArgs_of_not_multiField hm]
  have hps : ∀ p ∈ ([.doubleQuoted [.parameter (.names "ZZ".toUTF8 .star)]] : List WordPart),
      isBracePart p = false := by decide
  have hnames : expandNames [("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ".toUTF8 .star =
      some ("ZZ_A".toByteArray.toList ++ 32 :: "ZZ_B".toByteArray.toList) := by
    have hdec : String.fromUTF8? "ZZ".toUTF8 = some "ZZ" := fromUTF8?_toUTF8 "ZZ"
    have hmn : matchingNames [("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ" = ["ZZ_A", "ZZ_B"] := rfl
    have hsep : starSeparator [("ZZ_A", "1"), ("ZZ_B", "2")] = [32] := by
      simp [starSeparator, Env.lookup]
    unfold expandNames
    simp only [hdec]
    rw [hmn, hsep]
    simp only [show ("ZZ".isEmpty || !isVarName "ZZ") = false from by decide,
      Bool.false_eq_true, ite_false]
    simp [List.intercalate]
  have hs : staticString? [("ZZ_A", "1"), ("ZZ_B", "2")]
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .star)]]⟩ =
      some "ZZ_A ZZ_B" := by
    unfold staticString?
    rw [staticWord?_of_expandParts hps]
    simp only [expandParts, expandPart, hnames, whenQuotedOk, quotedPartsOk, quotedPartOk,
      Bool.and_self, ite_true, List.append_nil]
    have hjoin : "ZZ_A".toByteArray.toList ++ 32 :: "ZZ_B".toByteArray.toList =
        "ZZ_A ZZ_B".toByteArray.toList := by
      rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList,
        byteArray_toList_eq_data_toList]
      have h1 : ("ZZ_A" ++ " " ++ "ZZ_B") = "ZZ_A ZZ_B" := rfl
      rw [← h1, String.toByteArray_append, String.toByteArray_append]
      simp [byteArray_toList_eq_data_toList]
      rfl
    rw [hjoin]
    exact fromUTF8?_toByteArray_toList "ZZ_A ZZ_B"
  rw [hs]
  simp only [wordHasQuotedPart, expandArgs]
  rfl

/-- A quoted `${!prefix*}` with a non-space `IFS` yields one
field joined by the first character of `IFS`. -/
theorem expandArgs_quoted_star_two_ifs_colon :
    expandArgs [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")]
        [⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .star)]]⟩] =
      some ["ZZ_A:ZZ_B"] := by
  have hm : wordMultiField
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .star)]]⟩ = false := by decide
  unfold expandArgs
  rw [expandWordArgs_of_not_multiField hm]
  have hps : ∀ p ∈ ([.doubleQuoted [.parameter (.names "ZZ".toUTF8 .star)]] : List WordPart),
      isBracePart p = false := by decide
  have hnames : expandNames [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ".toUTF8 .star =
      some ("ZZ_A".toByteArray.toList ++ ":".toByteArray.toList ++ "ZZ_B".toByteArray.toList) := by
    have hdec : String.fromUTF8? "ZZ".toUTF8 = some "ZZ" := fromUTF8?_toUTF8 "ZZ"
    have hmn : matchingNames [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")] "ZZ" =
        ["ZZ_A", "ZZ_B"] := rfl
    have hsep : starSeparator [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")] =
        ":".toUTF8.toList := by simp [starSeparator, Env.lookup]
    unfold expandNames
    simp only [hdec]
    rw [hmn, hsep]
    simp only [show ("ZZ".isEmpty || !isVarName "ZZ") = false from by decide,
      Bool.false_eq_true, ite_false]
    simp [List.intercalate]
  have hs : staticString? [("IFS", ":"), ("ZZ_A", "1"), ("ZZ_B", "2")]
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .star)]]⟩ =
      some "ZZ_A:ZZ_B" := by
    unfold staticString?
    rw [staticWord?_of_expandParts hps]
    simp only [expandParts, expandPart, hnames, whenQuotedOk, quotedPartsOk, quotedPartOk,
      Bool.and_self, ite_true, List.append_nil]
    have hjoin : "ZZ_A".toByteArray.toList ++ ":".toByteArray.toList ++
        "ZZ_B".toByteArray.toList = "ZZ_A:ZZ_B".toByteArray.toList := by
      rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList,
        byteArray_toList_eq_data_toList]
      have h1 : ("ZZ_A" ++ ":" ++ "ZZ_B") = "ZZ_A:ZZ_B" := rfl
      rw [← h1, String.toByteArray_append, String.toByteArray_append]
      simp [byteArray_toList_eq_data_toList]
    rw [hjoin]
    exact fromUTF8?_toByteArray_toList "ZZ_A:ZZ_B"
  rw [hs]
  simp only [wordHasQuotedPart, expandArgs]
  rfl

/-- A `for` over a quoted `${!prefix@}` with no matches runs
zero iterations and reports `0`, leaving the state unchanged,
whatever the incoming status. -/
theorem evalIterate_quoted_at_none (fuel : Nat) (state : ShellState) (prev : UInt8)
    (hno : matchingNames state.2 "ZZ" = []) :
    evalIterate (fuel + 1) state prev .forEach "n".toUTF8
        (.explicitWords [⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩])
        ⟨[], none⟩ =
      some (.normal 0, state) := by
  have hm : wordMultiField
      ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩ = true := by decide
  have hfields : expandNamesFields state.2 "ZZ".toUTF8 .at = some [] := by
    rw [expandNamesFields_at_of _ _ (by decide) (by decide), hno]
    rfl
  have hexp : expandArgs state.2
      [⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.names "ZZ".toUTF8 .at)]]⟩] = some [] := by
    simp only [expandArgs, expandWordArgs, hm, ite_true]
    unfold staticFields? expandWordFields expandPartFields expandDoubleQuotedFields
      expandQuotedPartsFields combineFields expandQuotedPartFields
    simp only [List.map_cons, List.map_nil, quotedPartsOk, quotedPartOk, Bool.and_self, ite_true]
    rw [hfields]
    simp [combineFields]
  unfold evalIterate
  rw [fromUTF8?_toUTF8, show assignNameOk "n".toUTF8 = true from rfl]
  simp only [Bool.false_eq_true, ite_false]
  rw [hexp]
  exact evalIterateValues_nil fuel state prev "n" ⟨[], none⟩ 0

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

end BashLean.Semantics
