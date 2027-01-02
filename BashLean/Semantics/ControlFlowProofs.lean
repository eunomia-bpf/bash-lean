import BashLean.Semantics.ControlFlow
import BashLean.Semantics.BraceProofs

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
    expandParts, expandPart, expandArgs,
    fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, restoreShellWorld_self]

/-- `false` reports `1` in the same state. -/
theorem evalSimple_false (fuel : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 ⟨.word ⟨⟨0, 0⟩, [.literal "false".toUTF8]⟩, []⟩ =
      some (.normal 1, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, leadingAssignments,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs,
    fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, restoreShellWorld_self]

/-! ## Redirection restoration at the evaluator -/

/-- A builtin whose redirection fails reports `1` and keeps the
world the failed sequence reached, restored to the pre-command
descriptor view: the filesystem effects of the redirections that
succeeded before the failure stay. -/
theorem evalSimple_builtin_redirect_error {fuel : Nat} {w wSetup : World}
    {env : Env} {prev : UInt8} {r : Redirection} {e : Errno}
    (hr : runRedirs w env [r] = (.error e, wSetup)) :
    evalSimple (fuel + 1) (w, env) prev
        ⟨.word ⟨⟨0, 0⟩, [.literal "true".toUTF8]⟩, [.redirection r]⟩ =
      some (.normal 1, (restoreShellWorld w wSetup, env)) := by
  simp [evalSimple, OneOrMore.toList, redirections, leadingAssignments,
    expandArgs, expandPrefix, staticString?, staticWord?, staticWords?,
    expandPartsWords, expandPartsWordsAux_cons, expandPartsWordsAux_nil,
    expandPartWords, expandParts, expandPart, hr,
    SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList]

/-- A builtin whose redirection succeeds reports its own status and
keeps the setup world's shared filesystem, restored to the
pre-command descriptor view. -/
theorem evalSimple_builtin_redirect_ok {fuel : Nat} {w wSetup : World}
    {env : Env} {prev : UInt8} {r : Redirection}
    (hr : runRedirs w env [r] = (.ok (), wSetup)) :
    evalSimple (fuel + 1) (w, env) prev
        ⟨.word ⟨⟨0, 0⟩, [.literal "true".toUTF8]⟩, [.redirection r]⟩ =
      some (.normal 0, (restoreShellWorld w wSetup, env)) := by
  simp [evalSimple, OneOrMore.toList, redirections, leadingAssignments,
    expandArgs, expandPrefix, staticString?, staticWord?, staticWords?,
    expandPartsWords, expandPartsWordsAux_cons, expandPartsWordsAux_nil,
    expandPartWords, expandParts, expandPart, hr,
    SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList]

/-- A compound command whose redirection fails reports `1` and
keeps the world the failed sequence reached, restored to the
pre-command descriptor view. -/
theorem evalCompound_redirect_error {fuel : Nat} {w wSetup : World}
    {env : Env} {prev : UInt8} {form : Compound} {r : Redirection} {e : Errno}
    (hr : runRedirs w env [r] = (.error e, wSetup)) :
    evalCompound (fuel + 1) (w, env) prev form [r] =
      some (.normal 1, (restoreShellWorld w wSetup, env)) := by
  simp only [evalCompound, hr]

/-- A non-subshell compound command keeps its body's environment
and its body's shared filesystem, restored to the pre-command
descriptor view. -/
theorem evalCompound_body_restore {fuel : Nat} {w wSetup wAfter : World}
    {env envAfter : Env} {prev : UInt8} {form : Compound} {r : Redirection}
    {flow : ExitFlow}
    (hr : runRedirs w env [r] = (.ok (), wSetup))
    (hb : evalCompoundBody (fuel + 1) (wSetup, env) prev form =
      some (flow, (wAfter, envAfter)))
    (hform : ∀ b, form ≠ .subshell b) :
    evalCompound (fuel + 1) (w, env) prev form [r] =
      some (flow, (restoreShellWorld w wAfter, envAfter)) := by
  cases form with
  | subshell _ => exact absurd rfl (hform _)
  | braceGroup _ => simp only [evalCompound, hr, hb]
  | ifThen _ _ => simp only [evalCompound, hr, hb]
  | loop _ _ _ => simp only [evalCompound, hr, hb]
  | iterate _ _ _ _ => simp only [evalCompound, hr, hb]
  | arithmeticFor _ _ _ _ => simp only [evalCompound, hr, hb]
  | caseOf _ _ => simp only [evalCompound, hr, hb]
  | arithmetic _ => simp only [evalCompound, hr, hb]
  | conditional _ => simp only [evalCompound, hr, hb]

/-- A subshell keeps its filesystem writes but not its environment:
the result is the child's status over the pre-command environment,
with the shared filesystem restored onto the pre-command view. -/
theorem evalCompound_subshell_restore {fuel : Nat} {w wSetup wAfter : World}
    {env envAfter : Env} {prev : UInt8} {body : CommandList} {r : Redirection}
    {flow : ExitFlow}
    (hr : runRedirs w env [r] = (.ok (), wSetup))
    (hb : evalCompoundBody (fuel + 1) (wSetup, env) prev (.subshell body) =
      some (flow, (wAfter, envAfter))) :
    evalCompound (fuel + 1) (w, env) prev (.subshell body) [r] =
      some (.normal (flowStatus flow), (restoreShellWorld w wAfter, env)) := by
  simp only [evalCompound, hr, hb]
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
      name ≠ "let" ∧ name ≠ "return" ∧ name ≠ "echo")
    (hb : unmodelledBuiltins.contains name = false) (he : name ≠ "") :
    evalSimple (fuel + 1) (w, env) 0
        ⟨.word ⟨⟨0, 0⟩, [.literal name.toUTF8]⟩, []⟩ =
      some (.normal 127, (w, env)) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, leadingAssignments,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs,
    runExternal, h, he, fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, fromUTF8?_toUTF8, restoreShellWorld_self]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  have hm : name ∉ unmodelledBuiltins := by simpa using hb
  simp [h1, h2, h3, h4, h5, h6, h7, hm]

/-- A builtin that the evaluator does not model rejects, also if `PATH` has a
command with its name. -/
theorem evalSimple_unmodelled {fuel : Nat} {w : World} {env : Env} {prev : UInt8}
    {name : String} (hb : name ∈ unmodelledBuiltins) :
    evalSimple (fuel + 1) (w, env) prev
      ⟨.word ⟨⟨0, 0⟩, [.literal name.toUTF8]⟩, []⟩ = none := by
  have hn : name ≠ "true" ∧ name ≠ "false" ∧ name ≠ ":" ∧ name ≠ "exit" ∧
      name ≠ "let" ∧ name ≠ "return" ∧ name ≠ "echo" := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert hb <;> decide
  have he : name ≠ "" := by rintro rfl; revert hb; decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, leadingAssignments,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs,
    he, fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, fromUTF8?_toUTF8]
  simp [h1, h2, h3, h4, h5, h6, h7, hb]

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

/-! ## Prefix assignments and external commands -/

/-- An external command is dispatched from the fields expanded
against the caller's environment, while the temporary assignments
are applied only for execution. The command word and arguments are
taken from `expandArgs env words`; `expandPrefix` then builds the
environment passed to `runExternal` for both the `PATH` lookup and
the load. The shell's own environment is restored afterwards, so a
prefix assignment never leaks into later commands. -/
theorem evalSimple_prefix_external
    {fuel : Nat} {w wAfter : World} {env envRun : Env} {prev : UInt8}
    {a : Located (Assignment Word)} {name arg : String} {st : UInt8}
    (ha : applyAssignment env a.value = some envRun)
    (hExec : runExternal w envRun name [arg] = some (st, wAfter))
    (hne : name ≠ "" ∧ arg ≠ "")
    (hn : name ≠ "true" ∧ name ≠ "false" ∧ name ≠ ":" ∧ name ≠ "exit" ∧
      name ≠ "let" ∧ name ≠ "return" ∧ name ≠ "echo")
    (hb : unmodelledBuiltins.contains name = false) :
    evalSimple (fuel + 2) (w, env) prev
        ⟨.assignment a,
          [.word ⟨⟨0, 0⟩, [.literal name.toUTF8]⟩,
           .word ⟨⟨0, 0⟩, [.literal arg.toUTF8]⟩]⟩ =
      some (.normal st, (restoreShellWorld w wAfter, env)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  have hm : name ∉ unmodelledBuiltins := by simpa using hb
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs,
    leadingAssignments, List.filterMap, SimplePartF.redirection?,
    expandPrefix, staticString?, staticWord?, staticWords?,
    expandPartsWords, expandPartsWordsAux_cons, expandPartsWordsAux_nil,
    expandPartWords, expandParts, expandPart, expandArgs, ha, hExec, hb,
    fromUTF8?_toByteArray, fromUTF8?_toByteArray_toList, fromUTF8?_toUTF8]
  obtain ⟨hn0, ha0⟩ := hne
  simp [hn0, ha0, h1, h2, h3, h4, h5, h6, h7, hm, hExec]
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
    expandPartsWords, expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,     expandParts, expandPart, expandArgs, h,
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

/-- An unquoted word whose expansion is empty yields no field. -/
theorem expandArgs_unquoted_empty (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "") (hq : wordHasQuotedPart w = false)
    (ho : operandMayQuote w = false) (hrest : expandArgs env ws = some []) :
    expandArgs env (w :: ws) = some [] := by
  simp [expandArgs, h, hq, ho, hrest]

/-- An empty expansion that an operand can quote rejects. -/
theorem expandArgs_operand_may_quote (env : Env) (w : Word) (ws : List Word)
    (h : staticString? env w = some "") (hq : wordHasQuotedPart w = false)
    (ho : operandMayQuote w = true) : expandArgs env (w :: ws) = none := by
  cases hr : expandArgs env ws <;> simp [expandArgs, h, hq, ho, hr]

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

/-! ## The `echo` builtin -/

/-- `echo` with no arguments prints just the newline. -/
theorem echoBytes_nil :
    echoBytes {} [] = some [10] := by
  decide

/-- `echo` with no arguments and `-n` prints nothing. -/
theorem echoBytes_nil_noNewline :
    echoBytes { noNewline := true } [] = some [] := by
  decide

/-- `echo` joins its arguments with single spaces and adds a
newline, when escapes are off. -/
theorem echoBytes_join :
    echoBytes {} ["a", "b c", ""] = some [97, 32, 98, 32, 99, 32, 10] := by
  decide

/-- Under `-e`, `echo` expands the escape sequences Bash 5.2
accepts, including octal and hexadecimal forms. -/
theorem echoBytes_escapes :
    echoBytes { escapes := true } [r"a\tb\n\x41\0"] =
      some [97, 9, 98, 10, 65, 0, 10] := by
  decide

/-- Under `-e`, `\c` stops all output, including later
arguments and the newline. -/
theorem echoBytes_stop :
    echoBytes { escapes := true } [r"a\cb", "rest"] = some [97] := by
  decide

/-- Without `-e`, backslashes are literal. -/
theorem echoBytes_literal :
    echoBytes {} [r"a\tb"] = some [97, 92, 116, 98, 10] := by
  decide

/-- A leading cluster of `n`, `e` and `E` is an option, and
the last of `e`/`E` wins. -/
theorem parseEchoArgs_last_e_E :
    parseEchoArgs {} ["-e", "-E", "a"] = ({ noNewline := false, escapes := false }, ["a"]) := by
  decide

theorem parseEchoArgs_cluster :
    parseEchoArgs {} ["-ne", "a"] = ({ noNewline := true, escapes := true }, ["a"]) := by
  decide

/-- A character outside ASCII is written in UTF-8, also after an
unknown escape. -/
theorem echoBytes_utf8 :
    echoBytes {} ["é"] = some [195, 169, 10] ∧
      echoBytes { escapes := true } [r"\é"] = some [92, 195, 169, 10] := by
  decide

/-- The bytes of `\u` outside ASCII depend on the locale. -/
theorem echoBytes_unicode :
    echoBytes { escapes := true } [r"\u41\u"] = some [65, 92, 117, 10] ∧
      echoBytes { escapes := true } [r"\u00e9"] = none := by
  decide

/-- A non-option argument ends option parsing and is printed. `--`
is such an argument. -/
theorem parseEchoArgs_first_nonopt :
    parseEchoArgs {} ["x", "-n"] = ({ noNewline := false, escapes := false }, ["x", "-n"]) := by
  decide

theorem parseEchoArgs_dashdash :
    parseEchoArgs {} ["--", "-n"] = ({ noNewline := false, escapes := false }, ["--", "-n"]) := by
  decide

/-- `runEcho` writes the rendered bytes through `writeAll`:
success reports `0`, a failed write reports `1`. -/
theorem runEcho_ok {w w' : World} {args : List String} {b : UInt8} {bs : List UInt8}
    (hb : echoBytes (parseEchoArgs {} args).1 (parseEchoArgs {} args).2 = some (b :: bs))
    (h : writeAll w 1 (b :: bs) = (.ok (), w')) :
    runEcho w args = some (0, w') := by
  simp [runEcho, hb, h]

theorem runEcho_error {w w' : World} {args : List String} {e : Errno}
    {b : UInt8} {bs : List UInt8}
    (hb : echoBytes (parseEchoArgs {} args).1 (parseEchoArgs {} args).2 = some (b :: bs))
    (h : writeAll w 1 (b :: bs) = (.error e, w')) :
    runEcho w args = some (1, w') := by
  simp [runEcho, hb, h]

/-- Empty output is not written, so it succeeds in every world. -/
theorem runEcho_empty {w : World} {args : List String}
    (hb : echoBytes (parseEchoArgs {} args).1 (parseEchoArgs {} args).2 = some []) :
    runEcho w args = some (0, w) := by
  simp [runEcho, hb]

end BashLean.Semantics
