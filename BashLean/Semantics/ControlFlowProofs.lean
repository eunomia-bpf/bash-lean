import BashLean.Semantics.ControlFlow

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## Sequencing laws -/

/-- The empty list is the identity on the state and reports `0`. -/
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

/-- An `exit` chain ends the list: the chain after it does not run,
whatever fuel remains, so the result is the `exit` itself and the
state the chain left. -/
theorem evalListChains_exit {fuel : Nat} {state : ShellState} {st : UInt8}
    {rest : List (AndOr × Separator)} {final : Option AndOr}
    {chain : AndOr}
    (h : evalAndOr fuel state 0 chain = some (.exit st, state)) :
    evalListChains (fuel + 1) state 0 ((chain, .newline) :: rest) final =
      some (.exit st, state) := by
  simp [evalListChains, h, flowIsExit]

/-- `ByteArray.toList` is the list of the array's contents, proved by
induction on the well-founded loop with the invariant that the loop
returns the accumulated list reversed followed by the remaining
contents. -/
theorem byteArray_toList_eq_data_toList (b : ByteArray) :
    b.toList = b.data.toList := by
  have hget : ∀ (i : Nat) (h : i < b.size), b.get! i = b.data.toList[i] := by
    intro i h
    cases b with
    | mk data =>
      have hs : i < data.size := h
      simp [ByteArray.get!, Array.getElem_toList, hs]
  have hdrop : ∀ (i : Nat) (l : List UInt8) (h : i < l.length),
      l.drop i = l[i]'h :: l.drop (i + 1) := by
    intro i
    induction i with
    | zero => intro l h; cases l with | nil => simp at h | cons x xs => rfl
    | succ k ih =>
      intro l h
      cases l with
      | nil => simp at h
      | cons x xs =>
        have this : k < xs.length := by simpa using h
        simp only [List.drop]
        rw [ih xs this]
        rfl
  have hloop : ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop b i r with
    | case1 =>
      rename_i i' r' hlt ih
      have hsize : b.size = b.data.toList.length := by
        cases b with
        | mk data => simp [ByteArray.size, Array.length_toList]
      have hlen : i' < b.data.toList.length := by rw [← hsize]; exact hlt
      rw [ih, hdrop _ _ hlen, hget _ hlt]
      simp [List.reverse_cons]
    | case2 => simp_all
  have h := hloop 0 []
  simpa [ByteArray.toList] using h

/-- Decoding the UTF-8 bytes of a string's own byte list returns it.
The byte-list round trip is the identity on the string's byte array:
`ByteArray.toList` is the array's contents and `List.toByteArray`
reassembles them. -/
theorem fromUTF8?_toByteArray_toList (n : String) :
    String.fromUTF8? n.toByteArray.toList.toByteArray = some n := by
  have h : n.toByteArray.toList.toByteArray = n.toByteArray := by
    apply ByteArray.ext
    rw [byteArray_toList_eq_data_toList]
    -- Now the goal is about `(n.toByteArray.data.toList).toByteArray.data`;
    -- `List.toList_data_toByteArray` says its `toList` is the contents,
    -- and arrays are determined by their contents.
    have hdata : ∀ (l : List UInt8), l.toByteArray.data = { toList := l } := by
      intro l
      fun_induction List.toByteArray.loop l ByteArray.empty with
      | case1 => simp [List.toByteArray.loop]
      | case2 => simp_all [List.toByteArray.loop]
    have := hdata (n.toByteArray.toList)
    rw [byteArray_toList_eq_data_toList] at this
    exact this
  rw [h]
  exact fromUTF8?_toByteArray n

/-- `exit` reports `ExitFlow.exit` with its argument, in the same
state: the command itself does not change the world or the
environment. -/
theorem evalSimple_exit (fuel : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0
        ⟨.word ⟨⟨0, 0⟩, [.literal "exit".toUTF8]⟩, []⟩ =
      some (.exit 0, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix,
    expandPrefix, staticString?, staticWord?, expandParts, expandPart, expandArgs,
    exitStatus, fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList]


/-- An assignment-only simple command reports `0` and leaves the
world unchanged, applying only its assignments. -/
theorem evalSimple_assign_only {fuel : Nat} {w : World} {env : Env}
    {a : Located (Assignment Word)} {env' : Env}
    (h : applyAssignment env a.value = some env') :
    evalSimple (fuel + 2) (w, env) 0 ⟨.assignment a, []⟩ = some (.normal 0, (w, env')) := by
  simp only [evalSimple, OneOrMore.toList, redirections, splitAssignmentPrefix,
    runRedirs, List.filterMap, SimplePartF.redirection?, List.foldl_nil,
    expandPrefix, h]

/-- `true` reports `0` in the same state. -/
theorem evalSimple_true (fuel : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 ⟨.word ⟨⟨0, 0⟩, [.literal "true".toUTF8]⟩, []⟩ =
      some (.normal 0, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix,
    expandPrefix, staticString?, staticWord?, expandParts, expandPart, expandArgs,
    fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList]

/-- `false` reports `1` in the same state. -/
theorem evalSimple_false (fuel : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 ⟨.word ⟨⟨0, 0⟩, [.literal "false".toUTF8]⟩, []⟩ =
      some (.normal 1, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix,
    expandPrefix, staticString?, staticWord?, expandParts, expandPart, expandArgs,
    fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList]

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
      name ≠ "return" ∧ name ≠ "break" ∧ name ≠ "continue") :
    evalSimple (fuel + 1) (w, env) 0
        ⟨.word ⟨⟨0, 0⟩, [.literal name.toUTF8]⟩, []⟩ =
      some (.normal 127, (w, env)) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, splitAssignmentPrefix,
    expandPrefix, staticString?, staticWord?, expandParts, expandPart, expandArgs,
    runExternal, h, fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, fromUTF8?_toUTF8]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  simp [h1, h2, h3, h4, h5, h6, h7]

end BashLean.Semantics
