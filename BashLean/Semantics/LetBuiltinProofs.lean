import BashLean.Semantics.ControlFlow

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-! ## `let` and `return` builtins -/

/-- With no arguments, `let` reports `1` and leaves the environment
alone. -/
theorem evalLet_nil (env : Env) : evalLet env [] = some (1, env) := rfl

/-- A failing argument stops `let` with status `1`, keeping the
environment the arithmetic reached, and never runs the rest. -/
theorem evalLetAux_error_stop {env env' : Env} {ok : Bool} {s : String}
    {rest : List String} (h : evalArithText env s = .err env') :
    evalLetAux env ok (s :: rest) = some (1, env') := by
  simp [evalLetAux, h]

/-- A nonzero argument threads its environment into the rest,
preserving a still-all-nonzero run. -/
theorem evalLetAux_cons_nonzero {env env' : Env} {s : String}
    {rest : List String} {v : Int} {st : UInt8} {env'' : Env}
    (h : evalArithText env s = .ok v env') (hv : v != 0)
    (hr : evalLetAux env' true rest = some (st, env'')) :
    evalLetAux env true (s :: rest) = some (st, env'') := by
  simp [evalLetAux, h, hr, hv]

/-- The status of an empty tail is the flag: `0` after a nonzero
argument, `1` after a zero one. -/
theorem evalLetAux_nil_true (env : Env) : evalLetAux env true [] = some (0, env) := rfl

theorem evalLetAux_nil_false (env : Env) : evalLetAux env false [] = some (1, env) := rfl

/-- A zero argument makes the remaining run start from the zero
flag, keeping its environment. -/
theorem evalLetAux_cons_zero {env env' env'' : Env} {s : String}
    {rest : List String} {st : UInt8}
    (h : evalArithText env s = .ok 0 env')
    (hr : evalLetAux env' false rest = some (st, env'')) :
    evalLetAux env true (s :: rest) = some (st, env'') := by
  simp [evalLetAux, h, hr]

/-- Restoring no names keeps the environment. -/
theorem restorePrefix_nil (before after : Env) :
    restorePrefix before after [] = after := rfl

/-- A name present before the assignments is restored to its old
value. -/
theorem restorePrefix_some {before after : Env} {name : String} {rest : List String}
    {v : String} (h : Env.lookup before name = some v) :
    restorePrefix before after (name :: rest) =
      restorePrefix before (Env.set after name v) rest := by
  simp [restorePrefix, h]

/-- A name absent before the assignments is removed. -/
theorem restorePrefix_none {before after : Env} {name : String} {rest : List String}
    (h : Env.lookup before name = none) :
    restorePrefix before after (name :: rest) =
      restorePrefix before (Env.remove after name) rest := by
  simp [restorePrefix, h]

/-- A single nonzero assignment reports `0` and sets the variable. -/
theorem evalLet_assign {env : Env} {name : String}
    (h : evalArithText env (name ++ "=1") = .ok 1 (Env.set env name "1")) :
    evalLet env [name ++ "=1"] = some (0, Env.set env name "1") := by
  simp [evalLet, evalLetAux, h]

/-- `return` always reports `2`, whatever its arguments. -/
theorem returnStatus_always (args : List String) : returnStatus args = some 2 := rfl

/-- A bare `return` reports `2` in the same state. -/
theorem evalSimple_return (fuel : Nat) (state : ShellState) :
    evalSimple (fuel + 1) state 0 ⟨.word ⟨⟨0, 0⟩, [.literal "return".toUTF8]⟩, []⟩ =
      some (.normal 2, state) := by
  simp [evalSimple, OneOrMore.toList, redirections, runRedirs, leadingAssignments,
    expandPrefix, staticString?, staticWord?, staticWords?, expandPartsWords,
    expandPartsWordsAux_cons, expandPartsWordsAux_nil, expandPartWords,
    expandParts, expandPart, expandArgs, returnStatus,
    fromUTF8?_toByteArray, SimplePartF.redirection?, List.filterMap,
    fromUTF8?_toByteArray_toList, fromUTF8?_toUTF8, restoreShellWorld_self]

end BashLean.Semantics
