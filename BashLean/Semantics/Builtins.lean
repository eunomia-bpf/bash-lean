import BashLean.Semantics.ExitFlow
import BashLean.Semantics.StaticWord
import BashLean.Semantics.VarAttrs

/-!
# `declare`, `export` and `unset` builtins

The first stateful builtins: `declare` / `export` record or set
scalar variables and the `export` attribute, and `unset` drops a
variable and its recorded attributes. `applyBuiltin` dispatches by
name; `evalSimple` routes those three command names here. Other
flag spellings (`-i`, `-r`, `-a`, `+x`) and array operands reject
with `none`, as their attribute sets are outside the scalar
fragment. A `-x` operand anywhere sets the export flag for the
following operands, as in Bash.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.PosixFS

/-- Is the word exactly one unquoted literal part? Used to recognise
builtins and the `exit` argument without expanding anything else. -/
def isLiteralWord (w : Word) (s : String) : Bool :=
  match w.parts with
  | [.literal b] => b == s.toUTF8
  | _ => false

/-- Apply one scalar assignment `name=value` whose value has already
expanded. An append `name+=value` concatenates onto the current
value (empty when unset), as in Bash. -/
def applyAssign (env : Env) (name : String) (op : AssignOp)
    (value : String) : Env :=
  match op, Env.lookup env name with
  | .set, _ => Env.set env name value
  | .append, some old => Env.set env name (old ++ value)
  | .append, none => Env.set env name value

/-- Is this word an unquoted `name=value` assignment, and what are its
name and value? Used for `declare` / `export` operands, whose values
expand as ordinary words. -/
def assignWord? (env : Env) (attrs : VarAttrs) (w : Word) :
    Option (String × String) :=
  match w.parts with
  | [.literal b] =>
    let i := List.idxOf 61 b.toList
    if i >= b.toList.length then none
    else
      match String.fromUTF8? (List.toByteArray (b.toList.take i)),
          String.fromUTF8? (List.toByteArray (b.toList.drop (i + 1))) with
      | some n, some v => if isVarName n then some (n, v) else none
      | _, _ => none
  | _ => none

/-- Expand one `declare` / `export` operand: a `-x` flag, a bare
name, or a `name=value` assignment. Returns the updated state and
whether the operand was an export flag. -/
def applyDeclareOperand (state : ShellState) (exportFlag : Bool) (w : Word) :
    Option (ShellState × Bool) :=
  let ⟨env, attrs⟩ := state.2
  if isLiteralWord w "-x" then some (state, true)
  else
    match staticString? env attrs w with
    | none => none
    | some s =>
      if isVarName s then
        if exportFlag then
          some ((state.1, (env, VarAttrs.set attrs s [VarAttr.export])), true)
        else some (state, exportFlag)
      else
        match assignWord? env attrs w with
        | none => none
        | some (name, value) =>
          if exportFlag then
            some ((state.1, (applyAssign env name .set value,
              VarAttrs.set attrs name [VarAttr.export])), true)
          else
            some ((state.1, (applyAssign env name .set value, attrs)), exportFlag)

/-- The `declare` / `export` builtin: fold its operands over the
state, threading the `-x` flag. No operands succeeds without
changing the state. -/
def applyDeclare (state : ShellState) (exportBuiltin : Bool) (words : List Word) :
    Option (UInt8 × ShellState) :=
  match words with
  | [] => some (0, state)
  | w :: ws =>
    match applyDeclareOperand state exportBuiltin w with
    | none => none
    | some (st, flag) =>
      match applyDeclare st flag ws with
      | none => none
      | some (code, final) => some (code, final)

/-- The `unset` builtin: drop each named variable and its recorded
attributes. -/
def applyUnset (state : ShellState) (words : List Word) : Option (UInt8 × ShellState) :=
  match words with
  | [] => some (0, state)
  | w :: ws =>
    match staticString? state.2.1 state.2.2 w with
    | none => none
    | some name =>
      if !isVarName name then none
      else
        match applyUnset (state.1, (state.2.1.filter (fun kv => kv.1 != name),
          VarAttrs.erase state.2.2 name)) ws with
        | none => none
        | some (code, final) => some (code, final)

/-- Run a builtin whose name `evalSimple` recognised: `declare`,
`export` and `unset` update the shell state; the result is a
status and the new state. -/
def applyBuiltin (state : ShellState) (name : String) (words : List Word) :
    Option (UInt8 × ShellState) :=
  match name with
  | "declare" => applyDeclare state false words
  | "export" => applyDeclare state true words
  | "unset" => applyUnset state words
  | _ => none

end BashLean.Semantics
