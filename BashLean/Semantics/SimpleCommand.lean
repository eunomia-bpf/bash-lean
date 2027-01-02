import BashLean.Semantics.Arithmetic
import BashLean.Semantics.Conditional
import BashLean.Semantics.StaticWord
import BashLean.Semantics.FieldSplit

/-! # Assignments and words of a simple command -/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS

/-- Is this word a plain variable name, as an assignment target must
be? Reuses the indirect-expansion name test. -/
def assignNameOk (n : ByteArray) : Bool :=
  match String.fromUTF8? n with
  | some s => isVarName s
  | none => false

/-- Apply one scalar assignment `name=value` whose value has already
expanded. An append `name+=value` concatenates onto the current
value (empty when unset), as in Bash. -/
def applyAssign (env : Env) (name : String) (op : AssignOp)
    (value : String) : Env :=
  match op, Env.lookup env name with
  | .set, _ => Env.set env name value
  | .append, some old => Env.set env name (old ++ value)
  | .append, none => Env.set env name value

/-- Apply one parsed assignment. Subscripted and array values are
outside this layer (`Env` has no arrays), so they reject. -/
def applyAssignment (env : Env) (a : Assignment Word) : Option Env :=
  match a.subscript with
  | some _ => none
  | none =>
    match String.fromUTF8? a.name with
    | none => none
    | some name =>
      if !assignNameOk a.name then none
      else match a.value with
        | .scalar w =>
          match staticString? env w with
          | some value => some (applyAssign env name a.op value)
          | none => none
        | .array _ => none

/-- The assignments before the first command word. Redirections can come
between them. -/
def leadingAssignments : List SimplePart → List (Located (Assignment Word))
  | .assignment a :: rest => a :: leadingAssignments rest
  | .redirection _ :: rest => leadingAssignments rest
  | _ => []

/-- Expand the assignment prefix in order, threading the environment.
The first failing assignment rejects the command. -/
def expandPrefix (fuel : Nat) (env : Env) : List (Located (Assignment Word)) → Option Env
  | [] => some env
  | a :: rest =>
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match applyAssignment env a.value with
      | none => none
      | some env' => expandPrefix fuel env' rest

/-- Expand argument words, in order, splitting unquoted expansions
on `IFS` (see `BashLean.Semantics.FieldSplit`). An unquoted empty
expansion yields no field; a quoted word always yields one field,
possibly empty. -/
def expandArgs (env : Env) : List Word → Option (List String)
  | [] => some []
  | w :: ws =>
    match expandWordFields env w, expandArgs env ws with
    | some fields, some rest => some (fields ++ rest)
    | _, _ => none

end BashLean.Semantics
