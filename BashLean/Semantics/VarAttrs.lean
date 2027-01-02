import BashLean.OS.Env
import BashLean.Semantics.TransformQuoting
import BashLean.Syntax.Ast

/-!
# Shell variable attributes

Bash records an attribute set for every variable. Two scalar
transforms read it: `${NAME@A}` prints the declaration
(`NAME='value'`, or `declare -x NAME='value'` when exported) and
`${NAME@a}` prints the attribute letters (`x` for exported,
nothing for a plain local). The environment list `Env`
(`BashLean/OS/Env.lean`) holds values only, so the evaluator tracks
flags separately in `VarAttrs` (name ↦ `AttrSet`), threaded through
`ShellState` alongside `Env`. A name with no entry is local — the
default for plain assignments, arithmetic-created variables and
`for` variables, as in Bash. `exportedEnv` projects the tracked
state into the `Env` handed to `execve`: exported bindings only, in
first-binding order, as Bash passes to a child process.

The modelled fragment is scalar `export` / `declare -x`. The
evaluator never sets `readonly`, `integer`, `array` or `trace`;
any other flag set rejects the attribute transforms rather than
claiming a scalar declaration. Unset variables expand to empty
under both transforms, as in Bash.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS

/-- The attribute flags this layer can record. `export` is the only
flag the evaluator sets; the rest exist so that an unknown or
unmodelled flag set can be recognised and rejected, never silently
reported as a plain scalar. -/
inductive VarAttr where
  | export | readonly | integer | array | trace
  deriving DecidableEq, Repr

/-- The attribute flags recorded for one variable. -/
abbrev AttrSet := List VarAttr

/-- The attribute table: ordered name ↦ flags bindings, first
occurrence wins on lookup, mirroring `Env`. -/
abbrev VarAttrs := List (String × AttrSet)

/-- Look up the flags recorded for `name`, or `none` when the
variable has no recorded attributes (a local variable). -/
def VarAttrs.lookup : VarAttrs → String → Option AttrSet
  | [], _ => none
  | (k, flags) :: rest, n => if k = n then some flags else VarAttrs.lookup rest n

/-- Record `flags` for `name`, in place when already present. -/
def VarAttrs.set : VarAttrs → String → AttrSet → VarAttrs
  | [], n, flags => [(n, flags)]
  | (k, flags') :: rest, n, flags =>
    if k = n then (k, flags) :: rest else (k, flags') :: VarAttrs.set rest n flags

/-- Forget `name`, as `unset` does. -/
def VarAttrs.erase : VarAttrs → String → VarAttrs
  | [], _ => []
  | (k, flags) :: rest, n => if k = n then rest else (k, flags) :: VarAttrs.erase rest n

/-- The flags that change nothing about the scalar transforms:
empty (a plain local variable), or exactly `{export}`. -/
def scalarAttrOk : AttrSet → Bool
  | [] => true
  | [VarAttr.export] => true
  | _ => false

/-- Whether `flags` says the variable is exported. -/
def attrIsExport (flags : AttrSet) : Bool := flags.contains VarAttr.export

/-- The `@a` flag letters for a modelled scalar attribute set, in
Bash's printed order: `x` for exported, nothing for a plain local.
Any other flag rejects with `none`. -/
def attrLetters : AttrSet → Option (List UInt8)
  | [] => some []
  | [VarAttr.export] => some [120]
  | _ => none

/-- The `@A` declaration text for a named scalar variable, or `none`
when the flags are not a modelled scalar set. The value is quoted
with the same `quoteBytesUtf8` as `${NAME@Q}`; an exported variable
prints as `declare -x NAME=…` and a plain one as `NAME=…`. -/
def attrDecl (name : String) (flags : AttrSet) (value : String) : Option (List UInt8) :=
  if scalarAttrOk flags then
    some ((if attrIsExport flags then "declare -x ".toUTF8.toList else [])
      ++ name.toUTF8.toList ++ [61] ++ quoteBytesUtf8 value.toUTF8.toList)
  else none

/-- Expand `${NAME@A}` / `${NAME@a}` for a named scalar variable.
An unset variable expands to empty under both transforms (Bash
prints nothing for a variable with no value). A set variable with
no recorded flags is local; a recorded flag set outside the scalar
fragment rejects. -/
def expandAttrTransform (attrs : VarAttrs) (env : Env) (name : String)
    (t : Transform) : Option (List UInt8) :=
  match Env.lookup env name with
  | none => some []
  | some value =>
    match VarAttrs.lookup attrs name with
    | none =>
      match t with
      | .assignment => attrDecl name [] value
      | .attributes => some []
      | _ => none
    | some flags =>
      match t with
      | .assignment => attrDecl name flags value
      | .attributes => attrLetters flags
      | _ => none

/-- Project the tracked state into the environment a child process
receives: exported bindings only, in first-binding order. Bindings
with no recorded attributes are local and are dropped. -/
def exportedEnv (attrs : VarAttrs) (env : Env) : Env :=
  env.filter fun kv =>
    match VarAttrs.lookup attrs kv.1 with
    | some flags => attrIsExport flags
    | none => false

end BashLean.Semantics
