import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# All-elements expansion of a scalar

The scalar side of the `${NAME[@]}` / `${NAME[*]}` family. `Env` models
every variable as a single string, so a named variable is a one-element
array when it is set — including when it is set to the empty string —
and an empty array when it is unset. On that reading Bash 5.2 gives:

* `${NAME[@]}`, `${NAME[*]}` the value itself; `@` and `*` join one
  element with nothing;
* `${#NAME[@]}`, `${#NAME[*]}` `1` when set and `0` when unset;
* `${!NAME[@]}`, `${!NAME[*]}` the index `0` when set and the empty
  string when unset; `@` joins with a space, `*` with the first
  character of `IFS` (a space when `IFS` is unset, no separator when
  `IFS` is set and empty).

Indexed subscripts (`${NAME[0]}`, `${NAME[-1]}`), numeric subscripts
that do not read as an integer, and other operators applied to a
subscripted parameter are not part of this fragment and reject with
`none`, as do positional and special parameters. The same join rule is
used for the `@` and `*` forms of the prefix name lists, so
`allElementsSeparator` is the single source for it.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The separator joining an all-elements result: a space for `@`, and
for `*` the first character of `IFS` when `IFS` is set and nonempty, a
space when `IFS` is unset, and no separator when `IFS` is set and
empty. -/
def allElementsSeparator (env : Env) : AllElements → List UInt8
  | .at => [32]
  | .star =>
    match Env.lookup env "IFS" with
    | none => [32]
    | some "" => []
    | some v => match v.toList with
      | [] => []
      | c :: _ => c.toNat.toUInt8 :: []

/-- Expand `${NAME[@]}` and `${NAME[*]}` for a named variable with no
subscript operator: the value when set, empty when unset. -/
def expandAllElements : Env → Parameter (List WordPart) → AllElements →
    Option (List UInt8)
  | env, .variable name none, _ =>
    match String.fromUTF8? name with
    | some n => some (Option.getD ((Env.lookup env n).map (fun s => s.toUTF8.toList)) [])
    | none => none
  | _, _, _ => none

/-- Expand `${#NAME[@]}` and `${#NAME[*]}`: `1` when the variable is
set, `0` when it is unset. -/
def expandAllElementsLength : Env → Parameter (List WordPart) → AllElements →
    Option (List UInt8)
  | env, .variable name none, _ =>
    match String.fromUTF8? name with
    | some n =>
      match Env.lookup env n with
      | some _ => some "1".toUTF8.toList
      | none => some "0".toUTF8.toList
    | none => none
  | _, _, _ => none

/-- Expand `${!NAME[@]}` and `${!NAME[*]}`: the index `0` when the
variable is set, empty when it is unset. -/
def expandAllElementsIndices : Env → ByteArray → AllElements →
    Option (List UInt8)
  | env, name, mode =>
    match String.fromUTF8? name with
    | some n =>
      match Env.lookup env n with
      | some _ => some (List.intercalate (allElementsSeparator env mode) [[48]])
      | none => some []
    | none => none

end BashLean.Semantics
