import BashLean.OS.Env
import BashLean.Semantics.StaticWord

/-! # The `unset` builtin

`unset` removes variables from the shell environment. Only variables
are modelled: `Env` has no function table, so `-f` never deletes
anything and `-v` / `-f` together is the usage conflict Bash 5.2
reports. The option scan stops at the first name (or at a bare `-`,
which is itself a name); `--` after a name is a name too, while a
leading `--` ends option parsing. A cluster containing any character
other than `v`, `f` or `n` is a usage error: status `2`, and no name
is processed. With `-v`, every name is checked and an invalid
identifier sets status `1` while processing continues; without `-v`,
valid names are deleted and invalid ones are ignored, and `-f` or
`-n` leave variables untouched. No arguments delete nothing and
succeed. -/

namespace BashLean.Semantics

open BashLean.OS

/-- The options parsed from a leading run of `unset` arguments. -/
structure UnsetOptions where
  vars : Bool
  funcs : Bool
  noUnset : Bool
deriving Repr, DecidableEq

/-- Collect the flags of one option cluster (the characters after
the leading `-`). Returns `none` for a character that is not `v`,
`f` or `n`. -/
def unsetCluster : UnsetOptions → List Char → Option UnsetOptions
  | opts, [] => some opts
  | opts, c :: cs =>
    if c == 'v' then unsetCluster { opts with vars := true } cs
    else if c == 'f' then unsetCluster { opts with funcs := true } cs
    else if c == 'n' then unsetCluster { opts with noUnset := true } cs
    else none

/-- Scan leading option clusters, stopping at the first name, at a
bare `-`, or at a leading `--`. The first non-option argument (if
any) and the rest are returned as the names. `none` is a usage
error from an invalid cluster character. -/
def unsetScan : UnsetOptions → List String → Option (UnsetOptions × List String)
  | opts, [] => some (opts, [])
  | opts, "--" :: rest => some (opts, rest)
  | opts, a :: rest =>
    if a.length ≥ 2 && String.Pos.Raw.get? a 0 == some '-' then
      match unsetCluster opts a.toList.tail with
      | none => none
      | some opts' => unsetScan opts' rest
    else some (opts, a :: rest)

/-- Process one name in `-v` mode: a valid name is deleted, an
invalid one sets status `1`. -/
def unsetOneVar (env : Env) (name : String) : UInt8 × Env :=
  if isVarName name then (0, Env.delete env name) else (1, env)

/-- Process names in `-v` mode, threading the environment and the
worst status seen so far. -/
def unsetVarNames : UInt8 → Env → List String → UInt8 × Env
  | st, env, [] => (st, env)
  | st, env, name :: rest =>
    let (s, env') := unsetOneVar env name
    unsetVarNames (if s == 1 then 1 else st) env' rest

/-- Delete every valid name in default mode, ignoring invalid ones
and preserving order of processing. -/
def unsetNames : Env → List String → Env
  | env, [] => env
  | env, name :: rest => unsetNames (if isVarName name then Env.delete env name else env) rest

/-- Run `unset`'s arguments against `env`, returning Bash 5.2's
status and the resulting environment. -/
def evalUnsetArgs (env : Env) (args : List String) : UInt8 × Env :=
  match unsetScan { vars := false, funcs := false, noUnset := false } args with
  | none => (2, env)
  | some (opts, names) =>
    if opts.vars && opts.funcs then (1, env)
    else if opts.noUnset then (0, env)
    else if opts.funcs then (0, env)
    else if opts.vars then unsetVarNames 0 env names
    else (0, unsetNames env names)

end BashLean.Semantics
