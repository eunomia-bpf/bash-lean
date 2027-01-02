import BashLean.OS.Env
import BashLean.Semantics.StaticWord

/-! # The `unset` builtin

The `unset` builtin of Bash 5.2, over the shell environment only.
No function definition is modelled in this layer, so `-f` deletes
nothing; its only observable effects are the option parsing, the
`-v`/`-f` conflict and the validation of names under `-v`.

Option parsing stops at the first name. Before it, `--` ends option
parsing, `-v`, `-f` and `-n` may be combined in any order, and a
cluster containing any other character is a usage error (status 2)
that processes no name. After the first name every argument is a
name, including `-v`, `-f`, `-n` and `--`. A `-v`/`-f` combination
reports status 1 and processes no name; `-n` suppresses variable
deletion, so in `-n` or `-f` mode the environment is left alone and
the status is always `0`.

Otherwise each name is processed in order. A valid identifier is
deleted from the environment. In `-v` mode an invalid identifier
sets the status to `1` but processing continues; in the default
mode invalid identifiers are silently ignored. Deleting a name that
is not set is a no-op.

The prefix-assignment handling lives in `ControlFlow.evalSimple`:
`unset` runs in the prefix environment and the prefix names are
restored afterwards, as for `let`.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- The result of scanning `unset`'s option prefix: the `-v`, `-f`
and `-n` flags seen so far, whether `--` ended option parsing, and
the remaining arguments. -/
structure UnsetOpts where
  varMode : Bool := false
  funcMode : Bool := false
  noUnset : Bool := false
deriving DecidableEq, Repr

/-- Whether an option cluster is only `-v`, `-f` and `-n`
characters. -/
def unsetClusterOk : List Char → Bool
  | [] => true
  | c :: cs => (c == 'v' || c == 'f' || c == 'n') && unsetClusterOk cs

/-- Fold one option cluster into the flags seen so far. The caller
checks `unsetClusterOk` first, so only `-v`, `-f` and `-n` occur. -/
def unsetOptsCluster (opts : UnsetOpts) : List Char → UnsetOpts
  | [] => opts
  | c :: cs =>
      let opts' := { opts with
        varMode := opts.varMode || c == 'v',
        funcMode := opts.funcMode || c == 'f',
        noUnset := opts.noUnset || c == 'n' }
      unsetOptsCluster opts' cs

/-- Is `a` an option cluster: a `-` followed by at least one
character? -/
def unsetIsCluster (a : String) : Bool :=
  a.length ≥ 2 && a.toList.head? == some '-'

/-- Scan `unset`'s option prefix. Returns `none` on a usage error
(a cluster with an unknown option character). -/
def unsetOpts : UnsetOpts → List String → Option (UnsetOpts × List String)
  | opts, [] => some (opts, [])
  | opts, ("--" :: rest) => some (opts, rest)
  | opts, (a :: rest) =>
      if unsetIsCluster a then
        let chars := a.toList.drop 1
        if unsetClusterOk chars then unsetOpts (unsetOptsCluster opts chars) rest
        else none
      else some (opts, a :: rest)

/-- Process one `unset` name in `opts` mode, threading the
environment and the status. A valid identifier is deleted unless
`-n` or `-f` mode suppresses deletion. -/
def unsetName (opts : UnsetOpts) (env : Env) (st : UInt8) (name : String) :
    Env × UInt8 :=
  if isVarName name then
    if opts.noUnset || opts.funcMode then (env, st)
    else (Env.delete env name, st)
  else if opts.varMode then (env, 1) else (env, st)

/-- Process every `unset` name in order, keeping the environment
and status reached at each name. -/
def unsetNames (opts : UnsetOpts) (env : Env) (st : UInt8) :
    List String → Env × UInt8
  | [] => (env, st)
  | name :: rest =>
      let (env', st') := unsetName opts env st name
      unsetNames opts env' st' rest

/-- Run `unset`'s arguments on `env`, returning the status and the
environment afterwards. -/
def evalUnset (env : Env) (args : List String) : UInt8 × Env :=
  match unsetOpts {} args with
  | none => (2, env)
  | some (opts, names) =>
      if opts.varMode && opts.funcMode then (1, env)
      else
        let (env', st) := unsetNames opts env 0 names
        (st, env')

end BashLean.Semantics
