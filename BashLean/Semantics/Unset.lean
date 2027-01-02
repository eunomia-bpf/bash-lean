import BashLean.OS.Env
import BashLean.Semantics.StaticWord

/-! # The `unset` builtin

`unset` removes shell variables from the `Env`. Bash 5.2 parses its
options only before the first name: a `-v`, `-f` or `-n` cluster
(`-vn`, `-vf`, …) sets flags, `--` ends the options, and the first
other argument — including a lone `-` — is a name, after which every
argument is a name. A cluster containing any other character is a
usage error: status `2` and no name is processed. `-v` and `-f`
together report status `1` and process no name. With `-v`, an
invalid identifier is reported and sets status `1`, but every name
is still processed; without `-v`, invalid names are ignored.
`-n` suppresses variable deletion. Functions are outside this
layer's `Env`, so `-f` names are accepted and change nothing, and
with no `-v` a name is treated as a variable.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- Flags collected from `unset`'s leading option clusters. -/
structure UnsetOpts where
  var : Bool := false
  fun' : Bool := false
  nameOnly : Bool := false
deriving DecidableEq, Repr

/-- Is `c` a `unset` option letter? -/
def unsetOptChar (c : Char) : Bool :=
  c == 'v' || c == 'f' || c == 'n'

/-- Apply one valid option cluster (a leading `-` followed by at
least one option letter) to the flags. -/
def unsetApplyOpts (o : UnsetOpts) (cs : List Char) : UnsetOpts :=
  cs.foldl (fun o c => match c with
    | 'v' => { o with var := true }
    | 'f' => { o with fun' := true }
    | _ => { o with nameOnly := true }) o

/-- Whether an argument is an option cluster: a leading `-`
followed by at least one character. A lone `-` is a name, as in
Bash. -/
def isUnsetOption (s : String) : Bool :=
  match s.toList with
  | '-' :: _ :: _ => true
  | _ => false

/-- Scan leading options, returning the flags and the remaining
arguments. `none` on a cluster with a non-option character. -/
def scanUnsetOpts (o : UnsetOpts) : List String → Option (UnsetOpts × List String)
  | [] => some (o, [])
  | a :: rest =>
    if a = "--" then some (o, rest)
    else if isUnsetOption a then
      if (a.toList.drop 1).all unsetOptChar then
        scanUnsetOpts (unsetApplyOpts o (a.toList.drop 1)) rest
      else none
    else some (o, a :: rest)

/-- Process one `unset` name: in `-v` mode delete valid names
unless `-n` is set, and report invalid names; in the default mode
delete valid names silently and ignore invalid ones. `-f` names
change nothing: this layer has no functions. -/
def unsetOne (o : UnsetOpts) (env : Env) (name : String) : Bool × Env :=
  if o.fun' then (false, env)
  else if isVarName name then
    if o.nameOnly then (false, env) else (false, Env.delete env name)
  else if o.var then (true, env)
  else (false, env)

/-- Process every name in order, keeping the first error's status
and the environment reached by every name. -/
def unsetNames (o : UnsetOpts) : Env → List String → Bool × Env
  | env, [] => (false, env)
  | env, n :: ns =>
    let (bad, env') := unsetOne o env n
    let (bad', env'') := unsetNames o env' ns
    (bad || bad', env'')

/-- Run `unset` over the environment, returning the status and the
new environment. -/
def evalUnset (env : Env) (args : List String) : UInt8 × Env :=
  match scanUnsetOpts {} args with
  | none => (2, env)
  | some (o, names) =>
    if o.var && o.fun' then (1, env)
    else
      let (bad, env') := unsetNames o env names
      ((if bad then 1 else 0), env')

end BashLean.Semantics
