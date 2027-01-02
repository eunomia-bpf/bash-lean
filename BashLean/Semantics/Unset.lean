import BashLean.Semantics.StaticWord

/-! # The `unset` builtin

`unset` deletes shell variables from the `Env`. There is no function
table in this layer, so `-f` has nothing to delete; it is accepted
and leaves the environment untouched, as Bash 5.2 does for names
that are not functions. Everything else follows Bash 5.2:

- Options are scanned only before the first name. A leading `--`
  ends option scanning and is consumed; a lone `-` is a name; a
  word whose first character is not `-` is a name, and every later
  word is a name, even one shaped like an option.
- An option word is a `-` followed by one or more of `v`, `f` and
  `n`. A cluster containing any other character is a usage error:
  status `2` and no name is processed.
- `-v` together with `-f` reports status `1` and processes no name.
  `-n` suppresses deletion, so the names are still checked in `-v`
  mode but nothing is removed.
- In `-v` mode every name is processed: valid identifiers are
  deleted, and an invalid identifier sets the status to `1` while
  processing continues. In the default mode valid identifiers are
  deleted and invalid ones are ignored. `-f` and `-n` leave
  variables untouched.

The `unset` that runs in the prefix-assignment environment restores
the prefix names afterwards, as for `let`; that restoration lives
with the caller in `ControlFlow.evalSimple`. -/

namespace BashLean.Semantics

open BashLean.OS

/-- Is `s` an `unset` option word? That is, a `-` followed by one
or more characters, every one of which is `v`, `f` or `n`. -/
def unsetOptionWord (s : String) : Bool :=
  match s.toList with
  | '-' :: cs => !cs.isEmpty && cs.all (fun c => c == 'v' || c == 'f' || c == 'n')
  | _ => false

/-- The flags collected from one option word. `false` when the word
is not an option word, which the scanner never passes here. -/
def unsetOptionFlags (s : String) : Bool × Bool × Bool :=
  let cs := s.toList.drop 1
  (cs.contains 'v', cs.contains 'f', cs.contains 'n')

/-- The outcome of scanning the leading option words: the flags,
the names that follow, or a usage error. -/
inductive UnsetScan where
  | ok : Bool → Bool → Bool → List String → UnsetScan
  | usage : UnsetScan
  deriving DecidableEq, Repr

/-- Scan the leading option words of `args`. Each option word folds
its flags into the accumulated ones; a leading `--` is consumed
and ends the scan; the first word that is not an option word or
`--` ends the scan and is the first name. An option-shaped word
with a foreign character is a usage error, and no name is
processed. -/
def scanUnsetArgs : List String → Bool → Bool → Bool → UnsetScan
  | [], v, f, n => .ok v f n []
  | a :: rest, v, f, n =>
    if a == "--" then .ok v f n rest
    else if unsetOptionWord a then
      let (ov, of, on) := unsetOptionFlags a
      scanUnsetArgs rest (v || ov) (f || of) (n || on)
    else if a.toList.head? == some '-' && a.length ≥ 2 then .usage
    else .ok v f n (a :: rest)

/-- Delete the valid names in `names`, in order, starting from
`env`. Under `-v` an invalid identifier sets the status to `1`
but processing continues; in the default mode invalid identifiers
are ignored. -/
def unsetNames : List String → Bool → UInt8 → Env → UInt8 × Env
  | [], _, st, env => (st, env)
  | name :: rest, vMode, st, env =>
    if isVarName name then
      unsetNames rest vMode st (Env.delete env name)
    else if vMode then
      unsetNames rest vMode 1 env
    else
      unsetNames rest vMode st env

/-- Run `unset` over `env`. The scan runs first, so a usage error
or a `-v` with `-f` combination reports its status with `env`
untouched. `-f` and `-n` leave variables untouched; `-n` still
checks names in `-v` mode, so an invalid name reports `1`. -/
def evalUnsetArgs (env : Env) (args : List String) : UInt8 × Env :=
  match scanUnsetArgs args false false false with
  | .usage => (2, env)
  | .ok v f n names =>
    if v && f then (1, env)
    else if f || n then
      match unsetNames names v 0 env with
      | (st, _) => (st, env)
    else unsetNames names v 0 env

end BashLean.Semantics
