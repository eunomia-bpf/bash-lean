import BashLean.OS.Env
import BashLean.Semantics.StaticWord

namespace BashLean.Semantics

open BashLean.OS

/-- Split an `unset` option word `-vfn...` into the flags it sets,
or `none` when it is not a cluster of `v`, `f` and `n` letters. -/
def unsetOptFlags : String → Option (Bool × Bool × Bool)
  | s =>
    match String.toList s with
    | '-' :: cs =>
      cs.foldl (fun acc c =>
        match acc with
        | none => none
        | some (v, f, n) =>
          if c == 'v' then some (true, f, n)
          else if c == 'f' then some (v, true, n)
          else if c == 'n' then some (v, f, true)
          else none) (some (false, false, false))
    | _ => none

/-- Consume the option words of an `unset` invocation: option words
are clusters of `-v`, `-f` and `-n` before the first name, and a
lone `--` ends the options. A word starting with `-` of length at
least two that is not such a cluster is a usage error (`none`); a
lone `-` or a word not starting with `-` is a name, after which
every word is a name, including a second `--`. -/
def unsetOptions : List String → Option (Bool × Bool × Bool) × List String
  | [] => (some (false, false, false), [])
  | "--" :: rest => (some (false, false, false), rest)
  | (w :: rest) =>
    if w.toList.head? == some '-' && w.length ≥ 2 then
      match unsetOptFlags w with
      | some (v, f, n) =>
        match unsetOptions rest with
        | (some (v', f', n'), names) => (some (v || v', f || f', n || n'), names)
        | (none, names) => (none, names)
      | none => (none, w :: rest)
    else
      (some (false, false, false), w :: rest)

/-- Run `unset` over `env`, deleting the names Bash 5.2 deletes and
reporting the status it reports: `2` when an option word is not a
`-v`/`-f`/`-n` cluster or when both `-v` and `-f` are given, `1`
when a variable deletion is requested and a name is not a valid
identifier, and `0` otherwise. `-f` and `-n` leave variables
untouched; in default mode invalid names are ignored. Deletion
runs in argument order over the whole name list. -/
def evalUnset (env : Env) (args : List String) : UInt8 × Env :=
  match unsetOptions args with
  | (none, _) => (2, env)
  | (some (v, f, n), names) =>
    if v && f then (1, env)
    else
      names.foldl (fun (st, env) name =>
        if v && !n && isVarName name then (st, Env.delete env name)
        else if v && !n then (1, env)
        else if v && n then (if isVarName name then st else 1, env)
        else if n then (st, env)
        else (st, if isVarName name then Env.delete env name else env))
        (0, env)

end BashLean.Semantics
