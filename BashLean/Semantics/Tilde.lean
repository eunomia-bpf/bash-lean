import BashLean.OS.Env

/-!
# Tilde prefix expansion

Tilde prefixes `~`, `~+` and `~-` resolved from `HOME`, `PWD` and
`OLDPWD`. An empty stem expands to `HOME`; when `HOME` is unset Bash
falls back to a user-database lookup `Env` does not model, so the word
is rejected rather than approximated. `+` expands to `PWD` and `-` to
`OLDPWD`, falling back to the literal `~+` / `~-` when the directory
variable is unset, as the here-string model does. Any other stem names
a user and is rejected.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- Expand a tilde prefix. -/
def expandTilde (env : Env) (stem : ByteArray) : Option (List UInt8) :=
  if stem.isEmpty then
    match Env.lookup env "HOME" with
    | some home => some home.toUTF8.toList
    | none => none
  else if stem == "+".toUTF8 then
    some ((Env.lookup env "PWD").getD "~+").toUTF8.toList
  else if stem == "-".toUTF8 then
    some ((Env.lookup env "OLDPWD").getD "~-").toUTF8.toList
  else none

end BashLean.Semantics
