import BashLean.Parser.Parser
import BashLean.OS.Env

/-!
# Tilde prefixes

The `~`, `~+` and `~-` prefixes of `BashLean.Semantics.StaticWord`.
`Env` models every variable as a single string, so the home, working
and previous directories come from the scalar environment. Named
stems need a user database `Env` does not model and reject.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS

/-- Expand a tilde prefix. An empty stem expands to `HOME`; when
`HOME` is unset Bash falls back to a user-database lookup `Env` does
not model, so the word is rejected rather than approximated. `+`
expands to `PWD` and `-` to `OLDPWD`, falling back to the literal
`~+` / `~-` when the directory variable is unset, as the here-string
model does. Any other stem names a user and is rejected. -/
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
