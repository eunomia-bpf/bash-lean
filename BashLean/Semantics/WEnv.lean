import BashLean.OS.Env

/-!
# Word-expansion context

The expansion context: the scalar environment plus the shell's
positional parameters. `Env` is the `environ` handed to `execve`,
so positional parameters must not live in it: they are shell
state, not the process environment.
-/

namespace BashLean.Semantics

open BashLean.OS

structure WEnv where
  env : Env := []
  params : List String := []
deriving DecidableEq, Repr

/-- An `Env` used as an expansion context has no positional parameters,
as when a word expands outside the shell state. -/
instance : Coe Env WEnv := ⟨fun env => ⟨env, []⟩⟩

end BashLean.Semantics
