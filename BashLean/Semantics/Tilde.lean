import BashLean.Semantics.WEnv

/-!
# Tilde prefixes

The statically determined tilde fragment: `~` reads `HOME`, `~+`
reads `PWD` and `~-` reads `OLDPWD`, with the literal `~+` / `~-`
fallback when the directory variable is unset. `~` rejects when
`HOME` is unset rather than consulting a user database `Env` does
not model, and named stems (`~user`, `~+x`, `~-foo`, `~.`) reject.
This matches the here-string `tildeValue` rules in
`BashLean.Semantics.Heredoc`; `expandPart` dispatches `.tilde`
parts here.
-/

namespace BashLean.Semantics

open BashLean.OS BashLean.Semantics

/-- Expand a tilde prefix `~stem`. The empty stem is the home
directory: `HOME` when set, and `none` when unset, rather than a
user-database lookup `Env` does not model. `~+` is the current
directory and `~-` the previous one, read from `PWD` and `OLDPWD`;
when the directory variable is unset, Bash leaves the literal
`~+` / `~-` spelling, which is kept here. A named stem (`~user`,
`~+x`, `~-foo`, `~.`) needs the user database and rejects with
`none`. The expansion is the directory alone: the parser leaves
the following `/...` as a separate literal part, and a `~` produced
by a parameter value or quote is never a `.tilde` part, so it is
never expanded. -/
def expandTilde (ctx : WEnv) (stem : ByteArray) : Option (List UInt8) :=
  if stem.isEmpty then
    match Env.lookup ctx.env "HOME" with
    | some home => some home.toUTF8.toList
    | none => none
  else if stem == "+".toUTF8 then some ((Env.lookup ctx.env "PWD").getD "~+").toUTF8.toList
  else if stem == "-".toUTF8 then some ((Env.lookup ctx.env "OLDPWD").getD "~-").toUTF8.toList
  else none

end BashLean.Semantics
