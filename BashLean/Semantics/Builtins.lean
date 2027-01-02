/-! # Names of Bash 5.2 builtins

Bash runs a builtin before it searches `PATH`. The evaluator models a few
builtins. It must reject the others, because a failed `PATH` search would
report status 127 for them. -/

namespace BashLean.Semantics

/-- The builtins of Bash 5.2 (`enable -a`) that the evaluator does not model. -/
def unmodelledBuiltins : List String :=
  [".", "[", "alias", "bg", "bind", "break", "builtin", "caller", "cd", "command", "compgen",
    "complete", "compopt", "continue", "declare", "dirs", "disown", "echo", "enable", "eval",
    "exec", "export", "fc", "fg", "getopts", "hash", "help", "history", "jobs", "kill", "let",
    "local", "logout", "mapfile", "popd", "printf", "pushd", "pwd", "read", "readarray",
    "readonly", "return", "set", "shift", "shopt", "source", "suspend", "test", "times", "trap",
    "type", "typeset", "ulimit", "umask", "unalias", "unset", "wait"]

end BashLean.Semantics
