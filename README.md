# bash-lean

**Executable Lean 4 formal semantics of GNU Bash, POSIX shell, and the Linux OS/`libc` execution environment.**

`bash-lean` is a standalone, zero-dependency Lean 4 (`v4.35.0`, no Mathlib) formalization of the Bash shell language and the ambient Linux operating-system and `libc`/`ld.so` environment in which shell commands execute.

## Goals

1. **OS, `libc`, and `ld.so` Environment Semantics (`BashLean/OS/`)**: Model VFS paths (inodes, mounts, symlinks, working directory), process `environ`, `PATH` lookup, file-descriptor tables, pipes, and startup hooks (`LD_PRELOAD`, `LD_AUDIT`, `LD_LIBRARY_PATH`, `/etc/ld.so.preload`, `GCONV_PATH`, `LOCPATH`, `TZDIR`, `HOSTALIASES`, `BASH_ENV`, `ENV`, `BASH_FUNC_*`). Provide decidable initialization-time environment precondition verification (`checkEnvPrecondition`) with machine-checked soundness theorems so real user environments (`PATH`, virtualenvs, toolchains) can be verified without crippling functionality.
2. **POSIX 2024 + GNU Bash Syntax & Parser (`BashLean/Syntax/`, `BashLean/Parser/`)**: Structured AST and verified lexer/parser covering quoting, pipelines, lists (`;`, `&&`, `||`), redirections (`<`, `>`, `>>`, `2>&1`, `2>/dev/null`, `n>&m`), heredocs, word expansion, arithmetic, parameter expansion, command substitution, assignments, functions, and control flow (`if`, `for`, `while`, `until`, `case`).
3. **Executable Operational Semantics (`BashLean/Expand/`, `BashLean/Eval/`)**: Executable small-step/big-step semantics for shell expansion, redirections, builtins, subshells, exit codes, and external-command interface, exported via `bashlean-eval` for direct differential testing against GNU Bash 5.2 and real-world shell corpora.
4. **Effect-Abstraction & Proof Interface (`BashLean/Proofs/`)**: Reusable soundness theorems and axiom-audited proof interfaces (`BashLean.lean` compile-time meta-audit, `bashlean-axioms`, and negative selftest) designed for downstream verification frameworks such as [`proofbox`](https://github.com/eunomia-bpf/proofbox).

## Parse shell input

Build with `lake build` and run `.lake/build/bin/bashlean-parse FILE` or pipe
the input to the executable. See [the parser interface and corpus report](docs/parser.md)
for the Lean entry points, syntax comparison with Bash and current limits.

## Trust Base & Verification Discipline

- Zero external Lake dependencies (`"packages": []`), zero Mathlib.
- Zero `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or `bv_decide` in verified modules.
- Standard Lean 4 axioms only: `{propext, Classical.choice, Quot.sound}`, verified on every build by compile-time meta-audit, `bashlean-axioms`, and a negative selftest.
- Differential validation against real GNU Bash 5.2 across POSIX conformance cases and real-world shell command corpora.

## License

Apache-2.0. See [LICENSE](LICENSE).
