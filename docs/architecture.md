# Architecture

`bash-lean` is a layered executable formalization of GNU Bash, POSIX shell, and
the Linux OS/`libc` execution environment.

## Layers

1. **Audit (`BashLean/Audit/`, `BashLean.lean`)** — compile-time trust-base
   audit, standalone axiom gate executable, and negative selftest.
2. **OS (`BashLean/OS/`)** — POSIX paths and symlink resolution, VFS
   inodes, types, permissions, directories, symlinks, FD table, pipes, working
   directory; `environ`/`PATH` lookup; `libc`/`ld.so` and Bash startup hooks;
   decidable `checkEnvPrecondition` with soundness (`snapshot_sound`) and
   refinement (`evalOS_no_hijack`, `evalWorldOS_no_hijack`), paired with
   `LD_PRELOAD`/`BASH_ENV` world counterexamples.  See `docs/os-libc-model.md`.
3. **Syntax (`BashLean/Syntax/`, planned)** — complete structured AST for
   POSIX 2024 and GNU Bash.
4. **Parser (`BashLean/Parser/`, planned)** — lexer and parser with property
   tests and theorems.
5. **Semantics (`BashLean/Semantics/`, planned)** — executable expansion,
   redirections, builtins, control flow, and external-command interface,
   exposed via `bashlean-eval`.
6. **Proofs (`BashLean/Proofs/`, planned)** — effect soundness, precondition
   soundness, and downstream proof interface for
   [`proofbox`](https://github.com/eunomia-bpf/proofbox).

## Module surface

`BashLean.lean` is the library root and lists every module reachable by the
audit.

## Current modules

| Module | Purpose |
| --- | --- |
| `BashLean` | Root import surface and compile-time meta-audit |
| `BashLean.Audit.AxiomGate` | `bashlean-axioms` executable |
| `BashLean.Audit.AxiomSelftest` | negative selftest executable |
| `BashLean.OS.Path` | POSIX path normalization, symlinks, mounts |
| `BashLean.OS.Vfs` | inodes, permissions, world, FD table, `OS.run`/`OS.step`, pipes |
| `BashLean.OS.Env` | `environ`, `PATH`, startup hooks, `Contracts` |
| `BashLean.OS.Precondition` | `LiveEnvSnapshot`, world `Ready`, `checkEnvPrecondition`, `evalOS`/`evalWorldOS` |
