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
3. **Syntax (`BashLean/Syntax/`)** — structured POSIX 2024 and GNU Bash 5.2
   words, command lists, redirections and compound commands with byte spans.
4. **Parser (`BashLean/Parser/`)** — incremental command parsing, word modes,
   alias context, deferred heredocs and [syntax coverage](parser.md).
5. **Semantics (`BashLean/Semantics/`)** — executable expansion fragments,
   redirections, builtins, control flow, and the external-command interface
   over `BashLean/OS`, exposed via `bashlean-eval` (`EvalMain.lean`, running
   `parseScript` + `evalScript` from the default shell state; unmodelled
   constructs fail closed as `unsupported`).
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
| `EvalMain` | `bashlean-eval` executable: parse and evaluate a script over `BashLean/OS`, reporting the exit status |
| `BashLean.OS.Path` | POSIX path normalization, symlinks, mounts |
| `BashLean.PosixFS` | Filesystem operations, lock and crash semantics, invariant and refinement proofs |
| `BashLean.OS.Vfs` | Process world, permissions, executable identity and typed requests |
| `BashLean.OS.Pipes` | Shared pipe endpoints, buffering, blocking and EOF |
| `BashLean.OS.Step` | `OS.run`, `OS.step`, process lifecycle and external image contracts |
| `BashLean.OS.Preservation` | Filesystem well-formedness for each request |
| `BashLean.OS.Refinement` | Syscall correspondence, descriptor inheritance, image loads and startup prefixes |
| `BashLean.OS.Env` | `environ`, `PATH` and startup hooks |
| `BashLean.OS.Precondition` | `LiveEnvSnapshot`, world `Ready`, `checkEnvPrecondition`, `evalOS`/`evalWorldOS` |
| `BashLean.Syntax.Ast` | `Script`, `CommandList`, `Command`, `Word`, `Redirection` and `HereDoc` |
| `BashLean.Syntax.Properties` | Source recovery, stage counts and ordered redirection projections |
| `BashLean.Parser.Lexer` | Byte cursor, token boundaries, alias ranges and diagnostics |
| `BashLean.Parser.AnsiC` | Byte escapes in dollar-single-quoted delimiters |
| `BashLean.Parser.Words` | Word modes and structured substitutions |
| `BashLean.Parser.Redirect` | Descriptor operators and queued heredoc bodies |
| `BashLean.Parser.Command` | Simple commands, conditionals, compound forms and functions |
| `BashLean.Parser.Parser` | Lists, pipelines, public entry points and source recovery |

## Syntax and source positions

`Script` pairs source bytes with a command list. The buffer contains the
original input unless aliases rewrite it. All spans use zero-based byte
offsets in that buffer, including commands inside substitutions. Each
top-level command span covers its own spelling. Leave leading and trailing
trivia, pipeline prefixes and connecting operators between command spans.
Heredoc headers, bodies and terminators have separate ranges so the parser
can attach several bodies after reading a complete command line.

`fragmentsFrom_isSome` characterizes a successful split by ordered, disjoint
top-level spans within the buffer. `Script.fragments_lossless` proves that
the fragments recover the command sequence and every input byte. The parser
still needs to establish that the nodes describe those bytes. These results
do not measure parse coverage or execution equivalence.

Simple commands retain the interleaving of assignments, words and redirects.
`redirections_at` preserves the position of each redirect in that sequence.
Function definitions retain redirects for invocation. Arithmetic input and
conditional operands keep their quote and expansion structure for later
evaluation. Run `lake env lean tests/Syntax.lean` for executable examples.
