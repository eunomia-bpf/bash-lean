# bash-lean

Executable Lean 4 definitions and proofs for GNU Bash 5.2, POSIX shell and
the Linux environment in which shell commands run. The project uses Lean
4.35.0 with no external Lake packages.

## Quickstart

With the toolchain in [lean-toolchain](lean-toolchain) installed, build the
library and parse a shell command.

```sh
lake build
.lake/build/bin/bashlean-parse -c 'echo "$HOME" >out 2>&1'
lake env lean tests/OS.lean
lake exe bashlean-axioms
lake exe bashlean-selftest
```

## Implemented

- **Shell syntax and parser**. Byte spans retain source spelling. The
  incremental parser supports alias contexts, quoting, expansion syntax,
  here-documents, redirections and compound commands. The CLI parses
  input without running it.
- **Filesystem and processes**. The in-tree POSIX filesystem library
  includes executable syscall semantics, invariant proofs and the
  `posix-oracle` CLI. Shell-facing requests use the same filesystem for
  path resolution, permissions, descriptor operations, fork, pipes and
  image loading. See the OS documentation for examples,
  theorem premises and scope.
- **Startup and external effects**. The snapshot precondition covers
  writable search directories and selected environment hooks. Contracts
  are keyed by executable identity. Unknown images allow arbitrary effects.

The [syntax comparison](docs/parser.md) agreed with GNU Bash 5.2.37
`-n` on 12,460 of 12,460 inputs across Smoosh, H2 2026, Oils and GNU
Bash. Both accepted 11,556 and rejected 904. The comparison measures
syntax acceptance only. The [verification guide](docs/verification.md)
describes the separate Linux filesystem comparisons and proof audits.

## Roadmap

Shell expansion and evaluation, the `bashlean-eval` executable and
end-to-end comparisons of exit status, output and filesystem effects
are planned. No shell execution pass rate is reported here.
The [architecture](docs/architecture.md) describes the intended interface
for downstream projects such as [proofbox](https://github.com/eunomia-bpf/proofbox).

## Contributing and license

See the [contribution guide](CONTRIBUTING.md), [code of conduct](CODE_OF_CONDUCT.md)
and [security policy](SECURITY.md).

The project uses [Apache-2.0](LICENSE). The adapted filesystem library and
oracle from [LW-54/lean-posixfs](https://github.com/LW-54/lean-posixfs) retain
their MIT license. See [NOTICE](NOTICE) for the license text and SibylFS
attribution.
