# Security policy

## Scope

`bash-lean` is a formalization and executable model of GNU Bash, POSIX shell,
and the Linux OS/`libc` execution environment: VFS paths, permissions,
`environ`, `PATH`, file descriptors, pipes, and loader/Bash startup hooks.

## Trust base

The executable trust base is `leanprover/lean4:v4.35.0` with only the three
standard axioms `{propext, Classical.choice, Quot.sound}`, enforced by
compile-time audit, `bashlean-axioms`, and the negative selftest.

## Reporting

Report suspected defects through GitHub issues on `eunomia-bpf/bash-lean` with a
minimal reproducer where possible. Do not include secrets.
