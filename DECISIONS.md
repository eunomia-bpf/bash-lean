# Decisions

Record of project-level decisions for `bash-lean`.

## D1 — Zero external Lean dependencies

`lake-manifest.json` has `"packages": []`; no Mathlib and no path/git dependencies.
Rationale: a standalone executable formalization must be reproducible and auditable
from one toolchain.

## D2 — Pinned toolchain

`lean-toolchain` pins `leanprover/lean4:v4.35.0`.

## D3 — Trust base and compile-time audit

Proofs may use only `{propext, Classical.choice, Quot.sound}`, enforced three ways:

1. `BashLean.lean` runs `BashLean.auditTrustBase` at compile time over every
   `BashLean.*` declaration reachable from the library root.
2. `bashlean-axioms` re-imports the compiled library, scans all owned
   declarations, and exits non-zero on any extra axiom.
3. `bashlean-selftest` declares a fresh bad axiom, checks that the same
   `Lean.collectAxioms` scan detects it, and checks that a standard-axiom proof
   passes. It is not imported by `BashLean.lean`.

Zero `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or `bv_decide` in
verified modules; the only exception is the selftest module.

## D4 — Governance scripts

`tests/checks/check_proofs.py` forbids untrusted proof escapes in verified Lean
sources; `tests/checks/check_lines.py` enforces a per-file line cap;
`.github/scripts/check_pr_template.py` enforces the pull-request template.

## D6 — Allowlisted requirement citations

Every PR body cites at least one allowlisted requirement ID from
`docs/REQUIREMENTS_ALLOWLIST.md`; `.github/scripts/check_pr_template.py`
rejects unknown IDs and PRs without citations.

## D5 — Model the real OS environment

The OS model tracks VFS paths, `environ`, `PATH`, file descriptors, pipes, and
`libc`/`ld.so` and Bash startup hooks, plus a decidable init-time environment
precondition with a machine-checked soundness theorem. Rationale: real user
environments must run with full functionality; no `env_clear()` and no
hardcoded `/usr/bin/*` stripping.
