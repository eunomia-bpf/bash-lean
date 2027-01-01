# Verification

## 1. Zero external dependencies

`lake-manifest.json` has `"packages": []`. Only
`leanprover/lean4:v4.35.0` is required.

## 2. Trust-base audit

All declarations under `BashLean.*` reachable from `BashLean.lean` may use only
`{propext, Classical.choice, Quot.sound}`.

- Compile-time audit in `BashLean.lean` (`BashLean.auditTrustBase` via `run_cmd`).
- Runtime re-check `lake exe bashlean-axioms` over the compiled library.
- Negative selftest `lake exe bashlean-selftest` declares a bad axiom, verifies
  the audit finds it, and verifies a standard-axiom proof passes. It is not
  imported by `BashLean.lean`.

## 3. Static source checks

- `tests/checks/check_proofs.py`: forbids `sorry`, `admit`, `axiom`, `opaque`,
  `native_decide`, `bv_decide`, `unsafe` in verified modules.
- `tests/checks/check_lines.py`: per-file line cap for modular sources.
- `.github/scripts/check_pr_template.py`: required PR sections/template items.

## 4. Differential validation (later milestone)

`bashlean-eval` is compared directly against GNU Bash on exit code, stdout,
stderr, cwd, and filesystem state across POSIX conformance cases and real-world
shell commands.
