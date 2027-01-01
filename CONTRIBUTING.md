# Contributing

## Development setup

- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (pinned in `lean-toolchain`).
- GNU Bash 5.2+ and Python 3.9+ for differential tests.

## Build and verify

```sh
lake build
lake exe bashlean-axioms
lake exe bashlean-selftest
python3 tests/checks/check_proofs.py
python3 tests/checks/check_lines.py
python3 .github/scripts/check_pr_template.py --body-file pr-body.md
```

## Rules

- Keep the dependency graph empty (`lake-manifest.json` has `"packages": []`).
- No `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or `bv_decide` in
  verified modules. Only `BashLean/Audit/AxiomSelftest.lean` may declare an
  axiom, and it must not be imported by `BashLean.lean`.
- Only `{propext, Classical.choice, Quot.sound}` may be used by proofs.
- Make small, focused commits on a feature branch and open a pull request
  against `main`.
- Fill in every section of `.github/pull_request_template.md`.
- Do not commit `build/` or `.lake/` outputs.
