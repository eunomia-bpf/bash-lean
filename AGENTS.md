# Agent guidance

This file aligns with [CONTRIBUTING.md](CONTRIBUTING.md). It adds one
reminder about task granularity; everything else lives in
`CONTRIBUTING.md`, [DECISIONS.md](DECISIONS.md) and
[docs/REQUIREMENTS_ALLOWLIST.md](docs/REQUIREMENTS_ALLOWLIST.md).

## Keep tasks cohesive: complete vertical slices

Deliver a complete vertical slice in one pull request: the semantics, its
proofs, and the tests that exercise them, together. Do not over-split
work into tiny micro-PRs or one-flag-at-a-time patches. If a change adds
semantics without its proofs and tests, or adds proofs for semantics
that are not in the tree, the slice is not done.

Bundle related semantics, proofs, and tests into a single PR. Split
only along real boundaries — a separate module, a separate requirement,
or a separately reviewable behavior — never by lemma, flag, or
mechanical step.

## Build and verify

```sh
lake build
lake env lean tests/OS.lean
lake exe bashlean-axioms
lake exe bashlean-selftest
python3 tests/checks/check_proofs.py
python3 tests/checks/check_lines.py
python3 .github/scripts/check_pr_template.py --body-file pr-body.md
```

## Rules

- Lean 4 toolchain pinned in `lean-toolchain`; no external Lake
  packages (`lake-manifest.json` has `"packages": []`).
- No `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or
  `bv_decide` in verified modules. The only exception is
  `BashLean/Audit/AxiomSelftest.lean`, which is not imported by
  `BashLean.lean`.
- Proofs may use only `{propext, Classical.choice, Quot.sound}`.
- Work on a feature branch and open a pull request against `main`.
  Fill in every section of `.github/pull_request_template.md` and cite
  at least one allowlisted requirement ID from
  [docs/REQUIREMENTS_ALLOWLIST.md](docs/REQUIREMENTS_ALLOWLIST.md).
  Leave the merge to another maintainer.
- Do not commit `build/` or `.lake/` outputs.
