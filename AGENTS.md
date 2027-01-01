# Contributing guidance

This file complements [CONTRIBUTING.md](CONTRIBUTING.md); where the two
disagree, follow CONTRIBUTING.md for process and this file for task shape.
It records the project governance direction in V-100 and the task-granularity
reminder in V-118 (see [docs/REQUIREMENTS_ALLOWLIST.md](docs/REQUIREMENTS_ALLOWLIST.md)).

## Keep tasks cohesive: complete vertical slices

Do not split work into tiny micro-PRs or one-flag-at-a-time patches.
Deliver one complete, coherent slice per pull request — for semantics work,
that means the definition and its proofs and its tests together, in a single
PR, rather than a separate PR for each lemma, flag, or small helper.

A good slice is:

- **Self-contained.** It can be reviewed, built, and verified on its own
  with `lake build` and the checks in CONTRIBUTING.md.
- **End to end for its feature.** Semantics, proofs, and tests land
  together; a definition without its tests, or tests without the proofs
  that pin the behavior, is an unfinished slice.
- **Generic, not ad hoc.** Prefer one generic construction over a
  per-command or per-case special case. If a change only handles one
  command or one flag, check whether the same shape covers the family
  before opening the PR.

Split only when a piece is genuinely independent and reviewable alone —
for example, a separate parser concern with its own tests — not merely
because it is small. When in doubt, bundle related semantics, proofs, and
tests into the one PR.

## Project basics

- Pinned Lean 4 toolchain in `lean-toolchain`; no external Lake packages.
- No `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or `bv_decide`
  in verified modules; proofs use only `propext`, `Classical.choice`, and
  `Quot.sound`.
- Fill in every section of `.github/pull_request_template.md` and cite at
  least one allowlisted requirement ID from
  `docs/REQUIREMENTS_ALLOWLIST.md`.
- Do not commit `build/` or `.lake/` outputs.
