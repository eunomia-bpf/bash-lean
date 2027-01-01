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

## Submitting a change

Describe the change and its limits, add focused tests and cite the applicable
IDs from [the requirements allowlist](docs/REQUIREMENTS_ALLOWLIST.md).
Keep verbatim entries intact. The PR body check operates on the text
submitted for review. Leave the merge to another maintainer.

For the executable examples, run the same checks as CI after building.

```sh
lake env lean tests/OS.lean
python3 tests/differential/test_posix_oracle.py
lake env lean tests/Syntax.lean
lake env lean tests/Parser.lean
python3 tests/parser/test_cli.py
```

## Licensing and provenance

Section 5 of the [Apache License 2.0](LICENSE) applies to contributions
intentionally submitted for inclusion unless explicitly stated otherwise.
Review the [Developer Certificate of Origin 1.1](https://developercertificate.org/)
before using `git commit -s` to certify the origin of your contribution.

For compatible third-party Lean sources, copy the required modules directly
into the tree. Retain the upstream copyright, SPDX license identifier and
applicable notices on adapted files. Record the source URL, upstream revision,
changes, license text and inherited attributions in [NOTICE](NOTICE).
Keep external Lake packages and submodules out of the build. Import verified
modules from the audited library and split files over 800 lines at module
boundaries. Include the provenance and verification results in the PR.
