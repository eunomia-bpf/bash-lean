# Verification

## 1. Zero external dependencies

`lake-manifest.json` has `"packages": []`. Only
`leanprover/lean4:v4.35.0` is required.

## 2. Trust-base audit

Both audits include private declarations under their original namespaces.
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

## 4. Filesystem and process validation

- `lake env lean tests/OS.lean` runs the shell-facing request tests for
  descriptor ordering and reuse, inherited offsets, process changes,
  pipe buffering and errors, executable lookup and close-on-exec.
- `python3 tests/differential/test_posix_oracle.py` compares the built
  `posix-oracle` with Linux on temporary filesystem fixtures. It exercises
  binary I/O, duplicate descriptors, symlink traversal and open inodes
  across rename and unlink.

These comparisons exercise selected cases. The formal preservation and
refinement theorems concern the Lean transition relations. Full shell
execution comparisons with GNU Bash require the planned `bashlean-eval`.
