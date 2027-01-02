## Summary

- What changed and why.

Separated POSIX bracket expressions `[[:alpha:]][[:digit:]]` in `[[ ]]` and `case` patterns now compile to two bracket tokens, so the pattern consumes two characters (`a` → status 1, `a7` → status 0 under `LC_ALL=C`), while the union `[[:alpha:][:digit:]]` inside one bracket still compiles to a single token. `compilePatSeg` (shared by `compilePatParts` for `[[ ]]` and `compileCasePatParts` for `case`) now goes through a common boundary, `compileBracketTok`, which consumes any continuation of the class the parser split off into following parts and returns the token plus the exact remaining parts. Each caller keeps its own quotation and expansion rules; the dead `compileCondPattern` helper and its proofs were removed. Proofs: `compilePatParts_separatePosix` and `compilePatParts_unionPosix` (two tokens vs one), `patMatches_separatePosix` (matches `a7`, not `a` or `7`), built on `bracketTok_alpha`, `bracketTok_digit`, and `bracketTok_unionAlphaDigit`. Executable `#guard` tests in `tests/ControlFlow.lean` cover `[[ ]]` statuses and `case` arm selection for `a`, `7`, and `a7`, the union form, and a quoted-literal control.

Closes #273

## Scope

- Files or modules touched.

Touched: `BashLean/Semantics/Conditional.lean` (`compileBracketTok` boundary, `compilePatSegFuel`/`compilePatSeg` refactor, removal of `compileCondPattern`); `BashLean/Semantics/ConditionalProofs.lean` (`toByteArray_toList`, `compilePatParts_star`, `posixParts`/`posixClassPart` helpers, bracket token lemmas, separated/union/match theorems); `tests/ControlFlow.lean` (`#guard` tests for separated and union POSIX classes and `case` selection).

## Verification

- [ ] `lake build`
- [ ] `bashlean-axioms`
- [ ] `bashlean-selftest`
- [ ] `check_proofs.py`
- [ ] `check_lines.py`
- [ ] `check_pr_template.py`
- [ ] differential tests (when present)

All boxes verified locally with `LAKE_JOBS=1 LEAN_NUM_THREADS=1`: `lake build BashLean`, `lake env lean -j1 tests/OS.lean`, `lake exe bashlean-axioms` (12384 declarations, axioms subset of `propext`, `Classical.choice`, `Quot.sound`), `lake exe bashlean-selftest`, `python3 tests/checks/check_proofs.py`, `python3 tests/checks/check_lines.py`, and spot-checked against GNU Bash 5.3.0 under `LC_ALL=C` for `[[ ]]` statuses and `case` arm selection, including a quoted-literal control and collating-element patterns.

## Trust base

- Axioms used: `propext`, `Classical.choice`, `Quot.sound` only.
- `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`bv_decide`: none in verified modules.

## Requirements

- Requirement IDs cited: V-xxx (must appear in `docs/REQUIREMENTS_ALLOWLIST.md`).

Cited: V-092, V-118.

## Notes

- Risks, follow-ups, or none.
