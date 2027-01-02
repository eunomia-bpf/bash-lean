## Summary

- What changed and why.

- Expand glob patterns (`*`, `?`, bracket classes) in `${NAME#pat}`, `${NAME##pat}`, `${NAME%pat}`, `${NAME%%pat}`, `${NAME/pat/repl}`, `${NAME//pat/repl}`, `${NAME/#pat/repl}` and `${NAME/%pat/repl}` in `StaticWord`, replacing the previous literal-only engine that rejected every glob, quoted, escaped or empty pattern. Closes #135.
- New pure matcher module `BashLean.Semantics.GlobPattern`: fuel-bounded full-subject matching, shortest/longest prefix and suffix scans, leftmost-longest find, and non-overlapping replacement with a `ReplPiece` representation so an unquoted `&` (in the operand or an unquoted expansion) splices the matched text per match while quoted/escaped `&` stays literal. Patterns compile through the existing `compilePattern` (unquoted literal bytes and unquoted expansions are re-read as glob syntax; quoted and escaped metacharacters stay literal; extglobs stay rejected). An empty compiled pattern is the identity for non-anchored replacement and inserts at the edge for anchored replacement; removal with an empty pattern removes nothing.
- Proofs in `BashLean.Semantics.GlobPatternProofs` (a literal pattern matches only its own byte list; a bare `*` matches everything; the shortest-prefix scan finds a present literal prefix) and `StaticWordProofs` rewritten onto `compilePattern` / `compileReplacement` characterizations, including indirect removal and replacement.

## Scope

- Files or modules touched.

- `BashLean/Semantics/GlobPattern.lean` (new): pure glob matcher, removal, replacement.
- `BashLean/Semantics/GlobPatternProofs.lean` (new): matcher lemmas.
- `BashLean/Semantics/StaticWord.lean`: `expandRemove` / `expandReplace` through the glob engine; `compileReplacement` / `compileReplacementParts` / `splitMatched`; `compilePattern` re-reads unquoted literal bytes as glob syntax.
- `BashLean/Semantics/StaticWordProofs.lean`: literal-helper theorems replaced by glob-based characterizations.
- `BashLean.lean`: imports for the two new modules.
- `tests/Redirection.lean`: guards updated to glob semantics plus shortest/longest, bracket, anchored, `&`, and unquoted-expansion coverage.
- `tests/differential/test_word_expansion.py`: stale "not static" comments replaced by glob cases matching the Lean guards.

## Verification

- [ ] `lake build`
- [ ] `bashlean-axioms`
- [ ] `bashlean-selftest`
- [ ] `check_proofs.py`
- [ ] `check_lines.py`
- [ ] `check_pr_template.py`
- [ ] differential tests (when present)

- [x] `lake build`
- [x] `bashlean-axioms`
- [x] `bashlean-selftest`
- [x] `check_proofs.py`
- [x] `check_lines.py`
- [x] `check_pr_template.py`
- [x] differential tests (when present)

Run locally with `LAKE_JOBS=1 LEAN_NUM_THREADS=1`: `lake build BashLean`, `lake env lean -j1 tests/OS.lean`, `lake env lean -j1 tests/Redirection.lean`, `lake exe bashlean-axioms`, `lake exe bashlean-selftest`, `python3 tests/checks/check_proofs.py`, `python3 tests/checks/check_lines.py`. Probe values were checked against GNU Bash 5.3.0 (project target 5.2.37 semantics).

## Trust base

- Axioms used: `propext`, `Classical.choice`, `Quot.sound` only.
- `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`bv_decide`: none in verified modules.

## Requirements

- Requirement IDs cited: V-xxx (must appear in `docs/REQUIREMENTS_ALLOWLIST.md`).

- Requirement IDs cited: V-067, V-092, V-094, V-118 (all in `docs/REQUIREMENTS_ALLOWLIST.md`).

## Notes

- Risks, follow-ups, or none.

- The matcher is byte-wise and leftmost-longest for replacement, shortest for `#` / `%` and longest for `##` / `%%` and anchored replacement, matching the probed Bash behavior.
- Backslash handling inside bytes from unquoted expansions and replacement expansions follows the probed Bash 5.3.0 behavior for the cases covered by the guards; no new worktree, clone, or second build output was created.
