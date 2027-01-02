## Summary

- What changed and why.
  An empty pattern is now the identity in `StaticWord` instead of
  rejecting with `none`, matching GNU Bash 5.2:
  `${NAME#}`, `${NAME##}`, `${NAME%}` and `${NAME%%}` leave the
  value unchanged; `${NAME/}`, `${NAME//}`, `${NAME/#}` and
  `${NAME/%}` leave it unchanged, except the anchored forms with a
  literal replacement insert the replacement at the start or end;
  `${NAME^pat}` / `${NAME,pat}` / `${NAME~pat}` with an empty
  pattern leave the value unchanged. A pattern that expands to
  empty through unquoted expansions only (`${NAME#$EMPTY}`,
  `${NAME/#$EMPTY/repl}`) behaves the same. A quoted or escaped
  empty piece keeps its quote or backslash byte in Bash, so those
  operands still reject. For case conversion, a pattern made only
  of unquoted expansions that expands to empty is no pattern at
  all (`${NAME^^$EMPTY}` converts every character, like the absent
  pattern), while a quoted empty pattern matches no character.
  `caseSupported` now admits the empty token list, and the
  `emptyPatternOk` / `patternIsEmptyExpansion` operand-shape
  predicates keep the two cases apart. The empty-pattern proofs
  live in a new `StaticWordEmptyPatternProofs` module, keeping
  `StaticWordProofs` under the line cap; the two glob-rejection
  theorems gained a non-emptiness hypothesis, since a glob
  metacharacter cannot occur in an empty pattern.

## Scope

- Files or modules touched.
  `BashLean/Semantics/StaticWord.lean` (empty-pattern acceptance
  in `expandRemove` / `expandReplace`, empty-expansion normalizing
  in `expandChangeCase` / `expandToggleCase`),
  `BashLean/Semantics/CaseConversion.lean` (`caseSupported`),
  `BashLean/Semantics/StaticWordEmptyPatternProofs.lean` (new:
  identity and quoted-rejection theorems),
  `BashLean/Semantics/StaticWordProofs.lean` (moved the
  empty-pattern theorems out; non-emptiness hypotheses),
  `BashLean.lean` (import), `tests/Redirection.lean` (guards),
  `tests/differential/test_word_expansion.py` (Bash-side table).

## Verification

- [x] `lake build`
- [x] `bashlean-axioms`
- [x] `bashlean-selftest`
- [x] `check_proofs.py`
- [x] `check_lines.py`
- [x] `check_pr_template.py`
- [x] differential tests (when present)

All of the above were run locally and passed, including
`lake env lean tests/OS.lean`, `lake env lean
tests/Redirection.lean` and
`python3 tests/differential/test_word_expansion.py` (13 tests).

## Trust base

- Axioms used: `propext`, `Classical.choice`, `Quot.sound` only.
- `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`bv_decide`: none in verified modules.

## Requirements

- Requirement IDs cited: V-092, V-094, V-118.
- V-092 (generic verified Bash interpreter, no per-command
  semantics), V-094 (authoritative Bash test suites, non-ad-hoc),
  V-118 (cohesive vertical slice).

## Notes

- Risks, follow-ups, or none.
  None beyond the existing static fragment boundary: glob,
  quoted and dynamic patterns keep rejecting with `none`.

Closes #141
