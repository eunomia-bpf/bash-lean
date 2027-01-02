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

For successful `OS.step` pipe requests, `OS.pipe_allocation` identifies
the two least unused descriptor numbers in the caller's original table.
It gives the entire process, pipe and open-file tables. All previously
open descriptor entries remain unchanged. A pipe at any key other than
`nextIno` retains its buffer and both endpoint IDs. For arbitrary worlds
the exact updates matter. A stale allocation counter can overwrite a
pipe or an open-file description.

`runSteps_planStageWire` installs distinct open sources on 0 and 1
provided the write source is not 0. The read source may be 1. It is
copied before 1 is reused. A source already at its target keeps its
close-on-exec bit. Duplication clears that bit on the target.
`wire_two_pipes` derives these conditions for the read end of the first
of two consecutive successful pipe requests and the write end of the
second. It identifies the resulting read-only and write-only
descriptions, their nonblocking flags and the two empty queues.
These statements cover descriptor setup in one process. Forking,
closing unused ends in other processes and scheduling the pipeline
require separate steps.

## 5. Here-string delivery

`lake env lean tests/Redirection.lean` parses here-strings, applies the
redirections and checks the bytes and EOF on the target descriptor.
For example, with `IFS=:` and `X='a::b  c'`, both `<<<$X` and `<<<"$X"`
supply `a::b  c` followed by a newline. Bash treats the operand as one
string (see [Here Strings](https://www.gnu.org/software/bash/manual/html_node/Redirections.html#Here-Strings)).

`hereStringBytes_of_static` carries every successful static expansion
through to these bytes. For a parameter node `p` with
`quotedPartOk p = true`, `runRedir_hereString_quote_param` preserves the
result and world when that node is wrapped in double quotes. The
`runRedir_hereString_quote_bare` corollary needs no hypothesis for a
plain scalar variable. These statements compare ASTs with the same
parameter and surrounding parts. Re-parsing the source can change the
operand. For instance, with U unset, Bash keeps the single quotes in
`<<<"${U-'q'}"` and removes them in `<<<${U-'q'}`. The model rejects
the quoted version. It also rejects selected command substitutions
and arithmetic.
Delivery can still fail, including when a body exceeds pipe capacity.
File operands retain their separate splitting and globbing checks.

In a here-string, the parser also recognizes tilde prefixes at the
start and after an unquoted colon. For `HOME=/h` and `X=x:`, `<<<$X:~`
delivers `x::/h` and a newline, while `<<<$X~` delivers `x:~` and a
newline. Given a HOME binding, `hereStringBytes_home` replaces a home
prefix with that literal value in arbitrary surrounding parts.
`~+` and `~-` use PWD and OLDPWD. Resolving user names, a missing
HOME or directory stack indices requires state outside this model.
Inside an unquoted default operand such as `${U-a:~}`, Bash 5.2.37
recognizes the prefix after the colon in ordinary mode only. The
parser marks it accordingly. The parameter expander still determines
whether that operand is selected and which operators it supports.

These results use ordinary scalar bindings from `Env`. The static
expander counts Unicode code points for `${#X}`. For `X=λ中` that gives
2, as in Bash 5.2.37 with `LC_ALL=C.UTF-8`. With `LC_ALL=C` the same
Bash counts 5 bytes. The model does not track runtime locale changes.

## 6. Case arm results

`evalCase` expands the subject once. The result starts at zero. When
`;;&` resumes pattern testing, a miss leaves the last selected arm's
result and shell state intact. In `case x in x) false ;;& y) true ;; esac`
the result is therefore 1. The terminator `;&` instead runs the next
body without consulting its patterns.

A selected empty body yields zero without executing a command. A later
body still sees the previous command status. For example, in
`false; case x in x) ;& y) (exit) ;; esac` the subshell exits with 1.

`evalCaseArmsLast_skip` removes any prefix of misses, accounting for
fuel. `evalCase_no_match` proves the initial zero result, and
`evalCase_retest_last` carries a selected arm's result and state through
any remaining misses, including a final arm without a terminator.
These laws use the existing subject expansion, pattern tests and
command-list evaluator. Insufficient fuel or an unsupported pattern
that must be tested still yields `none`. Run
`lake env lean tests/ControlFlow.lean` for parser-to-evaluator examples.
