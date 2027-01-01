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
