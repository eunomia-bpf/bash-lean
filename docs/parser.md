# Shell parser

`BashLean.Parser.parseNext ctx bytes` consumes one complete input unit.
A command may span multiple lines and defer several heredocs. On success
`.parsed script rest` returns the syntax tree and the unread suffix. Callers
can update `ParseCtx` between units. `parseScript` reads the entire input
with a fixed context. Neither function runs commands or applies changes
requested by builtins in the source.

The lexer reads bytes and recognizes operators at token boundaries. Word
scanning switches modes for quotes, parameter operands, arithmetic, patterns,
regular expressions and heredocs. Command substitutions recurse into the
same list parser. Heredoc headers enter a queue. A newline drains the queue
in source order. When documents are present the parser traverses the input
again to attach each body by its header span. This handles commands that
end before the body starts.

Spans index `Script.source`. With an empty alias table, `parseNext_lossless`
proves that rendering the fragments and appending the unread suffix recovers
the input bytes. `parseScript_lossless` proves recovery of the full buffer
and an empty suffix. With aliases supplied, spans refer to the rewritten
bytes. Callers needing the original spelling should retain their input.
The proofs concern byte recovery and top-level node order. Grammar correctness
and expansion or execution equivalence remain separate obligations.

## Executable

```sh
lake build
lake env lean tests/Parser.lean
.lake/build/bin/bashlean-parse "$file"
```

The CLI also takes stdin or `-c SOURCE`. `--extglob` enables extended patterns.
`--posix` changes process substitution and brace handling. It implements only
part of the POSIX mode switch. The parser defaults to a nesting limit of 128.
The Lean API distinguishes incomplete input from syntax errors and unsupported
forms, including depth exhaustion.

Single-input output has three tab-separated fields. A successful parse prints
`parsed`, the source byte count and the number of top-level commands. Failure
prints `error` (including incomplete input) or `unsupported`, a byte offset and
a diagnostic. Exit statuses are 0, 2 and 3 respectively. `--batch` reads
repeated frames consisting of a decimal byte count, a newline and exactly that
many bytes. It emits one result per frame. The process exits successfully for
a well-formed batch even when individual scripts fail to parse.

## Syntax comparison

Run the probe against a directory containing `posix-smoosh-tests`,
`real-traces-2026h2/extracted`, `oils-spec-tests/spec` and `gnu-bash-tests/tests`.

```sh
python3 tests/parser/coverage.py "$corpus_root" --bash /bin/bash --details results.jsonl
```

The probe compares full-input acceptance with GNU Bash 5.2.37 using
`--noprofile --norc -n`. It preserves the input bytes and never executes
the scripts. The optional details file records labels, statuses, byte counts
or error offsets, and diagnostics without storing command text.

| Input unit | Total | Parsed | Unsupported | Error | Bash accepted | Both accepted |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Smoosh, all files | 385 | 369 | 0 | 16 | 369 | 369 |
| Smoosh, `.test` subset | 191 | 191 | 0 | 0 | 191 | 191 |
| H2 2026, distinct shell sources | 8,021 | 7,994 | 0 | 27 | 7,994 | 7,994 |
| Oils, individual cases | 3,971 | 3,098 | 17 | 856 | 3,115 | 3,098 |
| GNU Bash, `.tests` files | 83 | 75 | 3 | 5 | 78 | 75 |

The Smoosh inventory includes expected outputs, C files and a Makefile.
All nine `.sh` files and the shell helper also parsed. H2 includes 8,924
shell records before exact source deduplication. Oils cases start at `####`
headings and include inline `## code:` inputs. The set includes negative
cases and other dialects. GNU counts 80 top-level files and three under
`misc`, with each file parsed as one script.

Across the four inventories, Bash rejected the same 904 inputs classified as
errors. Bash accepted the 20 inputs reported as unsupported. These involve
parameter syntax in Oils and the GNU `cond.tests`, `more-exp.tests` and
`new-exp.tests` files. Some forms are only diagnosed at expansion time by
Bash. Matching syntax status does not establish matching trees or execution
results. CI runs the upstream excerpts in `tests/Parser.lean`. The full probe
requires the separately staged corpora.
