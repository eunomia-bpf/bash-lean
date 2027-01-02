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
end before the body starts. An expandable body with nested documents
resolves its own queue first. A quoted delimiter disables body expansion.
Dollar-single-quoted delimiters use UTF-8 for Unicode escapes and preserve
octal and hex byte values. Localized delimiters assume no message catalog.

`hereHeader` uses `enqueueHereDoc` in both passes. On the first pass,
`enqueueHereDocs_collect` proves that headers are appended to the existing
queue in encounter order. In replay mode, `enqueueHereDocs_replay_iff`
characterizes every successful sequence of these operations. The returned
documents have the headers' delimiter-word spans in order. Each is the
first table entry at its span, and the only cursor change is appending
those documents to the queue. A missing span rules out success.

When each requested span identifies an unambiguous document in the table,
`enqueueHereDocs_replay` gives the corresponding sequence directly.
Delimiter text may repeat and other scopes may contribute table entries.

During replay, `drain_replay` proves that draining clears the queue and
sets the cursor to the end of the last queued terminator, or to the end
of that document's body if the terminator is absent. An empty queue
preserves the position. `drain_after_replay` connects this boundary to
the last document returned by a successful nonempty replay, even with
preexisting pending entries. These results do not prove that the first
pass builds a correct table, that arbitrary spans are in bounds, or that
scanning a body produces the intended expansions.

With `<<-`, indentation is removed at the start of a logical line.
For example, if the line starts with `E`, a backslash-newline and a tab
before `ND`, the tab is internal. This cannot terminate a document
delimited by `END`. A continuation following only tabs still leaves
the scanner at the start of the logical line. A parameter counts as
content even if its value will be empty. Quoting the delimiter disables
the heredoc's own joins. In a backquoted substitution, the enclosing
backquote processes its own escapes first. The spans still refer to the
source bytes, including indentation and physical newlines.

`hereTabEnd_iff` specifies the maximal run of tabs skipped at an in-bounds
position. `trimHereTabs_append` and `trimHereTabs_append_empty` describe
how trimming distributes across a join depending on whether the prefix
has any non-tab bytes. For any two byte arrays, `hereMatches_joined`
characterizes the delimiter comparison on their concatenation. An exact
match before trimming is significant when the delimiter starts with a
tab. For a tab-free delimiter, `hereMatches_tab_suffix` characterizes a
join whose second segment starts with a tab. The first segment must
consist entirely of tabs or be empty, and the second must match after
trimming. Together these conditions suffice. These results concern the
scanner and the comparison on already joined bytes. Identifying joins,
parsing nested substitutions and delivering the resulting bytes still
require separate checks.

Backslash-newline can split a keyword, operator or name. The lexer joins the
token for recognition while keeping its physical span. A balanced parameter
expansion such as `${%}` can appear in a branch that never runs. The parser
records `Expansion.badSubstitution` with the reason and the spelling's span.
The evaluator must report the error only if it reaches that expansion.
Missing closing braces and malformed nested commands still fail during parsing.

Extended patterns start with one of `? * + @ !` followed by a logical
`(`. When enabled, `~+(x)` starts with literal `~` followed by a pattern.
The same distinction applies after an unquoted colon in a here-string.
`~+/dir` still starts with the tilde prefix `~+`. The pattern
operand of `[[ x == pattern ]]` works even when the option is off.
A new pattern arm does not start a new word. In brace alternatives,
tilde parts mark candidate prefixes. Actual expansion still depends
on the complete word after brace expansion.

`Cursor.Joins` describes a sequence of source continuations. A pair
of backslashes before a newline can join lines inside backquotes.
`globStart?_iff` characterizes recognition by the operator byte and
a run of these joins ending at a left parenthesis. `extglob_run`
shows that the body parser starts just past it, within the source,
with every other cursor field unchanged. `tilde?_before_glob` proves
that the tilde scan leaves the cursor untouched if any candidate stem
ends immediately before an enabled pattern. These results concern the
opening token. Parsing the arms and matching a pattern are separate
operations.

A parameter operand or array key may end before an extended pattern
closes. In particular, the first unquoted slash separates a substitution
pattern from its replacement, even within a pattern arm. With extended
patterns enabled, the pattern in `${X/@(u/v)/b}` contains an unmatched
`@(`. The parser records `WordPartF.unclosedExtglob` with that operator
and its parsed arms. Static word expansion leaves this form unresolved.
Exhaustive matches on word parts need a case for this constructor.
In `${X/@(u\/v)/b}` the slash is escaped and the pattern closes
normally. Removal patterns and replacement text have no slash
delimiter. At an unmatched opener those contexts reuse the parsed
arms as ordinary parts, preserving the bars between arms.

Spans index `Script.source`. With an empty alias table, `parseNext_lossless`
proves that rendering the fragments and appending the unread suffix recovers
the input bytes. `parseScript_lossless` proves recovery of the full buffer
and an empty suffix. With aliases supplied, spans refer to the rewritten
bytes. Callers needing the original spelling should retain their input.
`parseNext_ordered` and `parseScript_ordered` establish that the top-level
command spans are ordered, disjoint and in bounds in either case. Grammar
correctness and execution equivalence remain separate obligations.

## Executable

```sh
lake build
lake env lean tests/Parser.lean
python3 tests/parser/test_cli.py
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
| Oils, individual cases | 3,971 | 3,115 | 0 | 856 | 3,115 | 3,115 |
| GNU Bash, `.tests` files | 83 | 78 | 0 | 5 | 78 | 78 |

The Smoosh inventory includes expected outputs, C files and a Makefile.
All nine `.sh` files and the shell helper also parsed. H2 includes 8,924
shell records before exact source deduplication. Oils cases start at `####`
headings and include inline `## code:` inputs. The set includes negative
cases and other dialects. GNU counts 80 top-level files and three under
`misc`, with each file parsed as one script.

The two parsers agreed on acceptance for all 12,460 inputs. Both accepted
11,556 and rejected 904. The 16 Smoosh rejections were eleven expected
outputs, four C files and a Makefile. The comparison treats any nonzero
Bash status as rejection. It makes no claim about identical diagnostics,
syntax trees, expansion results or execution. CI runs the tree and span
tests in `tests/Parser.lean` and the CLI tests in `tests/parser/test_cli.py`.
The full probe requires the separately staged corpora.
