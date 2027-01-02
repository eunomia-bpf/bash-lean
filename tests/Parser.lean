import BashLean.Parser.Parser

/-! Regression excerpts from the GNU Bash, Oils and Smoosh suites.
The tests inspect the tree and byte ranges without executing the input. -/

open BashLean.Syntax BashLean.Parser

namespace ParserTests

def parses (src : String) (test : Script → Bool) (ctx : ParseCtx := {}) : Bool := Id.run do
  let .parsed script rest := parseScript ctx src.toUTF8 | return false
  let some fs := script.fragments? | return false
  return rest.size == 0 && render fs == src.toUTF8 && test script

-- Smoosh tests/shell/parse.emptyvar.test
#guard parses "err=$($TEST_SHELL -c ': ${}' 2>&1 >/dev/null)\n[ \"$err\" ]\n" fun s => Id.run do
  let [⟨_, .simple ⟨.assignment a, []⟩⟩, _] := s.body.commands | return false
  let .scalar ⟨_, [.command .dollarParen inner]⟩ := a.value.value | return false
  let [cmd] := inner.commands | return false
  let [dup, file] := cmd.value.immediateRedirections | return false
  let .dup .output (.copy 1) := dup.op | return false
  return dup.source == .number 2 && file.span.read? s.source == some ">/dev/null".toUTF8 &&
    cmd.span.read? s.source == some "$TEST_SHELL -c ': ${}' 2>&1 >/dev/null".toUTF8

-- GNU redir.tests, subshell redirect order inside a pipeline
#guard parses "( ( echo hello 1>&3 ) 3>&1 ) >/dev/null 2>&1 | cat\n" fun s => Id.run do
  let [(⟨.commands [] cmd [(.stdout, rhs)], []⟩, .newline)] := s.body.terminated | return false
  let .compound (.subshell _) [file, dup] := cmd.value | return false
  return file.span.read? s.source == some ">/dev/null".toUTF8 &&
    dup.span.read? s.source == some "2>&1".toUTF8 && rhs.span.read? s.source == some "cat".toUTF8

-- Adjoining operators preserve the order of descriptor side effects.
#guard parses "x 2>&1>f; x >f 2>&1\n" fun s => Id.run do
  let [a, b] := s.body.commands | return false
  let [dup, file] := a.value.immediateRedirections | return false
  let [file', dup'] := b.value.immediateRedirections | return false
  let .dup .output (.copy 1) := dup.op | return false
  let .file .write _ := file.op | return false
  return dup.source == .number 2 && dup.span.read? s.source == some "2>&1".toUTF8 &&
    file.span.read? s.source == some ">f".toUTF8 &&
    file'.span.read? s.source == file.span.read? s.source &&
    dup'.span.read? s.source == dup.span.read? s.source

#guard parses "x {fd}<>in 3<&0- 2>&-4>>log &>>out <<<\"$v\"\n" fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [rw, m, c, a, b, h] := cmd.value.immediateRedirections | return false
  let [.file .readWrite _, .dup .input (.move 0), .dup .output .close, .file .append _,
    .both true _, .hereString ⟨_, [.doubleQuoted [.parameter (.bare _)]]⟩] :=
    [rw.op, m.op, c.op, a.op, b.op, h.op] | return false
  return rw.source == .variable "fd".toUTF8 && m.source == .number 3 &&
    c.source == .number 2 && a.source == .number 4

-- Oils here-doc.test.sh, multiple descriptors and deferred bodies
#guard parses "read_from_fd.py 0 3 <<EOF 3<<EOF3\nfd0\nEOF\nfd3\nEOF3\n" fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [r₁, r₂] := cmd.value.immediateRedirections | return false
  let [.hereDoc a, .hereDoc b] := [r₁.op, r₂.op] | return false
  return r₂.source == .number 3 && a.expands && b.expands &&
    a.bodySpan.read? s.source == some "fd0\n".toUTF8 &&
    b.bodySpan.read? s.source == some "fd3\n".toUTF8 &&
    (b.terminator.bind (·.read? s.source)) == some "EOF3\n".toUTF8

-- Equal delimiter bytes with distinct header spans and quoting. A descriptor
-- duplication between the headers must not consume a body.
private def pairedBodies (leftTag rightTag : String) (s : Script) : Bool := Id.run do
  let [cmd] := s.body.commands | return false
  let [left, middle, right] := cmd.value.immediateRedirections | return false
  let .hereDoc a := left.op | return false
  let .dup .output (.copy 1) := middle.op | return false
  let .hereDoc b := right.op | return false
  let .literal first := a.body | return false
  let .expandable [.literal pre, .parameter (.bare (.variable name none)), .literal post] :=
      b.body | return false
  return left.source == .number 3 && middle.source == .number 2 && right.source == .number 4 &&
    a.delimiter == "E".toUTF8 && b.delimiter == "E".toUTF8 &&
    a.delimiterWord.span.read? s.source == some "'E'".toUTF8 &&
    b.delimiterWord.span.read? s.source == some "E".toUTF8 &&
    a.bodySpan.read? s.source == some (leftTag ++ ":$v\n").toUTF8 &&
    b.bodySpan.read? s.source == some (rightTag ++ ":$v\n").toUTF8 &&
    first == (leftTag ++ ":$v\n").toUTF8 && name == "v".toUTF8 &&
    pre == (rightTag ++ ":").toUTF8 && post == "\n".toUTF8

private def pairedHeaders :=
  "{ read -r a <&3; read -r b <&4; printf '%s\\n' \"$a\" \"$b\"; } 3<<'E' 2>&1 4<<E\n"

#guard parses (pairedHeaders ++ "first:$v\nE\nsecond:$v\nE\n") (pairedBodies "first" "second")
#guard parses (pairedHeaders ++ "second:$v\nE\nfirst:$v\nE\n") fun s =>
  pairedBodies "second" "first" s && !pairedBodies "first" "second" s

-- The last document sets the boundary of the input unit. At EOF the
-- second body may have no terminator.
#guard Id.run do
  let unterminated := pairedHeaders ++ "first:$v\nE\nsecond:$v\n"
  let src := unterminated ++ "E\n"
  let .parsed s rest := parseNext {} (src ++ "next\n").toUTF8 | return false
  let .parsed eof suffix := parseNext {} unterminated.toUTF8 | return false
  let [cmd] := eof.body.commands | return false
  let [_, b] := hereDocs cmd.value.immediateRedirections | return false
  return s.source == src.toUTF8 && rest == "next\n".toUTF8 && pairedBodies "first" "second" s &&
    eof.source == unterminated.toUTF8 && suffix.isEmpty && b.terminator.isNone &&
    b.bodySpan.stop == unterminated.toUTF8.size && pairedBodies "first" "second" eof

-- Replay uses the header span even with an existing queue and a table in
-- a different order. The first match wins even if a later entry conflicts.
#guard parses (pairedHeaders ++ "first:$v\nE\nsecond:$v\nE\n") fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [a, b] := hereDocs cmd.value.immediateRedirections | return false
  let c : Cursor :=
    { ctx := {}, src := s.source, pos := b.bodySpan.start, replay := true,
      documents := #[b, a], pending := #[b] }
  let headers := [a, b].map fun d => { d with bodySpan := ⟨0, 0⟩ }
  let .ok (resolved, next) := (headers.mapM enqueueHereDoc).run c | return false
  let skip := drain fun _ _ => unsupported "unexpected body scan"
  let .ok ((), done) := skip.run next | return false
  let .ok ((), empty) := skip.run { c with pending := #[] } | return false
  let .ok ((), reversed) := skip.run { c with pending := #[b, a] } | return false
  let .error missing := (enqueueHereDoc a).run { c with documents := #[b] } | return false
  let .error late := (headers.mapM enqueueHereDoc).run { c with documents := #[a] }
    | return false
  let clash := { b with delimiterWord := a.delimiterWord }
  let .ok (first, _) := (headers.mapM enqueueHereDoc).run { c with documents := #[clash, a, b] }
    | return false
  let .ok (second, _) := (headers.mapM enqueueHereDoc).run { c with documents := #[a, clash, b] }
    | return false
  return resolved.map (·.bodySpan) == [a.bodySpan, b.bodySpan] &&
    next.pending.toList.map (·.bodySpan) == [b.bodySpan, a.bodySpan, b.bodySpan] &&
    done.pending.isEmpty && done.pos == s.source.size && empty.pos == c.pos && c.pos < done.pos &&
    some reversed.pos == a.terminator.map Span.stop && reversed.pos < done.pos &&
    missing.kind == .unsupported && late.kind == .unsupported && late.offset == c.pos &&
    late.message == "unresolved heredoc header" && a.bodySpan != b.bodySpan &&
    first.map (·.bodySpan) == [b.bodySpan, b.bodySpan] &&
    second.map (·.bodySpan) == [a.bodySpan, b.bodySpan]

#guard parses "cat <<'EOF'\"2\"\none\ntwo\nEOF2\n" fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .literal b := doc.body | return false
  return b == "one\ntwo\n".toUTF8 && doc.delimiter == "EOF2".toUTF8

-- A tab after joined content cannot turn E<TAB>ND into END. Preserve
-- both the source boundary and the tab in the scanned parts.
#guard Id.run do
  let raw := "\tE\\\n\tND\n\t:\n"
  let term := "\tE\\\nND\n"
  let src := "cmd <<-END\n" ++ raw ++ term
  let .parsed s rest := parseNext {} (src ++ "next\n").toUTF8 | return false
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .expandable [.literal a, .continuation, .literal b, .literal c] := doc.body | return false
  return s.source == src.toUTF8 && rest == "next\n".toUTF8 &&
    doc.bodySpan.read? s.source == some raw.toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some term.toUTF8 &&
    a == "E".toUTF8 && b == "\tND\n".toUTF8 && c == ":\n".toUTF8

-- Empty continued prefixes keep the line in indentation. The parameter
-- scanner can consume the join itself, even if the variable later expands
-- to an empty string.
#guard parses "cmd <<-END\n\t\\\n\t\\\n\t$Y\\\n\tZ\n\t\\\n\tEND\n" fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .expandable [.continuation, .continuation, .parameter (.bare (.variable name none)),
      .literal tail] := doc.body | return false
  return name == "Y".toUTF8 && tail == "\tZ\n".toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some "\t\\\n\tEND\n".toUTF8

-- An escaped backslash leaves a real newline. An unpaired backslash
-- immediately before the newline joins the lines.
#guard parses "cmd <<-E\n\tA\\\\\n\tB\\\\\\\n\tC\nE\n" fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .expandable [.literal a, .escaped 92, .literal lf, .literal b, .escaped 92,
      .continuation, .literal c] := doc.body | return false
  return a == "A".toUTF8 && lf == "\n".toUTF8 && b == "B".toUTF8 && c == "\tC\n".toUTF8

-- Compare a quoted delimiter with the raw line as well as the stripped
-- line. Dropping just one of the two tabs would end the document early.
#guard parses "cmd <<-$'\\tEND'\n\tA\\\n\tB\n\t\tEND\n\tEND\n" fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .literal body := doc.body | return false
  return body == "A\\\nB\nEND\n".toUTF8 && doc.delimiter == "\tEND".toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some "\tEND\n".toUTF8

-- Backquotes process a layer of quoting even when the inner delimiter
-- is quoted. The raw spans still address the original script.
#guard Id.run do
  let raw := "\tA\\\n\tB\n\tC\\\\\n\tD\n"
  let src := "result=`cmd <<-'E'\n" ++ raw ++ "\tE\n`\n"
  let .parsed s rest := parseNext {} (src ++ "next\n").toUTF8 | return false
  let [⟨_, .simple ⟨.assignment a, []⟩⟩] := s.body.commands | return false
  let .scalar ⟨_, [.command .backquote inner]⟩ := a.value.value | return false
  let [cmd] := inner.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .literal body := doc.body | return false
  return rest == "next\n".toUTF8 && body == "A\tB\nC\\\nD\n".toUTF8 &&
    doc.bodySpan.read? s.source == some raw.toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some "\tE\n".toUTF8

#guard parses "result=`cmd <<-E\n\tA\\\\\n\tB\nE\n`\n" fun s => Id.run do
  let [⟨_, .simple ⟨.assignment a, []⟩⟩] := s.body.commands | return false
  let .scalar ⟨_, [.command .backquote inner]⟩ := a.value.value | return false
  let [cmd] := inner.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .expandable [.literal before, .continuation, .literal after] := doc.body | return false
  return before == "A".toUTF8 && after == "\tB\n".toUTF8

-- The same enclosing layer applies to the delimiter and its terminator.
#guard parses "result=`cmd <<-'\\$E'\n\tB\n\\$E\n`\n" fun s => Id.run do
  let [⟨_, .simple ⟨.assignment a, []⟩⟩] := s.body.commands | return false
  let .scalar ⟨_, [.command .backquote inner]⟩ := a.value.value | return false
  let [cmd] := inner.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  return doc.delimiter == "$E".toUTF8 &&
    doc.delimiterWord.span.read? s.source == some "'\\$E'".toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some "\\$E\n".toUTF8

-- Outer and inner quote removal are separate in a double-quoted header.
#guard parses "result=`cmd <<-\"\\\\\\$E\"\n\tB\n\\$E\n`\n" fun s => Id.run do
  let [⟨_, .simple ⟨.assignment a, []⟩⟩] := s.body.commands | return false
  let .scalar ⟨_, [.command .backquote inner]⟩ := a.value.value | return false
  let [cmd] := inner.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  return doc.delimiter == "$E".toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some "\\$E\n".toUTF8

-- Consume both escaped backquotes around the inner command. A pair of
-- backslashes quotes one inner backslash, which can then join a name.
#guard parses "result=`cmd <<-E\n\t\\`printf X\\`\n\t$X\\\\\nY\nE\n`\n" fun s => Id.run do
  let [⟨_, .simple ⟨.assignment a, []⟩⟩] := s.body.commands | return false
  let .scalar ⟨_, [.command .backquote inner]⟩ := a.value.value | return false
  let [cmd] := inner.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .expandable [.command .backquote sub, .literal lf,
      .parameter (.bare (.variable name none)), .literal tail] := doc.body | return false
  let [nested] := sub.commands | return false
  return nested.span.read? s.source == some "printf X".toUTF8 &&
    lf == "\n".toUTF8 && name == "XY".toUTF8 && tail == "\n".toUTF8

-- A nested closing backquote occupies two source bytes. Neither one
-- belongs to the immediately preceding inner terminator.
#guard parses "result=`cmd <<-OUT\n\\`cmd <<-IN\nX\nIN\\`\nOUT\n`\n" fun s => Id.run do
  let [⟨_, .simple ⟨.assignment a, []⟩⟩] := s.body.commands | return false
  let .scalar ⟨_, [.command .backquote sub]⟩ := a.value.value | return false
  let [cmd] := sub.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .expandable [.command .backquote inner, .literal lf] := doc.body | return false
  let [nested] := inner.commands | return false
  let [d] := hereDocs nested.value.immediateRedirections | return false
  return lf == "\n".toUTF8 && d.bodySpan.read? s.source == some "X\n".toUTF8 &&
    (d.terminator.bind (·.read? s.source)) == some "IN".toUTF8

-- A here-string and a heredoc can use the same physical join syntax
-- in one backquoted command. Keep their word contexts independent.
#guard Id.run do
  let word := "x:~\\\\\n/dir"
  let raw := "\tA\\\\\n\tB\n"
  let src := "res=`cmd <<-E 7<<<" ++ word ++ "\n" ++ raw ++ "E\n`\n"
  let .parsed s rest := parseNext {} (src ++ "next\n").toUTF8 | return false
  let [⟨_, .simple ⟨.assignment a, []⟩⟩] := s.body.commands | return false
  let .scalar ⟨_, [.command .backquote inner]⟩ := a.value.value | return false
  let [cmd] := inner.commands | return false
  let [r, r7] := cmd.value.immediateRedirections | return false
  let .hereDoc doc := r.op | return false
  let .expandable [.literal x, .continuation, .literal y] := doc.body | return false
  let .hereString w := r7.op | return false
  let [.literal pre, .tilde stem, .literal tail] := w.parts | return false
  return rest == "next\n".toUTF8 && x == "A".toUTF8 && y == "\tB\n".toUTF8 &&
    doc.bodySpan.read? s.source == some raw.toUTF8 && r7.source == .number 7 &&
    w.span.read? s.source == some word.toUTF8 &&
    pre == "x:".toUTF8 && stem.isEmpty && tail == "/dir".toUTF8

-- Oils here-doc.test.sh, nested documents. The inner header must refer
-- to the resolved document even when replay skips the entire outer body.
#guard Id.run do
  let src := "cat <<- EOF\n\toutside\n\t$(cat <<- INSIDE\n\t\tinside\nINSIDE\n)\nEOF\n"
  let .parsed s rest := parseNext {} (src ++ "next\n").toUTF8 | return false
  let [cmd] := s.body.commands | return false
  let [outer] := hereDocs cmd.value.immediateRedirections | return false
  let .expandable [.literal before, .command .dollarParen sub, .literal after] :=
    outer.body | return false
  let [inner] := sub.commands | return false
  let [doc] := hereDocs inner.value.immediateRedirections | return false
  let .expandable [.literal inside] := doc.body | return false
  return s.source == src.toUTF8 && rest == "next\n".toUTF8 &&
    before == "outside\n".toUTF8 && after == "\n".toUTF8 && inside == "inside\n".toUTF8 &&
    doc.bodySpan.read? s.source == some "\t\tinside\n".toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some "INSIDE\n".toUTF8

-- Quote removal on the delimiter is needed during parsing, before any
-- ordinary word expansion. Preserve the spelling separately from its bytes.
#guard parses "cat <<-$'E\\x4e\\104'\n\t${v}\n\tEND\n" fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .literal b := doc.body | return false
  let [.ansiCQuoted raw] := doc.delimiterWord.parts | return false
  return doc.stripTabs && b == "${v}\n".toUTF8 && raw == "E\\x4e\\104".toUTF8 &&
    doc.delimiter == "END".toUTF8 &&
    doc.delimiterWord.span.read? s.source == some "$'E\\x4e\\104'".toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some "\tEND\n".toUTF8

#guard parses "cat <<$\"EOF\"\n$v\nEOF\n" fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  let .literal body := doc.body | return false
  return body == "$v\n".toUTF8 && doc.delimiter == "EOF".toUTF8

#guard Id.run do
  let .ok b := decodeAnsiC "\\u03bb\\cA\\t\\q\\xFF\\000more".toUTF8 | return false
  return b == ("λ".toUTF8.push 1 ++ "\t\\q".toUTF8).push 255 &&
    b.toList == [206, 187, 1, 9, 92, 113, 255] &&
    b == ByteArray.mk #[206, 187, 1, 9, 92, 113, 255]

-- The effective locale decides `\u` escapes in a heredoc delimiter:
-- UTF-8 binds `é`, a single-byte locale fails closed on the same
-- spelling, and byte escapes bind identically in both.
#guard Id.run do
  let src := "cat <<$'\\u00e9'\nfirst\n" ++ "é" ++ "\n"
  let .parsed s _ := parseScript {} src.toUTF8 | return false
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  return doc.delimiter == "é".toUTF8 &&
    doc.bodySpan.read? s.source == some "first\n".toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some ("é" ++ "\n").toUTF8

#guard Id.run do
  let src := "cat <<$'\\u00e9'\nfirst\n" ++ "é" ++ "\n"
  match parseScript { ansiLocale := .singleByte } src.toUTF8 with
  | .failed d => d.kind == .unsupported
  | .parsed _ _ => false

#guard Id.run do
  let src := "cat <<$'\\xE9\\351'\nfirst\n".toUTF8 ++ ByteArray.mk #[233, 233] ++ "\n".toUTF8
  let .parsed s _ := parseScript { ansiLocale := .singleByte } src | return false
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  return doc.delimiter == ByteArray.mk #[233, 233] &&
    doc.bodySpan.read? s.source == some "first\n".toUTF8 &&
    (doc.terminator.bind (·.read? s.source)) == some (ByteArray.mk #[233, 233] ++ "\n".toUTF8)

#guard Id.run do
  let src := "cat <<$'\\u0041'\nfirst\nA\n"
  let .parsed s _ := parseScript { ansiLocale := .singleByte } src.toUTF8 | return false
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  return doc.delimiter == "A".toUTF8 &&
    doc.bodySpan.read? s.source == some "first\n".toUTF8

#guard Id.run do
  let src := "cat <<$'\\u0041'\nfirst\nA\n"
  let .parsed s _ := parseScript {} src.toUTF8 | return false
  let [cmd] := s.body.commands | return false
  let [doc] := hereDocs cmd.value.immediateRedirections | return false
  return doc.delimiter == "A".toUTF8 &&
    doc.bodySpan.read? s.source == some "first\n".toUTF8

#guard parses "x >-" fun s => Id.run do
  let [cmd] := s.body.commands | return false
  let [r] := cmd.value.immediateRedirections | return false
  let .file .write ⟨_, [.literal path]⟩ := r.op | return false
  return path == "-".toUTF8

-- GNU exp.tests, two layers of backslash quoting
#guard parses "recho `echo \\\\\\\\`\n" fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word w]⟩⟩] := s.body.commands | return false
  let [.command .backquote inner] := w.parts | return false
  let [⟨_, .simple ⟨_, [.word arg]⟩⟩] := inner.commands | return false
  let [.escaped 92] := arg.parts | return false
  return true

-- Smoosh semantics.arith.var.space.test
#guard parses "x=\"  8\"\ny=$((x + 1))\necho $x $y\n" fun s => Id.run do
  let [_, ⟨_, .simple ⟨.assignment y, []⟩⟩, _] := s.body.commands | return false
  let .scalar ⟨_, [.arithmetic .doubleParen [.literal b]]⟩ := y.value.value | return false
  return b == "x + 1".toUTF8

-- Oils array-basic.test.sh and extglob-match.test.sh
#guard parses "empty=()\nargv.py \"${empty[@]}\"\n" fun s => Id.run do
  let [⟨_, .simple ⟨.assignment a, []⟩⟩, ⟨_, .simple ⟨_, [.word w]⟩⟩] := s.body.commands
    | return false
  let .array [] := a.value.value | return false
  let [.doubleQuoted [.parameter (.braced false (.variable _ (some (.all .at))) .value)]] :=
    w.parts | return false
  return true

#guard parses "[[ --verbose == --@(help|verbose) ]] && echo TRUE\n" fun s => Id.run do
  let [⟨_, .compound (.conditional (.binary .matchDouble _ rhs)) []⟩, _] := s.body.commands
    | return false
  let [.literal _, .extglob .exactlyOne ⟨_, [_]⟩] := rhs.parts | return false
  return true

-- Oils quote.test.sh, including a special parameter split over lines.
#guard parses "echo $\\\n? \"foo\\\n$\" '$\\\n?'\n" fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word status, .word dq, .word sq]⟩⟩] := s.body.commands | return false
  let [.parameter (.bare (.special .status))] := status.parts | return false
  let [.doubleQuoted [.literal _, .continuation, .literal _]] := dq.parts | return false
  let [.singleQuoted bytes] := sq.parts | return false
  return status.span.read? s.source == some bytes && bytes == "$\\\n?".toUTF8

#guard Id.run do
  let src := "i\\\nf a &\\\n& b; th\\\nen ! c 2\\\n>\\\n&1 |\\\n& d; fi\n"
  let .parsed s rest := parseNext {} (src ++ "more\n").toUTF8 | return false
  let [⟨_, .compound (.ifThen ⟨branch, []⟩ none) []⟩] := s.body.commands | return false
  let [(⟨_, [(.andThen, _)]⟩, .semicolon)] := branch.condition.terminated | return false
  let [(⟨.commands [.negate] first [(.stdoutAndStderr, _)], []⟩, .semicolon)] :=
    branch.body.terminated | return false
  let [r] := first.value.immediateRedirections | return false
  let .dup .output (.copy 1) := r.op | return false
  return r.source == .number 2 && r.span.read? s.source == some "2\\\n>\\\n&1".toUTF8 &&
    s.source == src.toUTF8 && rest == "more\n".toUTF8

#guard parses "va\\\nr=1 echo ${v\\\nar}" fun s => Id.run do
  let [⟨_, .simple ⟨.assignment a, [_, .word w]⟩⟩] := s.body.commands | return false
  let [.parameter (.braced false (.variable name none) .value)] := w.parts | return false
  return a.value.name == name && name == "var".toUTF8 &&
    a.span.read? s.source == some "va\\\nr=1".toUTF8 &&
    w.span.read? s.source == some "${v\\\nar}".toUTF8

-- GNU case.tests, with fall-through, retesting and an omitted last terminator.
#guard parses "case foo in a|b) : ;& foo*) : ;;& (*) : ;; z) :; esac\n" fun s => Id.run do
  let [⟨_, .compound (.caseOf _ arms) []⟩] := s.body.commands | return false
  let [(a, .fallThrough), (b, .retest), (c, .stop)] := arms.terminated | return false
  let [.literal _, .star] := b.patterns.first.parts | return false
  return a.patterns.rest.length == 1 && c.parenthesized && arms.final.isSome

#guard parses "for i in a b; do while x; do until y; do :; done; done; done\n" fun s => Id.run do
  let [⟨_, .compound (.iterate .forEach i (.explicitWords [a, b]) outer) []⟩] :=
    s.body.commands | return false
  let [⟨_, .compound (.loop .whileTrue _ inner) []⟩] := outer.commands | return false
  let [⟨_, .compound (.loop .untilTrue _ body) []⟩] := inner.commands | return false
  return i == "i".toUTF8 && a.span.read? s.source == some "a".toUTF8 &&
    b.span.read? s.source == some "b".toUTF8 && body.commands.length == 1

#guard parses "a=([2]=x y); for ((i=0;i<3;i++)); do ((n+=i)); done &\n" fun s => Id.run do
  let [⟨_, .simple ⟨.assignment arr, []⟩⟩,
    ⟨_, .compound (.arithmeticFor (some init) (some test) (some step) body) []⟩] :=
    s.body.commands | return false
  let .array [.keyed key .set _, .plain _] := arr.value.value | return false
  let [⟨_, .compound (.arithmetic _) []⟩] := body.commands | return false
  let [(_, .semicolon), (_, .background)] := s.body.terminated | return false
  return [key, init, test, step].map (·.span.read? s.source) ==
    ["2", "i=0", "i<3", "i++"].map (some ·.toUTF8)

-- The non-ASCII comment and argument shift byte offsets relative to character counts.
#guard parses "# π\necho λ \"$(printf '%s' λ)\"\n" fun s => Id.run do
  let [⟨span, .simple ⟨_, [_, .word w]⟩⟩] := s.body.commands | return false
  let [.doubleQuoted [.command .dollarParen inner]] := w.parts | return false
  let [cmd] := inner.commands | return false
  return span.start == 5 && w.span.start == 13 &&
    cmd.span.read? s.source == some "printf '%s' λ".toUTF8

-- GNU alias.tests, including a trailing blank and a cycle
#guard Id.run do
  let ctx : ParseCtx := { aliases := [("foo", "echo "), ("bar", "baz"), ("baz", "quux")] }
  let .parsed s rest := parseNext ctx "foo bar\n\nunalias foo bar baz\n".toUTF8 | return false
  return s.source == "echo  quux\n".toUTF8 && rest == "\nunalias foo bar baz\n".toUTF8

#guard parses "qfoo\n" (fun s => s.body.commands.length == 1)
  { aliases := [("qfoo", "qbar"), ("qbar", "qbaz"), ("qbaz", "quux"), ("quux", "qfoo")] }

-- Smoosh builtin.alias.empty.test, after installation of the empty alias
#guard Id.run do
  let .parsed s rest := parseNext { aliases := [("empty", "")] } "empty\n".toUTF8 | return false
  return s.body.commands.isEmpty && rest.size == 0

-- Smoosh semantics.return.or.test, input boundary after a multiline function
#guard Id.run do
  let fn := "f() {\n  return 5 || echo fail passthrough\n}\n"
  let .parsed s rest := parseNext {} (fn ++ "f\necho $?\n").toUTF8 | return false
  let [⟨_, .function .nameParens _ ⟨_, .braceGroup body⟩ []⟩] := s.body.commands | return false
  let [(⟨_, [(.orElse, _)]⟩, .newline)] := body.terminated | return false
  return s.source == fn.toUTF8 && rest == "f\necho $?\n".toUTF8

-- Oils func-parsing.test.sh and parse-errors.test.sh
def issue (src : String) : Option Problem :=
  match parseScript {} src.toUTF8 with
  | .failed d => some d.kind
  | .parsed .. => none

#guard issue "foo() {" == some .incomplete
#guard issue "foo(ls)" == some .error
#guard issue "x >2>f" == some .error
#guard issue "x >&>f" == some .error

-- Oils parse-errors.test.sh and GNU cond.tests. Unselected branches
-- can contain a substitution that would fail at expansion time.
#guard parses "echo ${%}\n" fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word w]⟩⟩] := s.body.commands | return false
  let [.parameter (.badSubstitution .name span)] := w.parts | return false
  return span == w.span && span.read? s.source == some "${%}".toUTF8

#guard parses "[[ -n $TDIR || $HOME -ef ${H*} ]]\n" fun s => Id.run do
  let [⟨_, .compound (.conditional (.connect .orElse _ (.binary .sameFile _ rhs))) []⟩] :=
    s.body.commands | return false
  let [.parameter (.badSubstitution .operator span)] := rhs.parts | return false
  return span.read? s.source == some "${H*}".toUTF8

-- GNU more-exp.tests and new-exp.tests.
#guard parses "recho ${#1xyz}\n" fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word w]⟩⟩] := s.body.commands | return false
  let [.parameter (.badSubstitution .lengthSuffix span)] := w.parts | return false
  return span == w.span

#guard parses "echo ${c//${$(($#-1))}/x/}\n" fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word w]⟩⟩] := s.body.commands | return false
  let [.parameter (.braced false _ (.replace .all [.parameter (.badSubstitution .name span)]
    (some [.literal replacement])))] := w.parts | return false
  return span.read? s.source == some "${$(($#-1))}".toUTF8 && replacement == "x/".toUTF8

#guard parses "echo ${x~~} ${x@Q} ${#x} ${#-foo} ${!#:-x}\n" fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word a, .word b, .word c, .word d, .word e]⟩⟩] :=
    s.body.commands | return false
  let [.parameter (.braced false _ (.toggleCase true none))] := a.parts | return false
  let [.parameter (.braced false _ (.transform .quoted))] := b.parts | return false
  let [.parameter (.braced false _ .length)] := c.parts | return false
  let [.parameter (.braced false (.special .count) (.defaulting .useDefault false _))] :=
    d.parts | return false
  let [.parameter (.braced true (.special .count) (.defaulting .useDefault true _))] :=
    e.parts | return false
  return true

#guard issue "echo ${%\n" == some .incomplete
#guard issue "echo ${%${x}\n" == some .incomplete
#guard issue "echo ${%$(if)}\n" == some .error
#guard Id.run do
  let .failed d := parseScript { maxDepth := 2 } "echo ${%${%}}".toUTF8 | return false
  return d.kind == .unsupported

-- Tilde recognition must leave the operator intact. The span retains
-- every physical continuation while the two arms start at x and y.
#guard parses "cmd ~name+\\\n\\\n(x|y) ~++(z) ~+\\\n/ok\n" (ctx := { extglob := true }) fun s =>
  Id.run do
    let [⟨_, .simple ⟨_, [.word a, .word b, .word c]⟩⟩] := s.body.commands | return false
    let [.literal pre, .extglob .oneOrMore ⟨[.literal x], [[.literal y]]⟩] := a.parts
      | return false
    let [.literal plus, .extglob .oneOrMore _] := b.parts | return false
    let [.tilde pwd, .literal tail] := c.parts | return false
    return a.span.read? s.source == some "~name+\\\n\\\n(x|y)".toUTF8 &&
      pre == "~name".toUTF8 && x == "x".toUTF8 && y == "y".toUTF8 &&
      plus == "~+".toUTF8 && pwd == "+".toUTF8 && tail == "/ok".toUTF8

-- Conditional patterns enable nested extended patterns without -O extglob.
-- The beginning of an arm is not a new tilde expansion site.
#guard parses "[[ '~xx' == @\\\n(~+\\\n(x)|~+) ]]\n" fun s => Id.run do
  let [⟨_, .compound (.conditional (.binary .matchDouble _ rhs)) []⟩] := s.body.commands
    | return false
  let [.extglob .exactlyOne ⟨[.literal a, .extglob .oneOrMore ⟨[.literal x], []⟩],
    [[.literal b]]⟩] := rhs.parts | return false
  return a == "~".toUTF8 && x == "x".toUTF8 && b == "~+".toUTF8

#guard parses "cmd '~+(x)' \"~+\\\n(x)\"\n" (ctx := { extglob := true }) fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word a, .word b]⟩⟩] := s.body.commands | return false
  let [.singleQuoted q] := a.parts | return false
  let [.doubleQuoted [.literal pre, .continuation, .literal tail]] := b.parts | return false
  return q == "~+(x)".toUTF8 && pre == "~+".toUTF8 && tail == "(x)".toUTF8

#guard issue "cmd ~+\\\n(x)\n" == some .error
#guard Id.run do
  let .failed d := parseScript { extglob := true } "cmd ~+\\\n(x".toUTF8 | return false
  return d.kind == .incomplete && d.offset == "cmd ~+\\\n(x".utf8ByteSize

-- Two backslashes outside backquotes leave a real command separator.
#guard parses "cmd ~+\\\\\n(x)\n" (ctx := { extglob := true }) fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word w]⟩⟩, ⟨_, .compound (.subshell _) []⟩] := s.body.commands
    | return false
  let [.literal a, .escaped 92] := w.parts | return false
  return a == "~+".toUTF8

-- A missing pattern closer cannot take the next word out of the command.
#guard parses "cmd ${X/a/+\\\n(} tail\n" (ctx := { extglob := true }) fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word w, .word last]⟩⟩] := s.body.commands | return false
  let [.parameter (.braced _ _ (.replace .first _
    (some [.literal op, .literal paren])))] := w.parts | return false
  return op == "+".toUTF8 && paren == "(".toUTF8 && last.span.read? s.source == some "tail".toUTF8

#guard parses "a=([a+\\\n(]=v)\n" (ctx := { extglob := true }) fun s => Id.run do
  let [⟨_, .simple ⟨.assignment a, []⟩⟩] := s.body.commands | return false
  let .array [.keyed key .set v] := a.value.value | return false
  return key.span.read? s.source == some "a+\\\n(".toUTF8 && v.span.read? s.source == some "v".toUTF8

-- An unescaped slash terminates the substitution pattern. Leave
-- an unmatched opener visible even if the replacement contains ')'.
#guard parses "cmd ${X/@\\\n(u/v)/b}\n" (ctx := { extglob := true }) fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word w]⟩⟩] := s.body.commands | return false
  let [.parameter (.braced _ _ (.replace .first
    [.unclosedExtglob .exactlyOne ⟨[.literal u], []⟩] (some [.literal tail])))] := w.parts
    | return false
  return u == "u".toUTF8 && tail == "v)/b".toUTF8

#guard parses "cmd ${X/@(u\\/v)/b} ${X#@(u/v)}\n" (ctx := { extglob := true }) fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word a, .word b]⟩⟩] := s.body.commands | return false
  let [.parameter (.braced _ _ (.replace .first [.extglob .exactlyOne
    ⟨[.literal u, .escaped 47, .literal v], []⟩] (some [.literal repl])))] := a.parts | return false
  let [.parameter (.braced _ _ (.remove .start false
    [.extglob .exactlyOne ⟨[.literal arm], []⟩]))] := b.parts | return false
  return u == "u".toUTF8 && v == "v".toUTF8 && repl == "b".toUTF8 && arm == "u/v".toUTF8

#guard parses "cmd {~+,x,~} ~+}\n" fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word a, .word b]⟩⟩] := s.body.commands | return false
  let [.alternatives [.tilde pwd] _ [[.tilde home]]] := a.parts | return false
  let [.literal literal] := b.parts | return false
  return pwd == "+".toUTF8 && home.isEmpty && literal == "~+}".toUTF8

-- The regex parenthesis is neither a word boundary nor an extended pattern.
#guard parses "[[ '~q' =~ ~+\\\n(q) ]]\n" (ctx := { extglob := true }) fun s => Id.run do
  let [⟨_, .compound (.conditional (.binary .regex _ rhs)) []⟩] := s.body.commands
    | return false
  let [.literal a, .continuation, .literal b] := rhs.parts | return false
  return a == "~+".toUTF8 && b == "(q)".toUTF8

-- An operand boundary permits literal punctuation, a nesting limit does not.
#guard Id.run do
  let read := readParts (fun _ _ => unsupported "unexpected command") 1
  let c : Cursor := { ctx := { extglob := true }, src := "+\\\n(x)}".toUTF8 }
  let .error d := (read .operand "}").run c | return false
  let .ok ([.literal a], _) := (read .operand "}").run { c with src := "a}".toUTF8 }
    | return false
  return d.kind == .unsupported && d.message == "nesting limit" && a == "a".toUTF8

#guard parses "cmd ${X/@(a|b/c}" (ctx := { extglob := true }) fun s => Id.run do
  let [⟨_, .simple ⟨_, [.word w]⟩⟩] := s.body.commands | return false
  let [.parameter (.braced _ _ (.replace .first
    [.unclosedExtglob .exactlyOne ⟨[.literal a], [[.literal b]]⟩] (some [.literal c])))] :=
    w.parts | return false
  return a == "a".toUTF8 && b == "b".toUTF8 && c == "c".toUTF8

-- A bare `!` / `time` prefix is a complete pipeline only at a list
-- terminator (end of input, `;` or a newline). Before `&` or `)` it
-- still needs a command, as GNU Bash 5.2 rejects these.
def rejected (src : String) : Bool :=
  match parseScript {} src.toUTF8 with
  | .failed _ => true
  | .parsed _ _ => false

#guard rejected "! &"
#guard rejected "(!)"
#guard rejected "(time)"
#guard rejected "( ! )"
#guard rejected "! | true"

-- The terminator forms stay valid: `( ! ; )`, a lone `!`, a prefix
-- before `;`, and `time` at end of input.
#guard parses "( ! ; )" fun s => Id.run do
  let [⟨_, .compound (.subshell body) _⟩] := s.body.commands | return false
  let [⟨chain, .semicolon⟩] := body.terminated | return false
  let .prefixOnly _ := chain.first | return false
  return body.final.isNone
#guard parses "!" fun s =>
  match s.body.final with
  | some ⟨.prefixOnly _, []⟩ => s.body.terminated.isEmpty
  | _ => false
#guard parses "! ; true" fun s => Id.run do
  let [⟨chain, .semicolon⟩] := s.body.terminated | return false
  match chain.first with
  | .prefixOnly _ => s.body.final.isSome
  | _ => false
#guard parses "time" fun s =>
  match s.body.final with
  | some ⟨.prefixOnly _, []⟩ => s.body.terminated.isEmpty
  | _ => false

-- Brace sequences accept one optional leading sign on each endpoint
-- and step, and keep the spelling verbatim. GNU Bash 5.2 expands
-- `{+1..3..+2}` to `1 3`; `String.toInt?` rejects the `+`, so the
-- sequence gate checks the sign itself.
#guard parses "echo {+1..3..+2}" fun s => Id.run do
  let [⟨_, .simple ⟨.word _, [.word w]⟩⟩] := s.body.commands | return false
  let [.sequence a b (some step)] := w.parts | return false
  return a == "+1".toUTF8 && b == "3".toUTF8 && step == "+2".toUTF8
#guard parses "echo {1..+03..4}" fun s => Id.run do
  let [⟨_, .simple ⟨.word _, [.word w]⟩⟩] := s.body.commands | return false
  let [.sequence a b (some step)] := w.parts | return false
  return a == "1".toUTF8 && b == "+03".toUTF8 && step == "4".toUTF8
#guard parses "echo {-2..-1}" fun s => Id.run do
  let [⟨_, .simple ⟨.word _, [.word w]⟩⟩] := s.body.commands | return false
  let [.sequence a b none] := w.parts | return false
  return a == "-2".toUTF8 && b == "-1".toUTF8
-- A doubled sign or a bare sign is not a sequence: the braces stay
-- literal, as in GNU Bash for `{++1..3}`, `{+..3}` and `{1..+}`.
#guard parses "echo {++1..3}" fun s => Id.run do
  let [⟨_, .simple ⟨.word _, [.word w]⟩⟩] := s.body.commands | return false
  return w.parts.all (fun p => !p.isSequence)
#guard parses "echo {+..3}" fun s => Id.run do
  let [⟨_, .simple ⟨.word _, [.word w]⟩⟩] := s.body.commands | return false
  return w.parts.all (fun p => !p.isSequence)
#guard parses "echo {1..+}" fun s => Id.run do
  let [⟨_, .simple ⟨.word _, [.word w]⟩⟩] := s.body.commands | return false
  return w.parts.all (fun p => !p.isSequence)
-- Quoted braces never form a sequence, signed or not.
#guard parses "echo \"{+1..3}\"" fun s => Id.run do
  let [⟨_, .simple ⟨.word _, [.word w]⟩⟩] := s.body.commands | return false
  let [.doubleQuoted ps] := w.parts | return false
  return ps.all (fun p => !p.isSequence)
end ParserTests
