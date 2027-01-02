"""Differential check: defaulting expansion in Lean against GNU Bash 5.2.

The Lean side of the comparison is the `#guard` suite in tests/Redirection.lean
(the ``dfltWord`` cases), which is run by CI via ``lake env lean
tests/Redirection.lean``. This test pins the Bash side of the same table:
for every (state of V, operator, colon) combination it prints the expansion
Bash 5.2 produces, and the expected values are the ones the Lean guards
assert for the same input. The assigning (``=`` / ``:=``) and error
(``?`` / ``:?``) operators are not part of the pure expansion: Bash mutates
the environment or aborts, and the Lean guards assert ``none`` there.
"""
import os
import subprocess
import unittest


# (initial value of V, operator, colon, expected expansion)
# ``None`` means V is unset. The expected value is what Bash 5.2 prints and
# what the matching ``dfltWord`` guard in tests/Redirection.lean asserts.
CASES = [
    (None, "-", True, "dflt"),
    (None, "-", False, "dflt"),
    (None, "+", True, ""),
    (None, "+", False, ""),
    ("", "-", True, "dflt"),
    ("", "-", False, ""),
    ("", "+", True, ""),
    ("", "+", False, "alt"),
    ("x", "-", True, "x"),
    ("x", "-", False, "x"),
    ("x", "+", True, "alt"),
    ("x", "+", False, "alt"),
]


def bash_expand(value, op, colon):
    prefix = "unset V\n" if value is None else f"V={value!r}\n"
    expr = f'${{V{":" if colon else ""}{op}{"dflt" if op == "-" else "alt"}}}'
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + f"printf '%s' \"{expr}\"\n"],
        capture_output=True, text=True, check=True,
        env={k: v for k, v in os.environ.items() if k != "V"})
    return proc.stdout


# (value of X, expression, expected expansion)
# The Lean side of this table is the ``removeWord`` / ``replaceWord`` /
# ``patExpand`` ``#guard`` suite in tests/Redirection.lean.
PATTERN_CASES = [
    ("hello", "${X#h}", "ello"),
    ("hello", "${X#he}", "llo"),
    ("hello", "${X##h}", "ello"),
    ("hello", "${X#z}", "hello"),
    ("hello", "${X%o}", "hell"),
    ("hello", "${X%lo}", "hel"),
    ("hello", "${X%%lo}", "hel"),
    ("hello", "${X%l}", "hello"),
    ("hello", "${X%%l}", "hello"),
    ("h", "${X#h}", ""),
    ("o", "${X%o}", ""),
    ("hello", "${X#hello}", ""),
    ("hello", "${X#helloo}", "hello"),
    ("", "${X#h}", ""),
    ("banana", "${X#ba}", "nana"),
    ("banana", "${X##ba}", "nana"),
    ("banana", "${X%na}", "bana"),
    ("hello", "${X/l/L}", "heLlo"),
    ("hello", "${X//l/L}", "heLLo"),
    ("hello", "${X/z/Z}", "hello"),
    ("a/b/c", "${X///}", "abc"),
    ("a/b/c", "${X////-}", "a-b-c"),
    ("a/b/c", "${X///b/-}", "a-/c"),
    ("a/b", "${X/#//-}", "/-a/b"),
    ("a/b/c", "${X//\\\n//-}", "a-b-c"),
    ("abb", "${X/\\\n/b/-}", "a--"),
    ("hello", "${X%\\\n%o}", "hell"),
    ("hello", "${X/ell/ELL}", "hELLo"),
    ("hello", "${X//ell/}", "ho"),
    ("hello", "${X/l}", "helo"),
    ("hello", "${X//l}", "heo"),
    ("hello", "${X/l/}", "helo"),
    ("hello", "${X/#h/H}", "Hello"),
    ("hello", "${X/#z/Z}", "hello"),
    ("hello", "${X/#h}", "ello"),
    ("hello", "${X/%o/O}", "hellO"),
    ("hello", "${X/%l/L}", "hello"),
    ("hello", "${X/%o}", "hell"),
    ("aaaa", "${X//aa/X}", "XX"),
    ("aaa", "${X//aa/X}", "Xa"),
    ("aa", "${X//aa/X}", "X"),
    ("banana", "${X/a/A}", "bAnana"),
    ("banana", "${X//a/A}", "bAnAnA"),
    ("banana", "${X//an/X}", "bXXa"),
    ("hellohello", "${X##hello}", "hello"),
    ("hellohello", "${X%%hello}", "hello"),
    ("hh", "${X##h}", "h"),
    ("oo", "${X%%o}", "o"),
    ("a#a%a", "${X//#a/x}", "ax%a"),
    ("a#a%a", "${X//%a/x}", "a#ax"),
    ("a#a%a", "${X/#%a/x}", "a#a%a"),
    ("a#a%a", "${X/#a/x}", "x#a%a"),
    ("a#a%a", "${X/%a/x}", "a#a%x"),
    ("a&b", "${X/&/x}", "axb"),
    ("hello", "${X#*}", "hello"),  # glob: not part of the static fragment
]


def bash_pattern(value, expr):
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         f"X={value!r}\nprintf '%s' \"{expr}\"\n"],
        capture_output=True, text=True, check=True)
    return proc.stdout


class WordExpansionPatterns(unittest.TestCase):
    def test_literal_patterns_match_lean_guards(self):
        for value, expr, expected in PATTERN_CASES[:-1]:
            with self.subTest(value=value, expr=expr):
                self.assertEqual(bash_pattern(value, expr), expected)

    def test_glob_pattern_is_not_static(self):
        # ``${X#*}`` matches in Bash but is a glob pattern; the Lean guards
        # assert ``none`` for ``.star`` patterns, which is the fail-closed
        # boundary, not a value difference.
        self.assertEqual(bash_pattern("hello", "${X#*}"), "hello")

    def test_ampersand_replacement_is_not_static(self):
        # Bash 5.2 replaces an unquoted ``&`` with the matched text.
        self.assertEqual(bash_pattern("hello", "${X/h/&&}"), "hhello")

    def test_quoted_and_empty_patterns_are_not_static(self):
        # Quoted pattern pieces keep their quotes in Bash and match the
        # quote bytes, and empty patterns match everywhere; both are
        # rejected by the Lean fragment rather than approximated.
        # The backslashes keep the quotes inside the pattern in the
        # double-quoted printf argument, as in the Lean guards.
        self.assertEqual(bash_pattern("hello", r'${X#\"h\"}'), "hello")
        self.assertEqual(bash_pattern("hello", r'${X#\"\"}'), "hello")
        self.assertEqual(bash_pattern("hello", r'${X/\\l/L}'), "hello")


# (environment assignments, expression, expected expansion)
# The Lean side of this table is the ``caseWord`` / ``toggleWord`` /
# ``patExpand`` case-conversion ``#guard`` suite in
# tests/Redirection.lean. UNSET is unset explicitly so the result does
# not depend on the ambient environment.
CASE_CONVERSION_CASES = [
    ({"X": "hello"}, "${X^^}", "HELLO"),
    ({"X": "hello"}, "${X,,}", "hello"),
    ({"X": "hello"}, "${X^}", "Hello"),
    ({"X": "hello"}, "${X,}", "hello"),
    ({"X": "hello"}, "${X~}", "Hello"),
    ({"X": "hello"}, "${X~~}", "HELLO"),
    ({"X": "hello"}, "${X^^[aeiou]}", "hEllO"),
    ({"X": "hello"}, "${X,,[aeiou]}", "hello"),
    ({"X": "hello"}, "${X^^*}", "HELLO"),
    ({"X": "hello"}, "${X^^?}", "HELLO"),
    ({"X": "hello"}, "${X^^[a-z]}", "HELLO"),
    ({"X": "hello"}, "${X^^[^a]}", "HELLO"),
    ({"X": "hello"}, "${X^^[!a]}", "HELLO"),
    ({"X": "hello"}, "${X^^[a-c]}", "hello"),
    ({"X": "hello"}, "${X^^a*}", "hello"),
    ({"X": "hello"}, "${X^^*p}", "hello"),
    ({"X": "hello"}, "${X^^a*b}", "hello"),
    ({"X": "hello"}, "${X^^a??}", "hello"),
    ({"X": "hello"}, "${X^^**}", "HELLO"),
    ({"X": "hello"}, "${X^^*?}", "HELLO"),
    ({"X": "hello"}, "${X^^?*}", "HELLO"),
    ({"X": "hello"}, "${X^^*h}", "Hello"),
    ({"X": "hello"}, "${X^^h*}", "Hello"),
    ({"X": "hello"}, "${X^^[[:alpha:]]}", "HELLO"),
    ({"X": "h3llo"}, "${X^^[[:digit:]]}", "h3llo"),
    ({"X": "hello"}, "${X^^[^[:digit:]]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[:alpha:]x]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[:alpha:]-]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[:alpha:]z]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[:alpha:]-a]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[:alpha:]a-]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[:alpha:]z-a]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[:alpha:]0-9]}", "HELLO"),
    ({"X": "h3-"}, "${X^^[[:alpha:]-[:digit:]]}", "H3-"),
    ({"X": "hello"}, "${X^^[[:alpha:]a-[:digit:]]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[:alnum:]]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[:xdigit:]]}", "hEllo"),
    ({"X": "a b"}, "${X^^[[:space:]]}", "a b"),
    ({"X": "h!llo"}, "${X^^[[:punct:]]}", "h!llo"),
    ({"X": "hello"}, "${X^^[[:upper:]]}", "hello"),
    ({"X": "hello"}, "${X^^[[:lower:]]}", "HELLO"),
    ({"X": "hello"}, "${X^^[[.h.]]}", "Hello"),
    ({"X": "hello"}, "${X^^[[:foo:]]}", "hello"),
    ({"X": "hello"}, "${X^^[[:foo:]a]}", "hello"),
    ({"X": "hello"}, "${X^^[a-[:alpha:]]}", "hello"),
    ({"X": "hello"}, "${X^^[^a-[:alpha:]]}", "hello"),
    ({"X": "hello"}, "${X^^[[:alpha:]]x}", "hello"),
    ({"X": "hello"}, "${X^^[[:alpha:]-]z}", "hello"),
    ({"X": "hello"}, "${X^^[[:alpha:]]*p}", "hello"),
    ({"X": "hello"}, "${X^^[^a-c]}", "HELLO"),
    ({"X": "hello"}, "${X^^[l]}", "heLLo"),
    ({"X": "hello"}, "${X^^[^l]}", "HEllO"),
    ({"X": "hello"}, "${X^^[!l]}", "HEllO"),
    ({"X": "hello"}, "${X^^[l-o]}", "heLLO"),
    ({"X": "aAbB1!x"}, "${X^^}", "AABB1!X"),
    ({"X": "aAbB1!x"}, "${X,,}", "aabb1!x"),
    ({"X": "aAbB1!x"}, "${X~~}", "AaBb1!X"),
    ({"X": "aAbB1!x"}, "${X~~[a-z]}", "AABB1!X"),
    ({"X": "aAbB1!x"}, "${X~~[A-Z]}", "aabb1!x"),
    ({"X": "Hello World"}, "${X,,}", "hello world"),
    ({"X": "Hello World"}, "${X~~}", "hELLO wORLD"),
    ({"X": "Hello"}, "${X,,H}", "hello"),
    ({"X": "hello"}, "${X^h}", "Hello"),
    ({"X": "hello"}, "${X^l}", "hello"),
    ({"X": "hello"}, "${X~l}", "hello"),
    ({"X": "hello"}, "${X^^h}", "Hello"),
    ({"X": "hello"}, r'${X^^"l"}', "heLLo"),
    ({"X": "hello"}, "${X^^l}", "heLLo"),
    ({"X": "hello"}, r'${X^^"h"}', "Hello"),
    ({"X": "hello"}, r"${X^^\l}", "heLLo"),
    ({"X": "hello", "P": "l"}, "${X^^$P}", "heLLo"),
    ({"X": "hello", "P": "*"}, "${X^^$P}", "HELLO"),
    ({"X": "hello", "P": "*"}, r'${X^^"$P"}', "hello"),
    ({"X": ""}, "${X^^}", ""),
    ({"X": "1"}, "${X^^}", "1"),
    ({"X": "a]b-c"}, "${X^^[]a]}", "A]b-c"),
    ({"X": "a]b-c"}, "${X^^[a-]}", "A]b-c"),
    ({"X": "a]b-c"}, "${X^^[-a]}", "A]b-c"),
    ({}, "${X^^}", ""),
    ({}, "${X^}", ""),
]


def bash_case(env, expr):
    assignments = "".join(f"{k}={v!r}\n" for k, v in env.items())
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         "unset X P UNSET\n" + assignments + f"printf '%s' \"{expr}\"\n"],
        capture_output=True, text=True, check=True,
        env={k: v for k, v in os.environ.items() if k not in ("X", "P", "UNSET")})
    return proc.stdout


class WordExpansionCaseConversion(unittest.TestCase):
    def test_case_conversion_matches_lean_guards(self):
        for env, expr, expected in CASE_CONVERSION_CASES:
            with self.subTest(env=env, expr=expr):
                self.assertEqual(bash_case(env, expr), expected)

    def test_patterns_of_several_parts_are_not_static(self):
        # Each converts a letter here, or reads a quoted member literally.
        # The Lean guards assert ``none``.
        for pattern, expected in [
                (r"[a\-c]", "Ab]"), ("ab", "ab]")]:
            with self.subTest(pattern=pattern):
                self.assertEqual(bash_case({"X": "ab]"}, "${X^^" + pattern + "}"), expected)

    def test_extglob_patterns_are_not_static(self):
        # Bash reads an extended pattern in a case-conversion operand
        # even with `extglob` off, and matches it against single
        # characters. The Lean fragment recognises the extended node
        # and rejects it; the Lean guards assert ``none`` for each of
        # these with `extglob` off (the parser's default context).
        for env, expr, expected in [
                ({"X": "abc"}, "${X^^@(a|b)}", "ABc"),
                ({"X": "abc"}, "${X^^!(a)}", "aBC"),
                ({"X": "abc"}, "${X^@(a|b)}", "Abc"),
                ({"X": "abc"}, "${X~~@(a)}", "Abc"),
                ({"X": "abc"}, "${X^^+(h)}", "abc"),
                ({"X": "abc"}, "${X^^?(h)}", "abc"),
                ({"X": "abc"}, "${X^^*(h)}", "abc"),
                ({"X": "abc"}, "${X^^a@(b)}", "abc"),
                ({"X": "ab]"}, "${X^^@(a|b)}", "AB]")]:
            with self.subTest(env=env, expr=expr):
                self.assertEqual(bash_case(env, expr), expected)
        # Quoted or escaped operator bytes stay literal.
        for expr, expected in [
                (r'${X^^"@(a)"}', "hello"),
                (r'${X^^\@(a)}', "hello"),
                (r"${X^^'@(a)'}", "hello")]:
            with self.subTest(expr=expr):
                self.assertEqual(bash_case({"X": "hello"}, expr), expected)

    def test_empty_patterns(self):
        # Bash 5.2 distinguishes the two empty forms: an unquoted
        # expansion that yields nothing acts like no pattern at all,
        # as in the Lean guards, while a quoted empty pattern matches
        # nothing. The Lean guard for ``""`` asserts ``none``.
        self.assertEqual(bash_case({"X": "hello"}, "${X^^$UNSET}"), "HELLO")
        self.assertEqual(bash_case({"X": "hello"}, "${X^$UNSET}"), "Hello")
        self.assertEqual(bash_case({"X": "hello"}, "${X~~$UNSET}"), "HELLO")
        # The Lean guard asserts ``none``: the bytes do not show the quotes.
        self.assertEqual(bash_case({"X": "hello"}, '${X^^${UNSET:-""}}'), "hello")
        self.assertEqual(bash_case({"X": "hello"}, r'${X^^""}'), "hello")


class WordExpansionDefaults(unittest.TestCase):
    def test_defaulting_matches_lean_guards(self):
        for value, op, colon, expected in CASES:
            with self.subTest(value=value, op=op, colon=colon):
                self.assertEqual(bash_expand(value, op, colon), expected)

    def test_assigning_and_error_operators_are_not_pure(self):
        # ``:=`` writes through to V and ``:?`` aborts: no pure expansion.
        proc = subprocess.run(
            ["bash", "--noprofile", "--norc", "-c",
             "unset V; printf '%s' \"${V:=dflt}\"; printf '|%s' \"$V\"\n"],
            capture_output=True, text=True, check=True)
        self.assertEqual(proc.stdout, "dflt|dflt")
        proc = subprocess.run(
            ["bash", "--noprofile", "--norc", "-c",
             "unset V; printf '%s' \"${V:?boom}\"\n"],
            capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("boom", proc.stderr)


# (value of X, offset, length or None, expected expansion or None)
# ``None`` value means X is unset; ``None`` expected means Bash reports an
# error and the Lean guards assert ``none`` for the same bound. The Lean
# side of this table is the ``substrWord`` ``#guard`` suite in
# tests/Redirection.lean.
# Offsets and lengths are integer constants as in Bash arithmetic: a
# leading zero reads as octal, ``0x``/``0X`` as hex, ``base#digits`` in
# its base, and every constant wraps into signed 64 bits. Bounds Bash
# would evaluate as arithmetic expressions (``${X:Y}``, ``${X:1+1}``,
# ``${X:x}``) are outside this static fragment: the Lean guards assert
# ``none`` there.
SUBSTRING_CASES = [
    ("hello", "1", "3", "ell"),
    ("hello", "1", None, "ello"),
    ("hello", "0", None, "hello"),
    ("hello", "5", "1", ""),
    ("hello", "6", None, ""),
    ("hello", "1", "0", ""),
    ("hello", " 1 ", " 3 ", "ell"),
    ("hello", " +1 ", None, "ello"),
    # Unary signs fold like arithmetic: any number of signs, whitespace
    # between them; a lone sign is an error (expected None).
    ("hello", "--1", None, "ello"),
    ("hello", "---1", None, "o"),
    ("hello", "- -1", None, "ello"),
    ("hello", "+-1", None, "o"),
    ("hello", "-+1", None, "o"),
    ("hello", "++1", None, "ello"),
    ("hello", " - 2 ", None, "lo"),
    ("hello", "--0x1", None, "ello"),
    ("hello", "0", "--2", "he"),
    ("hello", " - --1 ", None, "o"),
    ("hello", "-- --1", None, "ello"),
    ("hello", "1", "--1", "e"),
    ("hello", "-", None, None),
    ("hello", "+", None, None),
    ("hello", " - ", None, None),
    ("hello", "0", "-", None),
    ("hello", "", "2", "he"),
    ("hello", "  ", None, "hello"),
    ("hello", "1", "", ""),
    ("hello", "00", None, "hello"),
    ("héllo", "1", "2", "él"),
    ("héllo", " -2 ", None, "lo"),
    ("hello", " -1 ", "1 ", "o"),
    ("hello", " -2 ", "1 ", "l"),
    ("hello", " -5 ", "1 ", "h"),
    ("hello", " -6 ", "1 ", ""),
    ("hello", " -10 ", "2 ", ""),
    ("hello", " -6 ", None, ""),
    (None, "1", "2", ""),
    (None, " -1 ", None, ""),
    ("hello", "1", " -1 ", "ell"),
    ("hello", "1", " -2 ", "el"),
    ("hello", "1", " -3 ", "e"),
    ("hello", "1", " -4 ", ""),
    ("hello", "0", " -1 ", "hell"),
    ("hello", "0", " -5 ", ""),
    ("hello", " -1 ", " -2 ", None),
    ("hello", " -2 ", " -1 ", "l"),
    ("hello", "0", " -6 ", None),
    ("hello", "1", " -5 ", None),
    ("hello", " -1 ", " -2 ", None),
    ("hello", " -6 ", " -1 ", ""),
    ("hello", "5", " -1 ", None),
    ("hello", "100", " -1 ", ""),
    ("hello", "2", " -4 ", None),
    ("hello", "1", " -9223372036854775808 ", None),
    # The length is read only when the start is inside the value:
    # a start strictly past the end or before the value expands to
    # empty without evaluating the length, so an invalid octal
    # length succeeds there but rejects at the end itself.
    ("hello", "6", "08", ""),
    ("hello", "100", "08", ""),
    ("hello", " -6 ", "08", ""),
    ("hello", " -10 ", "08", ""),
    ("hello", "5", "08", None),
    ("hello", " -5 ", "08", None),
    ("hello", "4", "08", None),
    ("hello", "6", "2#", ""),
    ("hello", "6", "1 2", ""),
    ("hello", "0x1", None, "ello"),
    ("hello", "0x2", None, "llo"),
    ("hello", "0X1f", None, ""),
    ("hello", "0x", None, "hello"),
    ("hello", " -0x1", None, "o"),
    ("hello", "2#101", None, ""),
    ("hello", "16#ff", None, ""),
    ("hello", "36#z", None, ""),
    ("hello", "37#1", None, "ello"),
    ("hello", "64#_", None, ""),
    ("hello", "010", None, ""),
    ("hello", "011", None, ""),
    ("hello", "01", None, "ello"),
    ("hello", " -010 ", None, ""),
    ("hello", " - 1 ", None, "o"),
    ("hello", " + 1 ", None, "ello"),
    ("hello", "1", "0x2", "el"),
    ("hello", "1", "2#10", "el"),
    ("hello", "0", "0x2", "he"),
    ("hello", "08", None, None),
    ("hello", "0xG", None, None),
    ("hello", "1#1", None, None),
    ("hello", "65#1", None, None),
    ("hello", "2#102", None, None),
    ("hello", "2#", None, None),
    ("hello", " -", None, None),
    ("hello", "1.5", None, None),
    ("hello", "1", "2x", None),
    ("hello", "'1'", None, None),
    ("hello", "\\1", None, None),
    ("hello", "1", "'1'", None),
    ("hello", "", None, None),
    ("hello", "0", "9223372036854775807", "hello"),
    ("hello", "9223372036854775808", None, ""),
    ("hello", "18446744073709551615", None, "o"),
    ("hello", "18446744073709551617", None, "ello"),
    ("hello", "01000000000000000000000", None, ""),
    ("hello", " -9223372036854775809", None, ""),
    ("hello", "1", "18446744073709551617", "e"),
    ("hello", "\t1", None, "ello"),
    ("hello", "\n-1", None, "o"),
    ("hello", " -\t1", None, "o"),
    ("hello", "1\t", None, "ello"),
    ("hello", "\t\n ", None, "hello"),
    ("hello", "\r1", None, None),
    ("hello", "1\r", None, None),
    ("hello", "\v1", None, None),
    ("hello", "\f1", None, None),
    ("hello", "\r", None, None),
    ("hello", "1 2", None, None),
    ("hello", "1", "\t2", "el"),
]


def bash_substring(value, offset, length):
    prefix = "unset X\n" if value is None else f"X={value!r}\n"
    # A space after the colon: without it, a leading '-' would be read
    # as the `:-` default operator and a '+' as the `:+` one, so the
    # bound would never reach arithmetic evaluation. An empty offset
    # keeps the plain form: `${X: }` is a bad substitution in Bash,
    # while the Lean side reads an empty bound as `0`.
    expr = "${X:" + offset + ("" if length is None else ":" + length) + "}"
    if offset and (offset[0] in "-+"):
        expr = "${X: " + offset + ("" if length is None else ":" + length) + "}"
    if length and (length[0] in "-+"):
        expr = "${X:" + offset + ": " + length + "}"
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + f"printf '%s' \"{expr}\"\n"],
        capture_output=True, text=True,
        env={"PATH": "/usr/bin:/bin", "LC_ALL": "C.UTF-8"})
    if proc.returncode != 0:
        return None
    return proc.stdout


class WordExpansionSubstring(unittest.TestCase):
    def test_substring_matches_lean_guards(self):
        for value, offset, length, expected in SUBSTRING_CASES:
            with self.subTest(value=value, offset=offset, length=length):
                self.assertEqual(bash_substring(value, offset, length), expected)




# (referrer value, target state, expression, expected)
# The Lean side is the ``indirectWord`` / parsed ``${!REF…}`` ``#guard``
# suite in tests/Redirection.lean. ``target`` is ``None`` (target unset),
# ``""`` (empty) or a value. An error (nonzero exit) is recorded as
# ``None``: the Lean guards assert ``none`` for invalid referrer values.
INDIRECT_CASES = [
    ("X", "hello", "${!REF}", "hello"),
    ("X", "hello World", "${!REF@U}", "HELLO WORLD"),
    ("X", "a\\tb", "${!REF@E}", "a\tb"),
    ("X", "a b", "${!REF@A}", "X='a b'"),
    ("X", "abc", "${!REF@Q}", "'abc'"),
    ("X", None, "${!REF@A}", ""),
    ("X", None, "${!REF}", ""),
    ("X", "", "${!REF}", ""),
    ("X", "hello", "${!REF#h}", "ello"),
    ("X", "hello", "${!REF%o}", "hell"),
    ("X", "hello", "${!REF/l/L}", "heLlo"),
    ("X", "hello", "${!REF//l/L}", "heLLo"),
    ("X", "hello", "${!REF/l/}", "helo"),
    ("X", "hello", "${!REF:-dflt}", "hello"),
    ("X", "", "${!REF:-dflt}", "dflt"),
    ("X", "", "${!REF-dflt}", ""),
    ("X", None, "${!REF:-dflt}", "dflt"),
    ("X", "hello", "${!REF:+alt}", "alt"),
    ("X", "", "${!REF:+alt}", ""),
    ("X", "", "${!REF+alt}", "alt"),
    ("X", None, "${!REF+alt}", ""),
    ("X", "hello", "${!REF#z}", "hello"),
    ("_X", "hi", "${!REF}", "hi"),
    ("", "hello", "${!REF}", None),
    ("1X", "hello", "${!REF}", None),
    ("X Y", "hello", "${!REF}", None),
    # ${!REF} with REF="X[0]" reads X[0], the array element (unset here
    # means empty); arrays are not modelled, so the Lean side rejects it.
    ("X[0]", None, "${!REF}", ""),
    # Substring, case conversion and toggle through the indirect form.
    ("X", "hello", "${!REF:1}", "ello"),
    ("X", "hello", "${!REF:1:3}", "ell"),
    ("X", "hello", "${!REF: -2}", "lo"),
    ("X", "héllo", "${!REF:1:2}", "él"),
    ("X", None, "${!REF:1}", ""),
    ("X", "hello", "${!REF^^}", "HELLO"),
    ("X", "hello", "${!REF^}", "Hello"),
    ("X", "Hello", "${!REF,,}", "hello"),
    ("X", "hello", "${!REF^^l}", "heLLo"),
    ("X", "hello", "${!REF^h}", "Hello"),
    ("X", "hello", "${!REF^^z}", "hello"),
    ("X", None, "${!REF^^}", ""),
    ("X", "HeLLo", "${!REF~~}", "hEllO"),
    ("X", "HeLLo", "${!REF~}", "heLLo"),
    ("X", "hello", "${!REF~~l}", "heLLo"),
    ("X", "aAbB1!x", "${!REF~~}", "AaBb1!X"),
    ("X", None, "${!REF~~}", ""),
    ("X", "hello", "${!REF^*h}", "Hello"),
]


def bash_indirect(referrer, target, expr):
    prefix = f"REF={referrer!r}\n"
    if target is None:
        prefix += "unset X\n"
    else:
        # Octal $'...' so backslashes and control bytes survive exactly.
        octal = "".join("\\%03o" % byte for byte in target.encode("utf-8"))
        prefix += "X=$'%s'\n" % octal
    prefix += "_X=hi\n"
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + f"printf '%s' \"{expr}\"\n"],
        capture_output=True, text=True,
        env={"PATH": "/usr/bin:/bin", "LC_ALL": "C.UTF-8"})
    return None if proc.returncode != 0 else proc.stdout


class WordExpansionIndirect(unittest.TestCase):
    def test_indirect_matches_lean_guards(self):
        for referrer, target, expr, expected in INDIRECT_CASES:
            with self.subTest(referrer=referrer, target=target, expr=expr):
                self.assertEqual(bash_indirect(referrer, target, expr), expected)


# (environment assignments in order, stem, mode, expected expansion)
# The Lean side of this table is the ``namesWord`` / parsed ``${!prefix…}``
# ``#guard`` suite in tests/Redirection.lean. ``IFS`` assignments in the
# environment are honoured by Bash, exactly as ``starSeparator`` reads
# them. The empty stem is not in this table: Bash 5.2 expands ``${!*}``
# and ``${!@}`` to empty, while the parser rejects them as bad
# substitutions, so the Lean guards assert ``none`` there.
NAMES_CASES = [
    ([("FOO", "1"), ("FOO_BAR", "2"), ("BAR", "3"), ("foo", "4")], "F", "@",
     "FOO FOO_BAR"),
    ([("FOO", "1"), ("FOO_BAR", "2"), ("BAR", "3"), ("foo", "4")], "F", "*",
     "FOO FOO_BAR"),
    ([("FOO", "1"), ("FOO_BAR", "2")], "FOO", "@", "FOO FOO_BAR"),
    ([("BAR", "3"), ("FOO", "1")], "F", "@", "FOO"),
    ([("foo", "4")], "f", "@", "foo"),
    ([("_P", "1"), ("_PX", "2")], "_P", "@", "_P _PX"),
    ([("EMPTY_F", "")], "EM", "@", "EMPTY_F"),
    ([("FOO", "1")], "ZZZ", "@", ""),
    ([("FOO", "1")], "ZZZ", "*", ""),
    ([], "F", "@", ""),
    ([("IFS", ":"), ("FOO", "1"), ("FOO_BAR", "2")], "F", "*", "FOO:FOO_BAR"),
    ([("IFS", ":"), ("FOO", "1"), ("FOO_BAR", "2")], "F", "@", "FOO FOO_BAR"),
    ([("IFS", "ab"), ("FOO", "1"), ("FOO_BAR", "2")], "F", "*", "FOOaFOO_BAR"),
    ([("IFS", ""), ("FOO", "1"), ("FOO_BAR", "2")], "F", "*", "FOOFOO_BAR"),
    ([("IFS", " x"), ("FOO", "1"), ("FOO_BAR", "2")], "F", "*", "FOO FOO_BAR"),
    # Multibyte first IFS character joins with its full UTF-8 bytes
    # (U+0100 is two bytes, U+20AC is three); ASCII controls above.
    ([("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")], "ZZ", "*", "ZZ_AĀZZ_B"),
    ([("IFS", "€"), ("ZZ_A", "1"), ("ZZ_B", "2")], "ZZ", "*", "ZZ_A€ZZ_B"),
    ([("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")], "ZZ", "@", "ZZ_A ZZ_B"),
]


def bash_names(env, stem, mode):
    # A clean environment so no ambient variable leaks into the prefix
    # list; assignments run in the listed order, so a repeated name keeps
    # its first position, as ``dedupNames`` does. ``printf '%s\n'`` prints
    # the expansion one name per line: the quoted form is array-like, so
    # ``printf '%s'`` would drop all but the first name. The lines are
    # joined with the separator the Lean model uses: a space for ``@``,
    # the first character of ``IFS`` (a space when unset, none when
    # empty) for ``*``.
    assignments = "".join(f"{k}={v!r}\n" for k, v in env)
    expr = "${!" + stem + mode + "}"
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         assignments + "printf '%s\\n' \"" + expr + "\"\n"],
        capture_output=True, text=True, check=True,
        env={"PATH": "/usr/bin:/bin", "LC_ALL": "C.UTF-8"})
    names = proc.stdout.splitlines()
    if mode == "@":
        return " ".join(names)
    ifd = dict(env).get("IFS")
    sep = " " if ifd is None else (ifd[:1] if ifd else "")
    return sep.join(names)


class WordExpansionNames(unittest.TestCase):
    def test_names_match_lean_guards(self):
        for env, stem, mode, expected in NAMES_CASES:
            with self.subTest(env=env, stem=stem, mode=mode):
                self.assertEqual(bash_names(env, stem, mode), expected)


# (env, name, mode, expected) for ${!name[@]} / ${!name[*]}: a set scalar
# has the single index `0`, set-but-empty included; an unset variable has
# no indices. The Lean side is the ``indicesWord`` guards in
# tests/Redirection.lean.
INDICES_CASES = [
    ([("FOO", "hello")], "FOO", "@", "0"),
    ([("FOO", "hello")], "FOO", "*", "0"),
    ([("FOO", "")], "FOO", "@", "0"),
    ([], "FOO", "@", ""),
    ([], "FOO", "*", ""),
    ([("BAR", "1")], "FOO", "@", ""),
]


def bash_indices(env, name, mode):
    assignments = "".join(f"{k}={v!r}\n" for k, v in env)
    expr = "${!" + name + "[" + mode + "]}"
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         assignments + "printf '%s' \"" + expr + "\"\n"],
        capture_output=True, text=True, check=True,
        env={"PATH": "/usr/bin:/bin", "LC_ALL": "C.UTF-8"})
    return proc.stdout


class WordExpansionIndices(unittest.TestCase):
    def test_indices_match_lean_guards(self):
        for env, name, mode, expected in INDICES_CASES:
            with self.subTest(env=env, name=name, mode=mode):
                self.assertEqual(bash_indices(env, name, mode), expected)


# (value of V, transform, expected expansion) for ${V@U}, ${V@L}, ${V@u},
# ${V@Q}, ${V@K}, ${V@k} and ${V@E}. ``None`` means V is unset. The expected values
# are the ones the ``trWord`` guards in tests/Redirection.lean assert for the
# same inputs. @A and @a report the export attribute, which the Lean model
# does not record, so only the unset cases (which expand to empty) are
# in this table. @E decodes ANSI-C escapes in the value (named, \cX,
# octal, hex, \u/\U); unknown or digit-less escapes stay literal and
# a NUL truncates the value. Case conversion accepts ASCII and Latin-1
# pairs (é, É) plus multibyte characters the bytewise maps leave
# unchanged (€); Greek letters and characters whose case changes
# shape (ÿ) reject, so they are not in this table. @Q, @K and @k
# print well-formed multibyte characters unchanged inside single
# quotes, and take the $'…' form for control bytes and C1 controls
# (U+0080), where only the control's second byte escapes as octal.
TRANSFORM_CASES = [
    ("hello World", "U", "HELLO WORLD"),
    ("MiXeD 123 !", "L", "mixed 123 !"),
    ("hello World", "u", "Hello World"),
    ("aBC d", "u", "ABC d"),
    ("1ab", "u", "1ab"),
    (None, "U", ""),
    (None, "L", ""),
    (None, "u", ""),
    ("a\x01b", "U", "A\x01B"),
    ("é", "U", "É"),
    ("É", "L", "é"),
    ("éabc", "u", "Éabc"),
    ("héllo", "U", "HÉLLO"),
    ("héllo", "L", "héllo"),
    ("héllo", "u", "Héllo"),
    ("€", "U", "€"),
    ("€", "L", "€"),
    ("€", "u", "€"),
    ("abc", "Q", "'abc'"),
    ("", "Q", "''"),
    ("a b", "Q", "'a b'"),
    ("a'b", "Q", "'a'\\''b'"),
    ("héllo", "Q", "'héllo'"),
    ("€", "Q", "'€'"),
    ("α", "Q", "'α'"),
    ("a\t\u00e9b", "Q", "$'a\\téb'"),
    ("\u0080", "Q", "$'\\302\\200'"),
    ("a\u00a0b", "Q", "'a\u00a0b'"),
    ("a\\b", "Q", "'a\\b'"),
    (None, "Q", ""),
    ("a\nb", "Q", "$'a\\nb'"),
    ("a\tb", "Q", "$'a\\tb'"),
    ("a\x01b", "Q", "$'a\\001b'"),
    ("a\x7fb", "Q", "$'a\\177b'"),
    ("'", "Q", "\\'"),
    ("''", "Q", "''\\'''\\'''"),
    ("a'", "Q", "'a'\\'''"),
    (None, "A", ""),
    # @K and @k quote a scalar exactly as @Q does.
    ("abc", "K", "'abc'"),
    ("", "K", "''"),
    ("a b", "K", "'a b'"),
    ("a'b", "K", "'a'\\''b'"),
    ("a\nb", "K", "$'a\\nb'"),
    ("a\tb", "K", "$'a\\tb'"),
    ("'", "K", "\\'"),
    ("é", "K", "'é'"),
    ("a\t\u00e9b", "K", "$'a\\téb'"),
    ("", "k", "''"),
    ("a b", "k", "'a b'"),
    ("a'b", "k", "'a'\\''b'"),
    ("a\nb", "k", "$'a\\nb'"),
    ("'", "k", "\\'"),
    ("é", "k", "'é'"),
    ("a\t\u00e9b", "k", "$'a\\téb'"),
    (None, "K", ""),
    (None, "k", ""),
    ("a\\tb\\nc", "E", "a\tb\nc"),
    ("a\\x41\\x4a\\101\\e[1m", "E", "aAJA\x1b[1m"),
    ("\\cz\\c?", "E", "\x1a\x7f"),
    ("\\q\\xZZ\\u", "E", "\\q\\xZZ\\u"),
    ("abc\\", "E", "abc\\"),
    ("a\\0b", "E", "a"),
    ("a\\c@b", "E", "a"),
    ("a\\c b", "E", "a"),
    ("a\\c?b", "E", "a\x7fb"),
    ("a\\cAb", "E", "a\x01b"),
    ("a\\400b", "E", "a"),
    ("a\\401b", "E", "a\x01b"),
    ("a\\377b", "E", "a\udcffb"),
    ("a\\777b", "E", "a\udcffb"),
    ("a\\u0000b", "E", "a"),
    ("a\\U00000000b", "E", "a"),
    ("a\\u0001b", "E", "a\x01b"),
    # Long \U escapes use Bash 5.2's five- and six-byte forms; the
    # bytes are not valid standard UTF-8, so the expected values
    # carry each byte as a surrogateescape code point. An escape of
    # 2^31 or above is dropped and the suffix survives.
    ("a\\U0000007Fz", "E", "a\x7fz"),
    ("a\\U00000080z", "E", "a\x80z"),
    ("a\\U000007FFz", "E", "a\u07ffz"),
    ("a\\U00000800z", "E", "a\u0800z"),
    ("a\\U0000FFFFz", "E", "a\uffffz"),
    ("a\\U00010000z", "E", "a\U00010000z"),
    ("a\\U001FFFFFz", "E", "a\udcf7\udcbf\udcbf\udcbfz"),
    ("a\\U00200000z", "E", "a\udcf8\udc88\udc80\udc80\udc80z"),
    ("a\\U007FFFFFz", "E", "a\udcf8\udc9f\udcbf\udcbf\udcbfz"),
    ("a\\U00800000z", "E", "a\udcf8\udca0\udc80\udc80\udc80z"),
    ("a\\U00FFFFFFz", "E", "a\udcf8\udcbf\udcbf\udcbf\udcbfz"),
    ("a\\U01000000z", "E", "a\udcf9\udc80\udc80\udc80\udc80z"),
    ("a\\U03FFFFFFz", "E", "a\udcfb\udcbf\udcbf\udcbf\udcbfz"),
    ("a\\U04000000z", "E", "a\udcfc\udc84\udc80\udc80\udc80\udc80z"),
    ("a\\U3FFFFFFFz", "E", "a\udcfc\udcbf\udcbf\udcbf\udcbf\udcbfz"),
    ("a\\U40000000z", "E", "a\udcfd\udc80\udc80\udc80\udc80\udc80z"),
    ("a\\U7FFFFFFFz", "E", "a\udcfd\udcbf\udcbf\udcbf\udcbf\udcbfz"),
    ("a\\U80000000z", "E", "az"),
    ("a\\UFFFFFFFFz", "E", "az"),
    ("a\\x00b", "E", "a"),
    ("a\\000b", "E", "a"),
    ("\\x0", "E", ""),
    ("\\1011", "E", "A1"),
    ("\\x4", "E", "\x04"),
    ("abc", "E", "abc"),
    ("é", "E", "é"),
    ("\\n\u00e9", "E", "\n\u00e9"),
    (None, "E", ""),
    # @A and @a report the export attribute, which the Lean model does
    # not record, so set values reject and only unset expands to empty.
    (None, "a", ""),
    # @P decodes the state-free fragment of the prompt-string escapes:
    # named control escapes, octal, markers and backslash-newline.
    ("abc", "P", "abc"),
    ("a\\ab\\ec\\nd\\re", "P", "a\x07b\x1bc\nd\re"),
    ("\\[x\\]y", "P", "xy"),
    ("a\\\nb", "P", "ab"),
    ("a\\\\b", "P", "a\\b"),
    ("\\1012\\377\\400\\0\\1", "P", "A2\udcff\\0\x01"),
    ("\\12", "P", "\n"),
    ("\\12x", "P", "\\12x"),
    ("\\q\\x41", "P", "\\q\\x41"),
    # Prompt `\$` depends on the user; the Lean guard asserts ``none``.
    ("\\$x\\`y", "P", "#x`y" if os.geteuid() == 0 else "$x`y"),
    ("abc\\", "P", "abc\\"),
    ("\\8", "P", "\\8"),
    (None, "P", ""),
]


def bash_transform(value, transform, locale="C.UTF-8"):
    # Build V from octal bytes so control/high bytes survive the round
    # trip.
    if value is None:
        prefix = "unset V\n"
    else:
        octal = "".join("\\%03o" % byte for byte in value.encode("utf-8"))
        prefix = "V=$'%s'\n" % octal
    env = {k: v for k, v in os.environ.items() if k != "V"}
    env["LC_ALL"] = locale
    # Binary mode: text mode would translate the `\r` produced by `\r`
    # and fail to decode high bytes such as `\377`.
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + 'printf \'%s\' "${V@' + transform + '}"\n'],
        capture_output=True, check=True, env=env)
    return proc.stdout.decode("utf-8", "surrogateescape")


# (env assignments, arithmetic source, expected expansion)
# The Lean side of this table is the ``arithWord`` / ``bracketWord``
# ``#guard`` suite in tests/Redirection.lean. ``None`` as the expected
# value means the Lean fragment rejects (``none``): Bash either errors
# on the source or the form mutates the environment, so no pure
# expansion exists.
ARITH_CASES = [
    ([], "1+2", "3"),
    ([], "1 + 2 * 3", "7"),
    ([], "(1+2)*3", "9"),
    ([], "5 % 3", "2"),
    ([], "-7 / 2", "-3"),
    ([], "-7 % 2", "-1"),
    ([], "2 ** 10", "1024"),
    ([], "16#ff", "255"),
    ([], "2#1010", "10"),
    ([], "010", "8"),
    ([], " ", "0"),
    # Arithmetic whitespace is space, tab and newline only: a
    # carriage return, vertical tab or form feed is an invalid
    # operator, including inside a sign run, so Bash errors.
    ([], "1 + 2", "3"),
    ([], "1\t+ 2", "3"),
    ([], "1\n+ 2", "3"),
    ([], "1\r+ 2", None),
    ([], "1\v+ 2", None),
    ([], "1\f+ 2", None),
    ([], "1\r++2", None),
    ([], "\r1", None),
    ([], "1\r", None),
    ([], "1++\r2", None),
    ([], "1++2", "3"),
    ([], "1++\t2", "3"),
    ([], "1++\n2", "3"),
    ([], "1 + + 2", "3"),
    ([], "1 < 2 ? 10 : 20", "10"),
    ([], "0 && (1 / 0)", "0"),
    ([], "1 || (1 / 0)", "1"),
    ([], "1+2", "3"),
    ([("x", "5")], "x+1", "6"),
    ([], "u+1", "1"),
    ([("x", "1+2")], "x", "3"),
    ([("x", "5")], "${x:-9}+1", "6"),
    ([], "${x:-9}+1", "10"),
    ([], " $((1+1)) + 1", "3"),
    ([], "\"1\"", "1"),
    ([], "'1'", None),
    ([], "$'1'", None),
    ([], "\\1", None),
    ([], "${x:-'1'}", None),
    ([], "x=3", None),
    ([], "x+=1", None),
    ([], "x++", None),
    ([], "++x", None),
    ([], "x--", None),
    ([], "1/0", None),
    ([], "2 ** -1", None),
    ([], "08", None),
    ([], "1 +", None),
    ([("x", "y"), ("y", "z=1")], "x", None),
    ([("x", "1/0")], "x", None),
    ([("x", "5")], "x[0]", "5"),
    ([("x", "5")], "x[1]", "0"),
    ([("x", "5")], "x[1+1]", "0"),
    ([("x", "5"), ("i", "0")], "x[i]", "5"),
    ([], "unset[3]", "0"),
    ([("x", "5")], "x[0]+1", "6"),
    ([], "x[0]", "0"),
    ([("x", "5")], "x[i++]", None),
    ([("x", "5")], "x[0]++", None),
    ([("x", "5")], "++x[0]", None),
    ([("x", "5")], "x[0]=9", None),
    ([("x", "5")], "x[0]+=2", None),
    ([("x", "5")], "x[1/0]", None),
    ([("B", "9")], "0 && 2 ** (B[2 ** -1])", "0"),
    ([("B", "9")], "2 ** (B[2 ** -1])", None),
    ([("B", "9")], "B[2 ** -1]", None),
    ([("B", "9")], "0 && B[2 ** -1]", "0"),
    ([("B", "9")], "2 ** (B[0-1])", "1"),
    ([("B", "9")], "0 && 2 ** (B[0-1])", "0"),
]


def bash_arith(env, src):
    prefix = "".join(f"{k}={v!r}\n" for k, v in env)
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + "printf '%s' \"$(( " + src + " ))\"\n"],
        capture_output=True, text=True)
    return proc.stdout, proc.returncode


def _mutates(env, src):
    """True when evaluating ``src`` changes a variable in ``env``."""
    if not any(op in src for op in ("=", "++", "--")) and \
            not any(op in v for _, v in env for op in ("=", "++", "--")):
        return False
    prefix = "".join(f"{k}={v!r}\n" for k, v in env)
    # Recursive evaluation of a variable's text can mutate a name that
    # is not itself in ``env`` (``x=y``, ``y="z=1"`` sets ``z``), so
    # snapshot the whole environment before and after, not just ``env``.
    dump = "declare -p | grep -E '^declare ' | sort"
    def run(script):
        # Clean environment: the ambient one carries unrelated state
        # (and secrets) that must not leak into the comparison.
        return subprocess.run(["env", "-i", "PATH=/usr/bin:/bin",
                               "bash", "--noprofile", "--norc", "-c", script],
                              capture_output=True, text=True).stdout
    return run(prefix + dump + "\n") != \
        run(prefix + "$(( " + src + " )) 2>/dev/null; " + dump + "\n")


class WordExpansionArith(unittest.TestCase):
    def test_arith_matches_lean_guards(self):
        for env, src, expected in ARITH_CASES:
            with self.subTest(env=env, src=src):
                out, rc = bash_arith(env, src)
                if expected is None:
                    # Rejected forms either error in Bash (rc != 0) or
                    # mutate the environment (assignment / ++ / --),
                    # so they never print a pure expansion.
                    # Errors fail the command; assignments and
                    # ++ / -- succeed but change the environment.
                    self.assertTrue(rc != 0 or _mutates(env, src), (out, rc))
                else:
                    self.assertEqual((out, rc), (expected, 0))

    def test_arith_command_reached_environment(self):
        # An arithmetic error leaves the environment as it stood at
        # the failure: completed comma operands persist, the failing
        # operand never writes, and a skipped subscript index is
        # never checked.  Each row is (initial assignments, command,
        # expected status, expected value of B afterwards, or None
        # when B is unset).
        for init, src, status, b in [
                ("B=9", "(( B=2, 1 / 0 ))", 1, "2"),
                ("B=9", "(( B=2, 2 ** -1 ))", 1, "2"),
                ("B=9", "(( 0 && (B=2, 2 ** -1) ))", 1, "9"),
                ("B=2", "(( --B ** -1 ))", 1, "1"),
                ("B=2", "(( (B=5) ** -1 + 1 ))", 1, "5"),
                ("B=2", "(( B++, 2 ** -1 ))", 1, "3"),
                ("B=2", "(( 0 && (--B ** -1) ))", 1, "2"),
                ("B=2", "(( 2 ** (B= -1) ))", 1, "-1"),
                ("B=2", "(( 2 ** -1 + (B=5) ))", 1, "2"),
                ("B=9", "(( B=2, 1 / 0, C=3 ))", 1, "2"),
                ("B=0", "(( 2 ** (B[0-1]) ))", 0, "0"),
                ("B=0", "(( 0 && 2 ** (B[2 ** -1]) ))", 1, "0")]:
            with self.subTest(src=src):
                proc = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c",
                     init + "; " + src + "; rc=$?; "
                     "printf '%s %s' \"$rc\" \"${B-unset}\""],
                    capture_output=True, text=True)
                self.assertEqual(proc.stdout, f"{status} {b if b is not None else 'unset'}")
        # An error in a subscript that Bash evaluates ends the script.
        proc = subprocess.run(
            ["bash", "--noprofile", "--norc", "-c",
             "B=0; (( 2 ** (B[2 ** -1]) )); echo after"],
            capture_output=True, text=True)
        self.assertEqual((proc.stdout, proc.returncode), ("", 1))

    def test_arith_for_header_errors_match_lean_guards(self):
        # An arithmetic error in any `for (( … ))` header field
        # reports status 1, keeps the environment reached at the
        # failure, and lets the next command run: an init or test
        # failure skips the body and step, a step failure keeps the
        # completed body and step assignments and skips the next
        # test.  Each row is (script, status, B afterwards,
        # C afterwards).  The Lean side is the `runSrc` guard suite
        # in tests/ControlFlow.lean.
        for script, status, b, c in [
                ("B=9; C=9; for (( B=2, 1/0; 1; C=3 )); do C=4; done",
                 1, "2", "9"),
                ("B=9; C=9; for (( B=1; B=2, 2**-1; C=3 )); do C=4; done",
                 1, "2", "9"),
                ("B=9; C=9; for (( B=1; 1; B=2, 1/0 )); do C=4; done",
                 1, "2", "4")]:
            with self.subTest(script=script):
                proc = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c",
                     script + "; rc=$?; "
                     "printf '%s %s %s' \"$rc\" \"${B-unset}\" \"${C-unset}\""],
                    capture_output=True, text=True)
                self.assertEqual(proc.stdout, f"{status} {b} {c}")

    def test_mutating_forms_change_the_environment(self):
        for src in ("x=3", "x+=1", "x++", "++x", "x--"):
            with self.subTest(src=src):
                proc = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c",
                     "x=5; $(( " + src + " )); printf '%s' \"$x\"",
                    ], capture_output=True, text=True, check=True)
                self.assertNotEqual(proc.stdout, "5")


class WordExpansionTransforms(unittest.TestCase):
    def test_transforms_match_lean_guards(self):
        for value, transform, expected in TRANSFORM_CASES:
            with self.subTest(value=value, transform=transform):
                self.assertEqual(bash_transform(value, transform), expected)

    def test_non_ascii_is_locale_dependent(self):
        # The Lean fragment accepts the UTF-8 Latin-1 and
        # unchanged-multibyte cases above; outside a UTF-8 locale
        # Bash's answer changes, because
        # Bash's answer changes with the locale: é uppercases only in a
        # UTF-8 locale, and @Q prints it as a multibyte character there
        # but as two octal escapes in the C locale.
        self.assertEqual(bash_transform("é", "U", locale="C"), "é")
        self.assertEqual(bash_transform("é", "U", locale="C.UTF-8"), "É")
        self.assertEqual(bash_transform("é", "Q", locale="C"),
                         "$'\\303\\251'")
        self.assertEqual(bash_transform("é", "Q", locale="C.UTF-8"), "'é'")

# (value of V, word, expected character count). The Lean side is the
# ``staticLength?`` ``#guard`` suite in tests/Redirection.lean. Counts are
# characters, not bytes: a multibyte UTF-8 character counts once, which is
# why the table is pinned to a UTF-8 locale (in the C locale Bash counts
# bytes). ``None`` means V is unset; an unset variable counts as 0.
LENGTH_CASES = [
    (None, "héllo", 5),
    ("", "héllo", 5),
    ("héllo", "${V}", 5),
    ("héllo", "$V", 5),
    ("😀😀", "$V", 2),
    ("aé!", "a'b'$V", 5),
    ("hello", "${V:-héllo}", 5),
    ("x", "${V:-héllo}", 1),
    (None, "${V:-héllo}", 5),
    (None, "$V", 0),
]


def bash_length(value, word, locale="C.UTF-8"):
    # Bash has no ${#word} form, so the character count of a word's
    # expansion is measured by assigning it and taking ${#W}.
    prefix = "unset V\n" if value is None else f"V={value!r}\n"
    env = {k: v for k, v in os.environ.items() if k != "V"}
    env["LC_ALL"] = locale
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + "W=" + word + '\nprintf \'%s\' "${#W}"\n'],
        capture_output=True, text=True, check=True, env=env)
    return int(proc.stdout)


class WordExpansionStaticLength(unittest.TestCase):
    def test_lengths_match_lean_guards(self):
        for value, word, expected in LENGTH_CASES:
            with self.subTest(value=value, word=word):
                self.assertEqual(bash_length(value, word), expected)

    def test_count_is_characters_not_bytes(self):
        # In the C locale Bash counts bytes, so the UTF-8-pinned table
        # above does not transfer; Lean counts characters unconditionally.
        self.assertEqual(bash_length("héllo", "$V", locale="C"), 6)
        self.assertEqual(bash_length("héllo", "$V", locale="C.UTF-8"), 5)


# Tilde prefixes: (setup script, word, expected expansion). The Lean
# side is the `patExpand` tilde `#guard` suite in tests/Redirection.lean.
# `~` reads `HOME`, `~+` the current directory and `~-` the previous
# one; in Bash those are the shell's directory state, so the setup
# scripts `cd` into the directory being pinned (the Lean model reads
# the `PWD` / `OLDPWD` entries instead). A quoted `~` stays literal, a
# `~` produced by a parameter value is not re-scanned, and an unknown
# user name stays literal in Bash while the Lean model rejects every
# named stem outright. An unset `HOME` is not pinned here: Bash
# consults the user database, which `Env` does not model.
TILDE_CASES = [
    ("HOME=/h", "~", "/h"),
    ("HOME=/h", "~/x", "/h/x"),
    ("cd /tmp && PWD=/tmp", "~+", "/tmp"),
    ("cd /tmp && PWD=/tmp", "~+/x", "/tmp/x"),
    ("cd /tmp; cd /", "~-", "/tmp"),
    ("cd /tmp; cd /", "~-/x", "/tmp/x"),
    ("HOME=/h", "~definitely-no-such-user-9f3", "~definitely-no-such-user-9f3"),
    ("HOME=/h", '"~"', "~"),
    ("HOME=/h", "'~'", "~"),
    ("HOME=/h", '"~+"', "~+"),
    ("HOME=/h X=abc", "~$X", "~abc"),
    ("HOME=/h", "$HOME/~", "/h/~"),
]


def bash_tilde(setup, word):
    env = {k: v for k, v in os.environ.items()
           if k not in ("HOME", "PWD", "OLDPWD")}
    env["LC_ALL"] = "C.UTF-8"
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         setup + "\n" + "printf '<%s>\\n' " + word + "\n"],
        capture_output=True, text=True, check=True, env=env)
    return proc.stdout.rstrip("\n")[1:-1]


class WordExpansionTilde(unittest.TestCase):
    def test_tilde_matches_lean_guards(self):
        for setup, word, expected in TILDE_CASES:
            with self.subTest(setup=setup, word=word):
                self.assertEqual(bash_tilde(setup, word), expected)


# `[[ ]]` conditional cases: (script, expected status). The Lean side
# of this table is the `#guard` suite at the end of
# tests/ControlFlow.lean. Regex (`=~`) is not modelled in Lean, so it
# has no Lean guard and is pinned here only as a Bash-side fact.
CONDITIONAL_CASES = [
    ("X=hello; [[ $X = h* ]]", 0),
    ("X=hello; [[ $X == h* ]]", 0),
    ("X=hello; [[ $X != h* ]]", 1),
    ('X=hello; [[ $X = "h*" ]]', 1),
    ("X=hello; [[ $X = 'h*' ]]", 1),
    (r"X=hello; [[ $X = h\* ]]", 1),
    (r"X=hello; [[ $X = \h* ]]", 0),
    ("X='h*'; [[ $X = h* ]]", 0),
    ('X=\'h*\'; [[ $X = "h*" ]]', 0),
    ("X='h*'; [[ $X != h* ]]", 1),
    ('X=hello; PAT="h*"; [[ $X = $PAT ]]', 0),
    ('X=hello; PAT="h*"; [[ $X = "$PAT" ]]', 1),
    ('X=hello; PAT="h*"; [[ $X != $PAT ]]', 1),
    ("X=hello; [[ $X = h${UNSET}* ]]", 0),
    ("X=hello; [[ $X = $UNSET ]]", 1),
    ("X=hello; [[ $X = $((1))h* ]]", 1),
    ("X=hello; [[ $X = h* && $X = *o ]]", 0),
    ("X=hello; [[ ! $X = h* ]]", 1),
    ("X=hello; [[ $X = h?llo ]]", 0),
    ("X=hello; [[ $X = [h]ello ]]", 0),
    ("X=hello; [[ $X = [!h]ello ]]", 1),
    ("X=hello; [[ $X = [a-z]ello ]]", 0),
    ("X=hello; [[ $X = h* || $X = zz ]]", 0),
    ("[[ 5 -eq 5 ]]", 0),
    ("[[ 5 -eq 06 ]]", 1),
    ("[[ 0x5 -eq 5 ]]", 0),
    ("[[ 010 -eq 8 ]]", 0),
    ("[[ 2#10 -eq 2 ]]", 0),
    ("[[ -5 -lt 0 ]]", 0),
    ("[[ 1+1 -eq 2 ]]", 0),
    ("X=hello; [[ $X -eq 1 ]]", 1),
    ("X=hello; [[ $X -ne 1 ]]", 0),
    ("X=hello; [[ $X -lt 6 ]]", 0),
    ("X=hello; [[ $X -gt 6 ]]", 1),
    ('[[ "" -eq 0 ]]', 0),
    ("[[ $UNSET -eq 0 ]]", 0),
    ("X=05; [[ $X -eq 5 ]]", 0),
    ("[[ 9223372036854775807 -eq 9223372036854775807 ]]", 0),
    ("[[ 9223372036854775808 -eq 9223372036854775808 ]]", 0),
    ("X=5; [[ $X -eq 5 ]]", 0),
    ("X=5; [[ $X -ne 6 ]]", 0),
    ("X=5; [[ $X -le 5 ]]", 0),
    ("X=5; [[ $X -ge 6 ]]", 1),
    ('X=hello; [[ $X < "i" ]]', 0),
    ('X=hello; [[ $X > "i" ]]', 1),
]


def bash_conditional(script):
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c", script],
        capture_output=True, text=True)
    return proc.returncode


class WordExpansionConditionals(unittest.TestCase):
    def test_conditionals_match_lean_guards(self):
        for script, expected in CONDITIONAL_CASES:
            with self.subTest(script=script):
                self.assertEqual(bash_conditional(script), expected)

    def test_regex_is_not_static(self):
        # Regex matching is outside the Lean fragment (the Lean guards
        # assert `none`); pin the Bash side only.
        self.assertEqual(bash_conditional("X=hello; [[ $X =~ ^h ]]"), 0)


if __name__ == "__main__":
    unittest.main()
