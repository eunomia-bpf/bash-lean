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
                ("a*", "Ab]"), ("+(a)", "Ab]"), ("@(a|b)", "AB]"), ("[[:alpha:]]", "AB]"),
                ("[[.a.]]", "Ab]"), (r"[a\-c]", "Ab]"), ("ab", "ab]")]:
            with self.subTest(pattern=pattern):
                self.assertEqual(bash_case({"X": "ab]"}, "${X^^" + pattern + "}"), expected)

    def test_empty_patterns_are_not_static(self):
        # Bash 5.2 distinguishes the two empty forms: an unquoted
        # expansion that yields nothing acts like no pattern at all,
        # while a quoted empty pattern matches nothing. The fragment
        # rejects both as unstatically determined; the Lean guards
        # assert ``none`` for ``$UNSET`` and ``""`` patterns.
        self.assertEqual(bash_case({"X": "hello"}, "${X^^$UNSET}"), "HELLO")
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
# Lengths and offsets are decimal literals only (a leading zero reads
# as octal, as in Bash arithmetic). Bounds Bash would evaluate as
# arithmetic (``${X:Y}``, ``${X:1+1}``, ``${X:0x2}``, ``${X:x}``) are
# outside this static fragment: the Lean guards assert ``none`` there.
SUBSTRING_CASES = [
    ("hello", "1", "3", "ell"),
    ("hello", "1", None, "ello"),
    ("hello", "0", None, "hello"),
    ("hello", "5", "1", ""),
    ("hello", "6", None, ""),
    ("hello", "1", "0", ""),
    ("hello", " 1 ", " 3 ", "ell"),
    ("hello", " +1 ", None, "ello"),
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
    ("hello", "010", None, ""),
    ("hello", "08", None, None),
    ("hello", "1.5", None, None),
    ("hello", "1", "2x", None),
]


def bash_substring(value, offset, length):
    prefix = "unset X\n" if value is None else f"X={value!r}\n"
    expr = "${X:" + offset + ("" if length is None else ":" + length) + "}"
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
]


def bash_indirect(referrer, target, expr):
    prefix = f"REF={referrer!r}\n"
    prefix += "unset X\n" if target is None else f"X={target!r}\n"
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


# (environment assignments, expression, expected expansion)
# The Lean side is the ``transformWord`` ``#guard`` suite in
# tests/Redirection.lean. Values are ASCII only: the Lean fragment
# rejects non-ASCII values for the case and quoting transforms (the
# result depends on the locale, which ``Env`` does not determine).
# Assignments go through ``printf '%b'`` so backslash bytes reach Bash
# exactly as written here.
TRANSFORM_CASES = [
    ({"X": "Hello World"}, "${X@U}", "HELLO WORLD"),
    ({"X": "Hello World"}, "${X@L}", "hello world"),
    ({"X": "hello World"}, "${X@u}", "Hello World"),
    ({"X": "1abc"}, "${X@u}", "1abc"),
    ({"X": "AbC"}, "${X@L}", "abc"),
    ({}, "${X@U}", ""),
    ({"X": ""}, "${X@U}", ""),
    ({"X": "hello"}, "${X@Q}", "'hello'"),
    ({"X": "it's"}, "${X@Q}", "'it'\\''s'"),
    ({"X": ""}, "${X@Q}", "''"),
    ({"X": 'a"b'}, "${X@Q}", "'a\"b'"),
    ({"X": "a\\b"}, "${X@Q}", "'a\\b'"),
    ({}, "${X@Q}", ""),
    ({"X": "a\tb"}, "${X@Q}", "$'a\\tb'"),
    ({"X": "a\x01b"}, "${X@Q}", "$'a\\001b'"),
    ({"X": "a\x7fb"}, "${X@Q}", "$'a\\177b'"),
    ({"X": "a\rb"}, "${X@Q}", "$'a\\rb'"),
    ({"X": "a\x1bb"}, "${X@Q}", "$'a\\Eb'"),
    ({"X": "a'b\x01c"}, "${X@Q}", "$'a\\'b\\001c'"),
    ({"X": "a\\b\x01"}, "${X@Q}", "$'a\\\\b\\001'"),
    ({"X": "hello"}, "${X@A}", "X='hello'"),
    ({"X": "it's"}, "${X@A}", "X='it'\\''s'"),
    ({"X": "a\tb"}, "${X@A}", "X=$'a\\tb'"),
    ({"X": ""}, "${X@A}", "X=''"),
    ({}, "${X@A}", ""),
    ({"X": "a\\nb"}, "${X@E}", "a\nb"),
    ({"X": "a\\tb"}, "${X@E}", "a\tb"),
    ({"X": "a\\eb"}, "${X@E}", "a\x1bb"),
    ({"X": "a\\\\b"}, "${X@E}", "a\\b"),
    ({"X": "a\\qb"}, "${X@E}", "a\\qb"),
    ({"X": "a\\1b"}, "${X@E}", "a\x01b"),
    ({"X": "a\\12b"}, "${X@E}", "a\nb"),
    ({"X": "a\\x41b"}, "${X@E}", "aAb"),
    ({"X": "a\\x4"}, "${X@E}", "a\x04"),
    ({"X": "a\\x"}, "${X@E}", "a\\x"),
    ({"X": "a\\xg"}, "${X@E}", "a\\xg"),
    ({"X": "a\\ b"}, "${X@E}", "a\\ b"),
    ({"X": "a\\'b"}, "${X@E}", "a'b"),
    ({"X": 'a\\"b'}, "${X@E}", 'a"b'),
    ({"X": "a\\rb"}, "${X@E}", "a\rb"),
    ({"X": "a\\"}, "${X@E}", "a\\"),
    ({"X": "a'b"}, "${X@E}", "a'b"),
    ({}, "${X@E}", ""),
]


def bash_transform(env, expr):
    assignments = "".join(f"{k}=$(printf '%b' {v!r})\n" for k, v in env.items())
    # Byte mode: ``text=True`` would translate ``\r`` and reject raw
    # 0xff bytes, both of which @E/@Q can produce.
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         "unset X\n" + assignments + f"printf '%s' \"{expr}\"\n"],
        capture_output=True, check=True,
        env={"PATH": "/usr/bin:/bin", "LC_ALL": "C"})
    return proc.stdout.decode("latin-1")


class WordExpansionTransforms(unittest.TestCase):
    def test_transforms_match_lean_guards(self):
        for env, expr, expected in TRANSFORM_CASES:
            with self.subTest(env=env, expr=expr):
                self.assertEqual(bash_transform(env, expr), expected)

    def test_overflow_escapes_reject(self):
        # An octal value >= 256 is an error in Bash (the expansion stops
        # there) and ``none`` in the Lean fragment; 255 wraps as a byte.
        self.assertEqual(bash_transform({"X": "a\\400b"}, "${X@E}"), "a")
        self.assertEqual(bash_transform({"X": "a\\777b"}, "${X@E}"), "a\xffb")


if __name__ == "__main__":
    unittest.main()
