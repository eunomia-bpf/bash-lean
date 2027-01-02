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


# (environment assignments in order, unquoted, expression, expected or None)
# ``unquoted`` is true only for the ``@`` cases whose Bash side is
# probed as separate words; every other case is probed quoted, so
# that ``*`` keeps its ``IFS`` join instead of being split again.
# The Lean side is the ``namesWord`` / ``namesWordQuoted`` ``#guard``
# suite in tests/Redirection.lean. Names come out bytewise sorted,
# each once. ``IFS`` is unset unless listed. Both ``*`` and quoted
# ``@`` join with the first character of ``IFS`` (a space when
# unset). ``None`` expected means Bash reports a bad substitution
# (digit-led stem) and the Lean guards assert
# ``none``. Unquoted ``@`` expands to separate words, which have no
# single-string expansion, so those cases pin the Bash side of the
# word-splitting only: the expected value is the words joined with
# newlines, and the Lean guards assert ``none`` there.
NAMES_CASES = [
    ([("apple", "1"), ("apple2", "2"), ("apple_pie", "3"), ("mango", "4")],
     False, "${!a*}", "apple apple2 apple_pie"),
    ([("apple", "1"), ("apple2", "2"), ("apple_pie", "3"), ("mango", "4")],
     True, "${!a@}", "apple\napple2\napple_pie"),
    ([("apple", "1"), ("apple2", "2"), ("apple_pie", "3")],
     False, "${!apple*}", "apple apple2 apple_pie"),
    ([("apple", "1"), ("apple2", "2"), ("apple_pie", "3")],
     True, "${!apple2@}", "apple2"),
    ([("apple", "1"), ("apple2", "2"), ("apple_pie", "3")],
     False, "${!apple_*}", "apple_pie"),
    ([("apple", "1"), ("mango", "2"), ("banana", "3")],
     False, "${!m*}", "mango"),
    ([("apple", "1"), ("mango", "2"), ("banana", "3")],
     False, "${!q*}", ""),
    ([("apple", "1"), ("mango", "2"), ("banana", "3")],
     True, "${!q@}", ""),
    ([], False, "${!a*}", ""),
    ([], True, "${!a@}", ""),
    ([("apple", "1"), ("Apricot", "2")], False, "${!a*}", "apple"),
    ([("apple", "1"), ("Apricot", "2")], False, "${!A*}", "Apricot"),
    ([("apple2", "1"), ("apple", "2"), ("apple_pie", "3")],
     False, "${!a*}", "apple apple2 apple_pie"),
    ([("apple_pie", "1"), ("apple2", "2"), ("apple", "3")],
     False, "${!a*}", "apple apple2 apple_pie"),
    ([("apricot", "1"), ("apple", "2"), ("mango", "3")],
     False, "${!a*}", "apple apricot"),
    ([("aB", "1"), ("aA", "2"), ("aa", "3"), ("a1", "4"), ("a_", "5")],
     False, "${!a*}", "a1 aA aB a_ aa"),
    ([("x1", "1"), ("x10", "2"), ("x2", "3"), ("x20", "4")],
     False, "${!x*}", "x1 x10 x2 x20"),
    ([("IFS", ":"), ("apple", "1"), ("apple2", "2"), ("apple_pie", "3")],
     False, "${!a*}", "apple:apple2:apple_pie"),
    ([("IFS", ": "), ("apple", "1"), ("apple2", "2")],
     False, "${!a*}", "apple:apple2"),
    ([("IFS", ":"), ("apple", "1"), ("apple2", "2"), ("apple_pie", "3")],
     True, "${!a@}", "apple\napple2\napple_pie"),
    ([("IFS", " "), ("apple", "1"), ("apple2", "2")],
     False, "${!a*}", "apple apple2"),
    ([("IFS", ""), ("apple", "1"), ("apple2", "2"), ("apple_pie", "3")],
     False, "${!a*}", "appleapple2apple_pie"),
    ([("IFS", ""), ("apple", "1"), ("apple2", "2")],
     True, "${!a@}", "apple\napple2"),
    ([("IFS", " :"), ("apple", "1"), ("apple2", "2")],
     False, "${!a*}", "apple apple2"),
    ([("apple", "1"), ("apple2", "2"), ("apple_pie", "3"), ("mango", "4")],
     False, "${!a@}", "apple apple2 apple_pie"),
    ([("IFS", ":"), ("apple", "1"), ("apple2", "2"), ("apple_pie", "3")],
     False, "${!a@}", "apple:apple2:apple_pie"),
    ([("IFS", ""), ("apple", "1"), ("apple2", "2")],
     False, "${!a@}", "apple apple2"),
    ([("apple2", "1"), ("apple", "2")],
     False, "${!a@}", "apple apple2"),
    ([("apple", "1")], False, "${!q@}", ""),
    ([], False, "${!a@}", ""),
    ([("apple", "1")], True, "${!1a@}", None),
    ([("apple", "1")], True, "${!1*}", None),
    ([("apple", "1"), ("banana", "2")], True, "${!*}", ""),
    ([("apple", "1"), ("banana", "2")], False, "${!@}", ""),
]


def bash_names(assignments, unquoted, expr):
    prefix = "".join(f"{k}={v!r}\n" for k, v in assignments)
    if unquoted:
        # Unquoted ``@``: one word per line.
        script = prefix + f"printf '%s\\n' {expr}\n"
    else:
        # Quoted: assign, then print the single value. ``*`` joins
        # with the first ``IFS`` character, which word splitting
        # would undo if printed unquoted.
        script = prefix + f"x=\"{expr}\"\nprintf '%s' \"$x\"\n"
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c", script],
        capture_output=True, text=True,
        env={"PATH": "/usr/bin:/bin", "LC_ALL": "C.UTF-8"})
    if proc.returncode != 0:
        return None
    out = proc.stdout
    if unquoted:
        out = out[:-1] if out.endswith("\n") else out
    return out


class WordExpansionNames(unittest.TestCase):
    def test_prefix_names_match_lean_guards(self):
        for assignments, unquoted, expr, expected in NAMES_CASES:
            with self.subTest(assignments=assignments, unquoted=unquoted, expr=expr):
                self.assertEqual(bash_names(assignments, unquoted, expr), expected)


if __name__ == "__main__":
    unittest.main()
