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
    ({"X": "ab", "P": "a*"}, "${X^^$P}", "Ab"),
    ({"X": ""}, "${X^^}", ""),
    ({"X": "1"}, "${X^^}", "1"),
    ({"X": "éèê"}, "${X^^}", "ÉÈÊ"),
    ({"X": "éèê"}, "${X,,}", "éèê"),
    ({"X": "éèê"}, "${X~~}", "ÉÈÊ"),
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

    def test_empty_patterns_are_not_static(self):
        # Bash 5.2 distinguishes the two empty forms: an unquoted
        # expansion that yields nothing acts like no pattern at all,
        # while a quoted empty pattern matches nothing. The fragment
        # rejects both as unstatically determined; the Lean guards
        # assert ``none`` for ``$UNSET`` and ``""`` patterns.
        self.assertEqual(bash_case({"X": "hello"}, "${X^^$UNSET}"), "HELLO")
        self.assertEqual(bash_case({"X": "hello"}, r'${X^^""}'), "hello")


# (environment assignments, expression, expected expansion)
# The Lean side of this table is the ``patExpand`` substring and
# ``@``-transform ``#guard`` suite in tests/Redirection.lean. X is
# unset explicitly so the result does not depend on the ambient
# environment. Rejected expressions (``None``) are ones Bash 5.2
# reports as bad substitutions or arithmetic, or ones the fragment
# rejects by design (non-literal bounds, the state-dependent
# transforms); the Lean guards assert ``none`` for those.
SUBSTRING_TRANSFORM_CASES = [
    ({"X": "hello"}, "${X:0}", "hello"),
    ({"X": "hello"}, "${X:1}", "ello"),
    ({"X": "hello"}, "${X:1:2}", "el"),
    ({"X": "hello"}, "${X:1: -1}", "ell"),
    ({"X": "hello"}, "${X:1:-1}", "ell"),
    ({"X": "hello"}, "${X:1: -2}", "el"),
    ({"X": "hello"}, "${X:1: -3}", "e"),
    ({"X": "hello"}, "${X:1: -4}", ""),
    ({"X": "hello"}, "${X:1: -5}", None),
    ({"X": "hello"}, "${X:0: -1}", "hell"),
    ({"X": "hello"}, "${X:0: -5}", ""),
    ({"X": "hello"}, "${X:0: -6}", None),
    ({"X": "hello"}, "${X:2: -2}", "l"),
    ({"X": "hello"}, "${X:2: -3}", ""),
    ({"X": "hello"}, "${X: -2}", "lo"),
    ({"X": "hello"}, "${X: -5}", "hello"),
    ({"X": "hello"}, "${X: -6}", ""),
    ({"X": "hello"}, "${X: -2:1}", "l"),
    ({"X": "hello"}, "${X: -2:2}", "lo"),
    ({"X": "hello"}, "${X: -5:2}", "he"),
    ({"X": "hello"}, "${X:99}", ""),
    ({"X": "hello"}, "${X:5:1}", ""),
    ({"X": "hello"}, "${X:1:2 }", "el"),
    ({"X": "hello"}, "${X: 1:2}", "el"),
    ({"X": "hello"}, "${X: 1}", "ello"),
    ({"X": "hello"}, "${X:1 }", "ello"),
    ({"X": "hello"}, "${X:1: }", ""),
    ({"X": "hello"}, "${X: }", "hello"),
    ({"X": "hello"}, "${X:1:}", ""),
    ({"X": "hello"}, "${X:1: +2}", "el"),
    ({"X": "hello"}, "${X:1:0}", ""),
    ({"X": "hello"}, "${X:1:-0}", ""),
    ({"X": "hello"}, "${X:1:99999999999999999999}", "ello"),
    ({"X": "hello"}, "${X:99999999999999999999}", ""),
    ({"X": "hello"}, "${X:010}", ""),
    ({"X": "hello"}, "${X:1:010}", "ello"),
    ({"X": "hello"}, "${X:1:01}", "e"),
    ({"X": "hello"}, "${X:1:00}", ""),
    ({"X": "hello"}, "${X:1:08}", None),
    ({"X": "hello"}, "${X:1:09}", None),
    ({"X": "hello"}, "${X:1x}", None),
    ({"X": "hello"}, "${X:1:1x}", None),
    ({"X": "hello"}, "${X:}", None),
    ({"X": "hello"}, "${X:1:2:3}", None),
    ({"X": "hello"}, "${X:0-2}", "lo"),  # arithmetic in Bash; fragment rejects
    ({"X": "hello"}, "${X:1: $Y}", ""),
    ({"X": "hello", "Y": "2"}, "${X:1:$Y}", "el"),
    ({"X": "hello"}, "${X:$Y:2}", "he"),
    ({"X": "héllo"}, "${X:1:2}", "él"),
    ({"X": "héllo"}, "${X:1: -1}", "éll"),
    ({"X": "héllo"}, "${X: -2}", "lo"),
    ({"X": "héllo"}, "${X: -5:2}", "hé"),
    ({}, "${X:0}", ""),
    ({"X": ""}, "${X:0}", ""),
    ({"X": "hello"}, "${X@U}", "HELLO"),
    ({"X": "hello"}, "${X@L}", "hello"),
    ({"X": "hello"}, "${X@u}", "Hello"),
    ({"X": "aAbB1!x"}, "${X@U}", "AABB1!X"),
    ({"X": "aAbB1!x"}, "${X@L}", "aabb1!x"),
    ({"X": "aAbB1!x"}, "${X@u}", "AAbB1!x"),
    ({"X": "héllo"}, "${X@U}", "HÉLLO"),
    ({"X": "héllo"}, "${X@L}", "héllo"),
    ({"X": "héllo"}, "${X@u}", "Héllo"),
    ({"X": "1abc"}, "${X@u}", "1abc"),
    ({"X": " abc"}, "${X@u}", " abc"),
    ({"X": "éllo"}, "${X@u}", "Éllo"),
    ({"X": "ßeta"}, "${X@U}", "ßETA"),
    ({"X": "ßeta"}, "${X@L}", "ßeta"),
    ({"X": "Ÿes"}, "${X@U}", "ŸES"),
    ({"X": "Ÿes"}, "${X@L}", "ÿes"),
    ({}, "${X@U}", ""),
    ({}, "${X@Q}", ""),
    ({"X": ""}, "${X@Q}", "''"),
    ({"X": "hello"}, "${X@Q}", "'hello'"),
    ({"X": "a b"}, "${X@Q}", "'a b'"),
    ({"X": "o'brien"}, "${X@Q}", "'o'\\''brien'"),
    ({"X": "'"}, "${X@Q}", "\\'"),
    ({"X": "''"}, "${X@Q}", "''\\'''\\'''"),
    ({"X": "'x"}, "${X@Q}", "''\\''x'"),
    ({"X": "x'"}, "${X@Q}", "'x'\\'''"),
    ({"X": "héllo"}, "${X@Q}", "'héllo'"),
    ({"X": "a\tb"}, "${X@Q}", "$'a\\tb'"),
    ({"X": "a\nb"}, "${X@Q}", "$'a\\nb'"),
    ({"X": "a\\b"}, "${X@Q}", "'a\\b'"),
    ({"X": "a$b"}, "${X@Q}", "'a$b'"),
]


def bash_substring(env, expr):
    # Values go through the process environment so control bytes
    # (tab, newline, backslash) survive verbatim; ``unset`` first so
    # a missing name is unset rather than ambient.
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         f"printf '%s' \"{expr}\"\n"],
        capture_output=True, text=True,
        env={**{k: v for k, v in os.environ.items() if k not in ("X", "Y")},
             **env})
    return proc


class WordExpansionSubstringTransform(unittest.TestCase):
    def test_substring_and_transforms_match_lean_guards(self):
        for env, expr, expected in SUBSTRING_TRANSFORM_CASES:
            with self.subTest(env=env, expr=expr):
                proc = bash_substring(env, expr)
                if expected is None:
                    # A bad substitution or arithmetic error: Bash prints
                    # nothing on stdout and fails, matching the Lean
                    # guards asserting ``none``.
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertEqual(proc.stdout, "")
                else:
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    self.assertEqual(proc.stdout, expected)

    def test_arithmetic_and_state_transforms_are_not_static(self):
        # Bash evaluates bounds as arithmetic and the other transforms
        # read shell state; the Lean guards assert ``none`` for those
        # rather than approximating them.
        self.assertEqual(bash_substring({"X": "hello"}, "${X:0-2}").stdout, "lo")
        for expr in ("${X@E}", "${X@A}", "${X@P}", "${X@a}", "${X@K}", "${X@k}"):
            proc = bash_substring({"X": "hello"}, expr)
            self.assertEqual(proc.returncode, 0, proc.stderr)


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


if __name__ == "__main__":
    unittest.main()
