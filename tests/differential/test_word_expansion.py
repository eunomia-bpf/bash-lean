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


# Case conversion: (initial value of X, expression, expected expansion).
# ``None`` means X is unset. The expected value is what GNU Bash prints
# and what the matching ``caseWord`` guard in tests/Redirection.lean
# asserts for the same input.
CASE_CONVERSION = [
    ("hello", "${X^}", "Hello"),
    ("hello", "${X^^}", "HELLO"),
    ("HELLO", "${X,}", "hELLO"),
    ("HELLO", "${X,,}", "hello"),
    ("hello", "${X~}", "Hello"),
    ("hello", "${X~~}", "HELLO"),
    ("AbCdE", "${X~~}", "aBcDe"),
    ("éclair", "${X^^}", "ÉCLAIR"),
    (None, "${X^^}", ""),
    ("", "${X^}", ""),
    ("hello", "${X^^l}", "heLLo"),
    ("hello", "${X^e}", "hello"),
    ("hello", "${X^^*}", "HELLO"),
    ("hello", "${X^^?}", "HELLO"),
    ("abcabc", "${X^^[ab]}", "ABcABc"),
    ("abcabc", "${X^^[^a]}", "aBCaBC"),
    ("hello", "${X^^h*}", "Hello"),
    ("hello", "${X^^h?}", "hello"),
    ("AbCdE", "${X~~[b-d]}", "ABCDE"),
    ("hello", "${X^^[z-a]}", "hello"),
    ("hello", "${X^^'h*'}", "hello"),
    ("hello", "${X^^\\\\h}", "hello"),
    ("hello", '${X^^"h*"}', "hello"),
]


def bash_case(value, expr, extra=""):
    prefix = "unset X\n" if value is None else f"X={value!r}\n"
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + extra + f"printf '%s' \"{expr}\"\n"],
        capture_output=True, text=True, check=True,
        env={k: v for k, v in os.environ.items() if k != "X"},
        timeout=10)
    return proc.stdout


class CaseConversion(unittest.TestCase):
    def test_case_conversion_matches_lean_guards(self):
        for value, expr, expected in CASE_CONVERSION:
            with self.subTest(value=value, expr=expr):
                self.assertEqual(bash_case(value, expr), expected)

    def test_unquoted_parameter_pattern_is_rescanned_as_glob(self):
        # $P expands, then its text is re-scanned as an unquoted glob.
        self.assertEqual(
            bash_case("hello", "${X^^$P}", "P='h*'\n"), "Hello")
        self.assertEqual(
            bash_case("hello", "${X^^$P}", "P='[he]'\n"), "HEllo")
        self.assertEqual(
            bash_case("hello", "${X^^$P}", "P='h\\*'\n"), "hello")
