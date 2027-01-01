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


# Substring cases: (initial value of V, offset, length-or-None, expected).
# ``None`` value means V is unset; ``None`` length means no ``:length``.
SUBSTRING_CASES = [
    ("hello", "1", "3", "ell"),
    ("hello", "2", None, "llo"),
    ("hello", " -2", None, "lo"),
    ("hello", "0", "99", "hello"),
    ("hello", "99", None, ""),
    ("hello", "1", " -1", "ell"),
    ("hello", "1", "0", ""),
    ("hello", " +1", "2", "el"),
    (None, "1", None, ""),
    ("hello", " -99", None, ""),
    ("hello", "1", " -4", ""),
]


def bash_substring(value, offset, length):
    prefix = "unset V\n" if value is None else f"V={value!r}\n"
    expr = f"${{V:{offset}" + (f":{length}" if length is not None else "") + "}"
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + f"printf '%s' \"{expr}\"\n"],
        capture_output=True, text=True, check=True,
        env={k: v for k, v in os.environ.items() if k != "V"})
    return proc.stdout


class WordExpansionSubstring(unittest.TestCase):
    def test_substring_matches_lean_guards(self):
        for value, offset, length, expected in SUBSTRING_CASES:
            with self.subTest(value=value, offset=offset, length=length):
                self.assertEqual(bash_substring(value, offset, length), expected)


if __name__ == "__main__":
    unittest.main()
