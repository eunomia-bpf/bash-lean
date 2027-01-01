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


# (value of V, transform, expected expansion) for ${V@U}, ${V@L}, ${V@u},
# ${V@Q}. ``None`` means V is unset. The expected values are the ones the
# ``trWord`` guards in tests/Redirection.lean assert for the same inputs.
# @Q is byte-wise in the C locale: printable ASCII (32-126) takes single
# quotes, any other byte takes $'…' with named escapes and three-digit
# octal escapes. The UTF-8 locale instead treats multibyte characters as
# printable, so that case is pinned separately below under LC_ALL=C.
TRANSFORM_CASES = [
    ("hello World", "U", "HELLO WORLD"),
    ("MiXeD 123 !", "L", "mixed 123 !"),
    ("hello World", "u", "Hello World"),
    ("aBC d", "u", "ABC d"),
    ("1ab", "u", "1ab"),
    (None, "U", ""),
    (None, "L", ""),
    (None, "u", ""),
    ("é", "U", "É"),
    ("É", "L", "é"),
    ("÷", "U", "÷"),
    ("×", "L", "×"),
    ("abc", "Q", "'abc'"),
    ("", "Q", "''"),
    ("a b", "Q", "'a b'"),
    ("a'b", "Q", "'a'\\''b'"),
    ("a\\b", "Q", "'a\\b'"),
    (None, "Q", ""),
    ("a\nb", "Q", "$'a\\nb'"),
    ("a\tb", "Q", "$'a\\tb'"),
    ("a\x01b", "Q", "$'a\\001b'"),
    ("a\x7fb", "Q", "$'a\\177b'"),
    ("é", "Q", "'é'"),
]


def bash_transform(value, transform, locale="C.UTF-8"):
    # Build V from octal bytes so control/high bytes survive the round
    # trip, and pin the locale: @Q treats multibyte characters as
    # printable only in a UTF-8 locale, while the Lean quoter is
    # byte-wise.
    if value is None:
        prefix = "unset V\n"
    else:
        octal = "".join("\\%03o" % byte for byte in value.encode("utf-8"))
        prefix = "V=$'%s'\n" % octal
    env = {k: v for k, v in os.environ.items() if k != "V"}
    env["LC_ALL"] = locale
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + 'printf \'%s\' "${V@' + transform + '}"\n'],
        capture_output=True, text=True, check=True, env=env)
    return proc.stdout


class WordExpansionTransforms(unittest.TestCase):
    def test_transforms_match_lean_guards(self):
        for value, transform, expected in TRANSFORM_CASES:
            with self.subTest(value=value, transform=transform):
                self.assertEqual(bash_transform(value, transform), expected)

    def test_quote_high_byte_in_c_locale(self):
        # Byte-wise quoting: a UTF-8 é is two non-printable bytes in the
        # C locale, matching the Lean `quoteBytes` guard.
        self.assertEqual(bash_transform("é", "Q", locale="C"),
                         "$'\\303\\251'")
