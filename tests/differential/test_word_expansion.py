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


# (initial value of X, expected `${#X}` under a UTF-8 locale)
# The Lean side of this table is the ``staticLength?`` guards in
# tests/Redirection.lean. Bash 5.2 counts characters in a multibyte
# locale and bytes in the C locale, so the table pins a UTF-8 locale
# explicitly. ``None`` means X is unset.
LENGTH_CASES = [
    (None, 0),
    ("", 0),
    ("hello", 5),
    ("héllo", 5),
    ("日本語", 3),
    ("a\nb", 3),
    ("  x  ", 5),
]


def bash_length(value):
    # Assign via a quoted heredoc-free form: read the value from a NUL-safe
    # base64 payload so newlines and multibyte characters survive intact.
    import base64
    if value is None:
        prefix = "unset X\n"
    else:
        payload = base64.b64encode(value.encode()).decode()
        prefix = f"X=$(printf %s {payload!r} | base64 -d)\n"
    proc = subprocess.run(
        ["bash", "-c", prefix + 'printf "%s" "${#X}"'],
        capture_output=True, text=True,
        env={"LC_ALL": "en_US.utf8", "PATH": os.environ.get("PATH", "")},
    )
    if proc.returncode != 0:
        raise AssertionError(f"bash failed: {proc.stderr}")
    return proc.stdout


class WordExpansionLength(unittest.TestCase):
    def test_static_length_matches_lean_guards(self):
        for value, expected in LENGTH_CASES:
            with self.subTest(value=value):
                self.assertEqual(bash_length(value), str(expected))


if __name__ == "__main__":
    unittest.main()
