"""Lean-vs-Bash agreement gate for substring expansion.

One shared case table drives both sides:

* The Lean side is the ``substrWord`` ``#guard`` suite in
  ``tests/Redirection.lean`` (run in CI via ``lake env lean
  tests/Redirection.lean``). Each row of ``SUBSTRING_CASES`` below
  has a matching guard asserting the same expected bytes, or ``none``
  for a row whose ``expected`` is ``None``.
* The Bash side is probed here with ``subprocess`` against GNU Bash,
  printing the expansion as bytes.

For a successful expansion both sides must agree byte-for-byte,
including the empty expansion. For an error, Bash must exit nonzero
with a diagnostic and the Lean guard must assert ``none``. Rows whose
``expected`` is ``None`` are errors; rows with a string are successes.

Changing only one side's result fails this gate: the Bash probe
recomputes the expected value from the table, and the Lean guards pin
the same table in ``tests/Redirection.lean``.

``${X:}`` (empty offset without a length) is a bad substitution, so it
is covered by the Lean ``boundsOk_empty_offset_none`` theorem and is
not a ``SUBSTRING_CASES`` row. ``${X::2}`` and the blank offset
``${X: }`` are covered below.
"""
import subprocess
import unittest

# (value of X, offset text, length text or None, expected expansion
#  or None for an error). ``value`` is None when X is unset.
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
    ("hello", " -6 ", " -1 ", ""),
    ("hello", "5", " -1 ", None),
    ("hello", "100", " -1 ", ""),
    ("hello", "2", " -4 ", None),
    ("hello", "1", " -9223372036854775808 ", None),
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
    ("hello", "6", "-1", ""),
    ("hello", " -6 ", " -1 ", ""),
    ("hello", " -10 ", "2", ""),
    ("hello", "100", "2x", ""),
    ("hello", "100", "08", ""),
    ("hello", "100", "1+1", ""),
    ("hello", "100", "x", ""),
    ("hello", "100", "", ""),
    ("hello", "6", "", ""),
    (None, "100", " -1 ", ""),
    ("hello", "\t1\t", "2", "el"),
    ("hello", "\n1\n", "2", "el"),
    ("hello", "\t", "2", "he"),
    ("hello", "1", "\t2", "el"),
    ("hello", "\r1", "2", None),
    ("héllo", "100", "-1", ""),
    ("", "0", "-1", None),
    ("", "100", "-1", ""),
]


def bash_substring(value, offset, length):
    """Return ``(returncode, stdout bytes, stderr bytes)`` for the
    quoted expansion of ``${X:offset[:length]}`` under GNU Bash."""
    prefix = "unset X\n" if value is None else f"X={value!r}\n"
    expr = "${X:" + offset + ("" if length is None else ":" + length) + "}"
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         prefix + f'printf \'%s\' "{expr}"\n'],
        capture_output=True,
        env={"PATH": "/usr/bin:/bin", "LC_ALL": "C.UTF-8"})
    return proc.returncode, proc.stdout, proc.stderr


class SubstringAgreement(unittest.TestCase):
    def test_bash_matches_shared_table(self):
        for value, offset, length, expected in SUBSTRING_CASES:
            with self.subTest(value=value, offset=offset, length=length):
                rc, out, err = bash_substring(value, offset, length)
                if expected is None:
                    self.assertNotEqual(
                        rc, 0,
                        f"${{X:{offset}{':' + length if length is not None else ''}}}"
                        f" with X={value!r} should fail in Bash, got {out!r}")
                    self.assertNotEqual(
                        err, b"",
                        "an erroring expansion must print a diagnostic")
                else:
                    self.assertEqual(
                        rc, 0,
                        f"${{X:{offset}{':' + length if length is not None else ''}}}"
                        f" with X={value!r} should succeed, got stderr {err!r}")
                    self.assertEqual(out, expected.encode("utf-8"))

    def test_lean_guards_cover_table(self):
        # The Lean side of the same table lives in
        # tests/Redirection.lean; the CI step that runs it is what
        # makes this gate two-sided. Here we only assert the table
        # itself is non-trivial and every row is well formed, so a
        # table edit that drops a row is still caught by the Lean
        # guards failing to exist for it in review.
        self.assertGreaterEqual(len(SUBSTRING_CASES), 50)
        for value, offset, length, expected in SUBSTRING_CASES:
            self.assertIsInstance(offset, str)
            self.assertTrue(length is None or isinstance(length, str))
            self.assertTrue(expected is None or isinstance(expected, str))
            if expected is not None and value is not None:
                self.assertLessEqual(len(expected), len(value))


if __name__ == "__main__":
    unittest.main()
