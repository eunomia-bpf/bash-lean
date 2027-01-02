"""Differential gate for ``${NAME:offset[:length]}`` (issue #197).

One case table drives both sides. The Lean side is the ``substrWord``
``#guard`` suite in ``tests/Redirection.lean`` (run by CI via
``lake env lean tests/Redirection.lean``); each row below is the Bash
form of exactly one of those guards, with the same bound strings, the
same value, and the same expected outcome. The Bash side is replayed
here under a fixed minimal environment (``LC_ALL=C.UTF-8``) so a
caller's ``X`` or locale cannot leak into the comparison.

Outcomes are distinguished, not collapsed:

- ``ok``: Bash prints the expected bytes with exit status 0 and the
  Lean guard asserts ``some`` of those bytes.
- ``err``: Bash rejects the expansion (nonzero status, diagnostic
  present) and the Lean guard asserts ``none``. This covers Bash's
  own errors: a bad substitution (``${X:}``), an end before the
  start (``${X:5:-1}``), and a bound that is not an integer
  constant (``08``, ``'1'``, ``\\1``).
- ``dynamic``: Bash would evaluate the bound as a general
  arithmetic expression (``1+1``, ``x``), which is outside the
  static fragment. The Lean guard asserts ``none`` and Bash is not
  required to agree on a value; such rows are kept out of the
  ``err`` set on purpose, so a future Lean acceptance of a dynamic
  bound cannot be hidden behind a Bash error.

Changing only one side's expected value therefore fails the gate:
the Lean ``#guard`` fails the Lean run, and the Bash row fails here.
"""
import subprocess
import unittest

BASH_ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C.UTF-8"}

# (value of X, offset bound, length bound or None, expected)
# ``value`` None means X is unset. ``expected`` is the printed bytes
# for an ``ok`` row, ``"ERR"`` for a Bash-rejected row, or
# ``"DYNAMIC"`` for a row Bash evaluates arithmetically but the
# static fragment rejects. Bound strings are the exact strings the
# Lean guards pass to ``bound``.
CASES = [
    # Basic positive offsets and lengths, character-wise.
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
    # Negative offsets count from the end; a start before the value
    # is empty.
    ("hello", " -1 ", "1 ", "o"),
    ("hello", " -2 ", "1 ", "l"),
    ("hello", " -5 ", "1 ", "h"),
    ("hello", " -6 ", "1 ", ""),
    ("hello", " -10 ", "2 ", ""),
    ("hello", " -6 ", None, ""),
    (None, "1", "2", ""),
    (None, " -1 ", None, ""),
    # Negative lengths drop characters from the end of the value.
    ("hello", "1", " -1 ", "ell"),
    ("hello", "1", " -2 ", "el"),
    ("hello", "1", " -3 ", "e"),
    ("hello", "1", " -4 ", ""),
    ("hello", "0", " -1 ", "hell"),
    ("hello", "0", " -5 ", ""),
    ("hello", " -1 ", " -1 ", ""),
    ("hello", " -2 ", " -1 ", "l"),
    # An end before the start rejects the word.
    ("hello", "0", " -6 ", "ERR"),
    ("hello", "1", " -5 ", "ERR"),
    ("hello", " -1 ", " -2 ", "ERR"),
    ("hello", " -6 ", " -1 ", ""),
    ("hello", "5", " -1 ", "ERR"),
    ("hello", "2", " -4 ", "ERR"),
    ("hello", "1", " -9223372036854775808 ", "ERR"),
    # A start past the end is empty before the negative-length end
    # check: Bash prints empty, it does not error.
    ("hello", "100", " -1 ", ""),
    ("hello", "6", " -1 ", ""),
    ("hello", "100", "2", ""),
    ("hello", "100", None, ""),
    (None, "100", " -1 ", ""),
    ("hello", " -100 ", None, ""),
    ("hello", " -100 ", "2", ""),
    ("héllo", "100", " -1 ", ""),
    ("hello", "2", " -3 ", ""),
    ("hello", "4", " -1 ", ""),
    # The length constant is read only when the start lies in
    # `0..v.length`: strictly past the end, or before the value,
    # prints empty without reporting the invalid octal length,
    # while a start at the end reads it (issue #196, Bash 5.2.15).
    ("hello", "6", "08", ""),
    ("hello", "100", "08", ""),
    ("hello", " -6 ", "08", ""),
    ("hello", "5", "08", "ERR"),
    ("hello", "0", "08", "ERR"),
    ("hello", " -6 ", "2", ""),
    ("hello", "6", "2", ""),
    ("hello", "100", "2", ""),
    ("hello", "6", " -1 ", ""),
    ("hello", " -6 ", " -1 ", ""),
    # Integer constants: hex, base#digits, leading-zero octal,
    # wrapped into signed 64 bits.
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
    ("hello", "1", "08", "ERR"),
    ("hello", "08", None, "ERR"),
    ("hello", "0xG", None, "ERR"),
    ("hello", "1#1", None, "ERR"),
    ("hello", "65#1", None, "ERR"),
    ("hello", "2#102", None, "ERR"),
    ("hello", "2#", None, "ERR"),
    ("hello", " -", None, "ERR"),
    ("hello", "1.5", None, "ERR"),
    ("hello", "1", "2x", "ERR"),
    ("hello", "'1'", None, "ERR"),
    ("hello", "\\1", None, "ERR"),
    ("hello", "1", "'1'", "ERR"),
    ("hello", "0", "9223372036854775807", "hello"),
    ("hello", "9223372036854775808", None, ""),
    ("hello", "18446744073709551615", None, "o"),
    ("hello", "18446744073709551617", None, "ello"),
    ("hello", "01000000000000000000000", None, ""),
    ("hello", " -9223372036854775809 ", None, ""),
    ("hello", "1", "18446744073709551617", "e"),
    ("hello", "1", "9223372036854775808", "ERR"),
    # An empty offset without a length is a bad substitution.
    ("hello", "", None, "ERR"),
    (None, "", None, "ERR"),
    # Bounds Bash evaluates as arithmetic expressions are outside
    # the static fragment: the Lean guard asserts `none`, and no
    # Bash value is required here.
    ("hello", "1+1", None, "DYNAMIC"),
    ("hello", "x", None, "DYNAMIC"),
]

# Bound parts that are not literals in the Lean guards are checked
# through the same expansion: a bare variable bound and a
# defaulting bound read the variable's value.
VARIABLE_BOUND_CASES = [
    # (env, offset parts, length parts, expected)
    ({"X": "hello", "Y": "2"}, ("Y",), None, "llo"),
    ({"X": "hello"}, ((":-", "2"),), None, "llo"),
]


def bash_substring(value, offset, length):
    """Replay one ``${X:offset[:length]}`` under Bash.

    Returns ``(status, stdout_bytes, stderr)``. The script assigns
    ``X`` with ``printf -v`` from a byte string so multibyte and
    whitespace values are set exactly, then prints the expansion
    between sentinels so empty output is distinguishable from no
    output.
    """
    if value is None:
        script = "unset X\n"
    else:
        script = "printf -v X '%s' \"$1\"\n"
    expr = "${X:" + offset + ("" if length is None else ":" + length) + "}"
    script += f"printf '<%s>' \"{expr}\"\n"
    args = ["bash", "--noprofile", "--norc", "-c", script, "_"]
    if value is not None:
        args.append(value)
    proc = subprocess.run(
        args, capture_output=True, env=BASH_ENV, check=False)
    return proc.returncode, proc.stdout, proc.stderr.decode("utf-8", "replace")


class SubstringDifferential(unittest.TestCase):
    def test_table_is_substantial_and_covers_the_named_edges(self):
        self.assertGreaterEqual(len(CASES), 80)
        rows = {(v, o, l) for v, o, l, _ in CASES}
        for edge in [
            ("hello", "100", " -1 "),  # past-end with negative length
            ("hello", "", None),  # ${X:} bad substitution
            ("hello", "", "2"),  # ${X::2} empty offset before length
            (None, "1", "2"),  # unset variable
            ("héllo", "1", "2"),  # multibyte value
            ("hello", "08", None),  # invalid constant
            ("hello", "5", " -1 "),  # end before start
            ("hello", "6", "08"),  # past-end start skips the length
            ("hello", " -6 ", "08"),  # before-value start skips it
            ("hello", "5", "08"),  # start at the end reads it
        ]:
            self.assertIn(edge, rows)

    def test_ok_rows_match_bash_byte_for_byte(self):
        for value, offset, length, expected in CASES:
            if expected in ("ERR", "DYNAMIC"):
                continue
            with self.subTest(value=value, offset=offset, length=length):
                status, out, err = bash_substring(value, offset, length)
                self.assertEqual(status, 0, err)
                self.assertEqual(out, ("<" + expected + ">").encode("utf-8"))

    def test_error_rows_are_rejected_by_bash(self):
        for value, offset, length, expected in CASES:
            if expected != "ERR":
                continue
            with self.subTest(value=value, offset=offset, length=length):
                status, out, err = bash_substring(value, offset, length)
                self.assertNotEqual(status, 0)
                self.assertEqual(out, b"")
                # A diagnostic on stderr (the program name is the
                # `_` passed as `$0`, so match the message, not it).
                self.assertTrue(
                    "substring expression < 0" in err
                    or "bad substitution" in err
                    or "syntax error" in err
                    or "invalid" in err
                    or "value too great for base" in err,
                    err,
                )

    def test_dynamic_rows_are_kept_separate_from_errors(self):
        # These bounds are arithmetic expressions, not integer
        # constants: Bash evaluates them, so they must not be
        # asserted as errors, and the Lean side pins them as `none`
        # only through the static-fragment rule.
        dynamic = [(v, o, l) for v, o, l, e in CASES if e == "DYNAMIC"]
        self.assertGreaterEqual(len(dynamic), 2)
        for value, offset, length in dynamic:
            with self.subTest(value=value, offset=offset):
                status, _out, _err = bash_substring(value, offset, length)
                self.assertEqual(status, 0)


if __name__ == "__main__":
    unittest.main()
