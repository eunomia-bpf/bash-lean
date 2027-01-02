"""Differential gate for ``${NAME@E}`` (issue #254).

One case table drives both sides. The Lean side is the ``trWord
.escaped`` ``#guard`` suite in ``tests/Redirection.lean`` (run by CI
via ``lake env lean tests/Redirection.lean``) plus the
``decodeEscapes_*_truncates`` theorems in
``BashLean/Semantics/StaticWordProofs.lean``. Each row below is the
Bash form of exactly one of those cases: the value of ``V`` is the
literal escape spelling (doubled backslash in the ``$'...'``
assignment, so ``V`` itself holds one backslash), and the expected
bytes are those of ``printf '%s' "${V@E}"`` under ``LC_ALL=C.UTF-8``.

The point of the table is the truncation rule: a decoded byte or
code point of zero ends the value, so ``\\c@``, ``\\400`` (256,
wrapping to zero), ``\\u0000`` and ``\\U00000000`` all discard the
trailing ``b``, while the nearby nonzero forms ``\\cA``, ``\\401``
(257, byte 1) and ``\\777`` (511, byte 255) keep it.
"""
import subprocess
import unittest

BASH_ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C.UTF-8"}

# (value spelling of V as written inside $'...', expected bytes of ${V@E})
CASES = [
    (r"a\\c@b", b"a"),
    (r"a\\cAb", b"a\x01b"),
    (r"a\\400b", b"a"),
    (r"a\\401b", b"a\x01b"),
    (r"a\\777b", b"a\xffb"),
    (r"a\\u0000b", b"a"),
    (r"a\\U00000000b", b"a"),
    (r"a\\U00000001b", b"a\x01b"),
    (r"a\\c", b"a\\c"),
]


def bash_transform_e(spelling):
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         f"V=$'{spelling}'; printf '%s' \"${{V@E}}\""],
        capture_output=True, check=True, env=BASH_ENV)
    return proc.stdout


class TransformEDifferentialTest(unittest.TestCase):
    def test_cases(self):
        for spelling, expected in CASES:
            with self.subTest(spelling=spelling):
                self.assertEqual(bash_transform_e(spelling), expected)


if __name__ == "__main__":
    unittest.main()
