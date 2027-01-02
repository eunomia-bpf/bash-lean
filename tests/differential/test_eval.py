"""Differential check: the ``bashlean-eval`` executable against GNU Bash 5.2.

The Lean side is the ``evalStatus`` ``#guard`` suite in
tests/Eval.lean, which runs the same ``parseScript`` +
``evalScript`` pipeline from the default shell state that
``EvalMain.report`` uses. This test replays every single-line
``#guard evalStatus "..." == some N`` through the built binary and
through ``bash --noprofile --norc -c``, requiring all three to
agree on the exit status. Guards expecting ``none`` are checked
separately: the binary must report ``unsupported`` with exit code 3
while Bash still runs the script, so the rejection is a modelling
limit, not a Bash error.
"""
import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BINARY = ROOT / ".lake/build/bin/bashlean-eval"
LEAN_GUARDS = ROOT / "tests" / "Eval.lean"

SOME_RE = re.compile(r'#guard\s+evalStatus\s+"((?:[^"\\]|\\.)*)"\s*==\s*some\s+(\d+)')
NONE_RE = re.compile(r'#guard\s+evalStatus\s+"((?:[^"\\]|\\.)*)"\s*==\s*none')


def unescape(literal: str) -> str:
    """Decode the Lean string literal escapes used in the guards."""
    out = []
    i = 0
    while i < len(literal):
        if literal[i] == "\\" and i + 1 < len(literal):
            nxt = literal[i + 1]
            if nxt == "n":
                out.append("\n")
            elif nxt == "t":
                out.append("\t")
            elif nxt == '"':
                out.append('"')
            elif nxt == "\\":
                out.append("\\")
            elif nxt == "u":
                out.append(chr(int(literal[i + 2 : i + 6], 16)))
                i += 4
            else:
                out.append(nxt)
            i += 2
        else:
            out.append(literal[i])
            i += 1
    return "".join(out)


def bash_status(script: str) -> int:
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c", script],
        capture_output=True,
        check=False,
    )
    return proc.returncode


class BashleanEval(unittest.TestCase):
    def test_status_guards_match_binary_and_bash(self):
        guards = SOME_RE.findall(LEAN_GUARDS.read_text())
        self.assertTrue(guards, "no evalStatus guards found in tests/Eval.lean")
        for literal, expected in guards:
            script = unescape(literal)
            with self.subTest(script=script):
                proc = subprocess.run(
                    [str(BINARY), "-c", script],
                    capture_output=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, int(expected), proc.stdout)
                self.assertEqual(
                    proc.stdout, f"status\t{expected}\n".encode(), proc.stdout
                )
                self.assertEqual(bash_status(script), int(expected))

    def test_unsupported_guards_fail_closed(self):
        guards = NONE_RE.findall(LEAN_GUARDS.read_text())
        self.assertTrue(guards, "no unsupported evalStatus guards found")
        for literal in guards:
            script = unescape(literal)
            with self.subTest(script=script):
                proc = subprocess.run(
                    [str(BINARY), "-c", script],
                    capture_output=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 3, proc.stdout)
                self.assertEqual(proc.stdout, b"unsupported\n")
                self.assertNotEqual(bash_status(script), 3)

    def test_parse_error_and_stdin(self):
        proc = subprocess.run(
            [str(BINARY), "-c", "x &&"], capture_output=True, check=False
        )
        self.assertEqual(proc.returncode, 2)
        self.assertTrue(proc.stdout.startswith(b"error\t"))
        proc = subprocess.run(
            [str(BINARY)], input=b"false", capture_output=True, check=False
        )
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(proc.stdout, b"status\t1\n")

    def test_inspect_flag(self):
        proc = subprocess.run(
            [str(BINARY), "--inspect", "-c", "X=1; Y=hello"],
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(
            proc.stdout, b"status\t0\nenv\tX\t1\nenv\tY\thello\n", proc.stdout
        )
        # A redirection's filesystem effect is visible after the run.
        proc = subprocess.run(
            [str(BINARY), "--inspect", "-c", "X=1 > out"],
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(
            proc.stdout, b"status\t0\nenv\tX\t1\nfile\t/out\t\n", proc.stdout
        )
        # Without the flag the output is the status line only.
        proc = subprocess.run(
            [str(BINARY), "-c", "X=1 > out"],
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.stdout, b"status\t0\n", proc.stdout)
        # Unsupported runs print no state even with --inspect.
        proc = subprocess.run(
            [str(BINARY), "--inspect", "-c", "true | true"],
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 3, proc.stdout)
        self.assertEqual(proc.stdout, b"unsupported\n", proc.stdout)

    def test_fuel_flag(self):
        proc = subprocess.run(
            [str(BINARY), "--fuel", "0", "-c", "true"],
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 3)
        self.assertEqual(proc.stdout, b"unsupported\n")
        proc = subprocess.run(
            [str(BINARY), "--fuel", "abc", "-c", "true"],
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 1, proc.stdout)


if __name__ == "__main__":
    unittest.main()
