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
import tempfile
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
    # Some guards create files.
    with tempfile.TemporaryDirectory() as directory:
        proc = subprocess.run(
            ["bash", "--noprofile", "--norc", "-c", script],
            cwd=directory,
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

    def test_echo_output_matches_bash(self):
        # Print the file as `--inspect` does.
        names = {0x5C: "\\\\", 0x09: "\\t", 0x0A: "\\n"}
        for args in [
            "",
            "-- -n",
            "-n -- a",
            "-eE '\\t'",
            "-nx",
            "é",
            r"-e 'é\t\é\q\1'",
            r"-e '\E[1m\e\a'",
            r"-e '\01234\08\0'",
            r"-e '\x414\xg\x'",
            r"-e '\u41\U42\u'",
            r"-e a 'b\cc' d",
            r"-ne 'a\'",
        ]:
            with self.subTest(args=args), tempfile.TemporaryDirectory() as directory:
                script = f"echo {args} > out"
                subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", script],
                    cwd=directory,
                    check=True,
                )
                written = "".join(
                    names.get(b) or (chr(b) if 0x20 <= b < 0x7F else f"\\x{b:02x}")
                    for b in (Path(directory) / "out").read_bytes()
                )
                proc = subprocess.run(
                    [str(BINARY), "--inspect", "-c", script],
                    capture_output=True,
                    check=False,
                )
                self.assertEqual(
                    proc.stdout.decode(), f"status\t0\nfile\t/out\t{written}\n"
                )

    def test_subscript_errors_match_bash(self):
        # The status and the variables after an error in a subscript.
        for script in [
            "B=1; (( X[B=7,1+] ))",
            "B=1; (( 0 && X[B=7,1+] ))",
            "B=1; (( C=X[X[B=5,1+]] ))",
            "B=1; (( C=1, X[B=5 1] ))",
            "B=1; (( X[1 ? B=5 : ] ))",
            "B=1; (( ++X[B=5,1+], 3 + ))",
            "(( 0 && X[1+], B=7, 1 + ))",
            # The value of a variable keeps its quotes.
            """E='0 && X["a]b"], C=9'; (( E ))""",
            """E="0 && X['a]b'], C=9"; (( E ))""",
            r"E='0 && X[\]], C=9'; (( E ))",
            """E='0 && X["a], C=9'; (( E ))""",
            """E='X["1"], C=9'; (( E ))""",
            """E='X["a]b"], C=9'; (( E ))""",
            """E='X["B=5",1+], C=9'; (( E ))""",
            """E='C=X[X[B=5,1+] A+]'; (( E ))""",
            """E='X[B=5,"1+]'; (( E ))""",
            """B=3; E='C=B[""]'; (( E ))""",
            "B=1; (( X[B+++] ))",
            """E="C=1, X[B=5,'1']"; (( E ))""",
            r"E='C=1, X[B=5,\1]'; (( E ))",
        ]:
            with self.subTest(script=script):
                bash = subprocess.run(
                    [
                        "bash",
                        "--noprofile",
                        "--norc",
                        "-c",
                        # An error in a subscript ends the shell.
                        f"trap 'echo \"$? $B $C\"' EXIT; {script}",
                    ],
                    stdout=subprocess.PIPE,
                    stderr=subprocess.DEVNULL,
                    text=True,
                    check=False,
                )
                proc = subprocess.run(
                    [str(BINARY), "--inspect", "-c", script],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                lines = [line.split("\t") for line in proc.stdout.splitlines()]
                env = {line[1]: line[2] for line in lines if line[0] == "env"}
                self.assertEqual(
                    f"{proc.returncode} {env.get('B', '')} {env.get('C', '')}\n",
                    bash.stdout,
                    proc.stdout,
                )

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
