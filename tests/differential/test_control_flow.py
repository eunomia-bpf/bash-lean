"""Differential check: control-flow statuses in Lean against GNU Bash 5.2.

The Lean side is the ``statusOf`` ``#guard`` suite in
tests/ControlFlow.lean, run by CI via ``lake env lean
tests/ControlFlow.lean``. This test extracts every single-line
``#guard statusOf "..." == some N`` from that file and replays the
same script under ``bash --noprofile --norc -c``, requiring the same
exit status. Editing either side's expected value therefore fails
the gate.

Guards that expect ``none`` (unsupported fragment, e.g. asynchronous
``&`` or ``break``) are checked separately: the script must parse but
the evaluator must reject it, which the Lean ``#guard`` itself pins;
this test only asserts such scripts exist and that Bash does *not*
reject them, so the ``none`` is a modelling limit, not a Bash error.
"""
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN_GUARDS = ROOT / "tests" / "ControlFlow.lean"

# ``statusOf "..." == some N`` on one line; escapes handled below.
SOME_RE = re.compile(r'#guard\s+statusOf\s+"((?:[^"\\]|\\.)*)"\s*==\s*some\s+(\d+)')
NONE_RE = re.compile(r'#guard\s+statusOf\s+"((?:[^"\\]|\\.)*)"\s*==\s*none')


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
    )
    return proc.returncode


def bash_status_fd1_closed(script: str) -> int:
    """Run `script` with descriptor 1 closed, matching the Lean
    default world, whose process table opens no descriptors."""
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c",
         "exec 3>&1; exec 1>&-; " + script + "; echo rc=$? >&3"],
        capture_output=True,
        text=True,
    )
    for line in proc.stdout.splitlines():
        if line.startswith("rc="):
            return int(line[3:])
    raise AssertionError(f"no status line for {script!r}: {proc.stdout!r} {proc.stderr!r}")


# Guards whose expected status depends on descriptor 1 being closed
# in the Lean default world. They are replayed with descriptor 1
# closed instead of the inherited capture pipe.
CLOSED_FD1_GUARDS = {
    "echo a || false",
    "echo",
    '"echo" a',
    "C=echo; $C a",
}


class ControlFlowDifferential(unittest.TestCase):
    def setUp(self):
        # Some guards create files.
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(directory.name)

    def test_status_guards_match_bash(self):
        text = LEAN_GUARDS.read_text(encoding="utf-8")
        cases = [(unescape(m.group(1)), int(m.group(2))) for m in SOME_RE.finditer(text)]
        self.assertGreaterEqual(len(cases), 100, "expected a substantial guard table")
        mismatches = []
        for script, expected in cases:
            runner = bash_status_fd1_closed if script in CLOSED_FD1_GUARDS else bash_status
            got = runner(script)
            if got != expected:
                mismatches.append((script, expected, got))
        self.assertEqual(
            mismatches,
            [],
            "Bash status disagrees with Lean guards: "
            + "; ".join(f"{s!r}: Lean {e}, Bash {g}" for s, e, g in mismatches),
        )

    def test_none_guards_are_unsupported_not_bash_errors(self):
        text = LEAN_GUARDS.read_text(encoding="utf-8")
        cases = [unescape(m.group(1)) for m in NONE_RE.finditer(text)]
        # Asynchronous `&` and `break` are modelled as unsupported.
        self.assertTrue(any(" & " in c or c.endswith(" &") for c in cases))
        self.assertTrue(any("break" in c for c in cases))
        for script in cases:
            proc = subprocess.run(
                ["bash", "--noprofile", "--norc", "-c", script],
                capture_output=True,
            )
            self.assertEqual(proc.returncode, 0, script)
            # The script parses cleanly under `bash -n`.
            syntax = subprocess.run(
                ["bash", "--noprofile", "--norc", "-n", "-c", script],
                capture_output=True,
            )
            self.assertEqual(syntax.returncode, 0, script)


if __name__ == "__main__":
    unittest.main()
