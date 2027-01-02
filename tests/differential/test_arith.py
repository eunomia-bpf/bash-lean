#!/usr/bin/env python3
"""Differential gate for the arithmetic corpus (issue #195).

Replays every case of `arith_corpus.json` against both the Lean
driver `bashlean-arith` and GNU Bash, in one batch invocation per
context, and fails on any disagreement with the corpus
expectations. The Lean driver is the only source of Lean-side
observations: `evalArithText` for `text` cases, `parseScript`
followed by `evalScript` for `script` cases, and `staticWord?` on
a quoted `$(( ... ))` word for `word` cases. Bash runs with a
clean environment (`PATH=/usr/bin:/bin`, `LC_ALL=C`,
`--noprofile --norc`).

Observations:

* text: `ok <value>` or `err`, plus ` | <watched>` when the case
  watches variables; the Bash replay prints the value from a
  `$(( ... ))` expansion and the watched bindings after it, so an
  expansion error is told apart from a success by the missing
  value line.
* script: `status <n>` plus ` | <watched>`; the Bash replay runs
  the script followed by `echo "after:$?"` and the watched
  bindings, so a `(( ))` error that continues the script is told
  apart from a final status.
* word: `bytes <hex>` of the expansion, or `err` when Bash aborts
  the expansion.

A case whose Lean expectation is `unsupported` pins the
modelled fragment: the driver must answer `none` while Bash
still answers. Any mismatch prints the case ID, the escaped
source, and both observations, and exits non-zero.
"""

import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
DRIVER = os.path.join(ROOT, ".lake", "build", "bin", "bashlean-arith")
CORPUS = os.path.join(HERE, "arith_corpus.json")
ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}


def frame(case):
    bindings = ",".join(
        "%s=%s" % (name, value.encode("utf-8").hex())
        for name, value in case["bindings"].items()
    )
    return "%s\t%s\t%s\t%s\n" % (
        case["id"],
        case["source"].encode("utf-8").hex(),
        bindings,
        ",".join(case["watched"]),
    )


def run_driver(context, cases):
    """One batch invocation per context; returns {id: observation}."""
    inp = "".join(frame(case) for case in cases)
    proc = subprocess.run(
        [DRIVER, "--batch", context], input=inp, capture_output=True, text=True
    )
    if proc.returncode != 0:
        raise SystemExit(
            "bashlean-arith --batch %s exited %d:\n%s"
            % (context, proc.returncode, proc.stderr)
        )
    lines = proc.stdout.splitlines()
    observations = {}
    i = 0
    while i < len(lines):
        if i + 1 < len(lines) and "\t" in lines[i + 1]:
            observations[lines[i + 1].split("\t")[0]] = lines[i]
            i += 2
        else:
            raise SystemExit(
                "unpaired driver output in %s: %r" % (context, lines[i])
            )
    return observations


def bash_env(bindings):
    env = dict(ENV)
    env.update(bindings)
    return env


def watched_print(watched):
    if not watched:
        return ""
    return " ".join("${%s-UNSET}" % name for name in watched)


def bash_text(case):
    env = bash_env(case["bindings"])
    script = 'echo "V:$((%s))"\necho "W:%s"' % (
        case["source"],
        watched_print(case["watched"]),
    )
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c", script],
        capture_output=True,
        env=env,
    )
    lines = proc.stdout.decode("utf-8", "replace").splitlines()
    watched_vals = None
    if lines and lines[-1].startswith("W:") and case["watched"]:
        watched_vals = [
            "-" if tok == "UNSET" else tok for tok in lines[-1][2:].split()
        ]
    if lines and lines[0].startswith("V:"):
        obs = "ok " + lines[0][2:]
        if watched_vals is not None:
            obs += " | " + " ".join(watched_vals)
        return obs
    if watched_vals is not None:
        return "err | " + " ".join(watched_vals)
    return "err"


def bash_script(case):
    env = bash_env(case["bindings"])
    script = "%s\necho \"after:$?\"\necho \"W:%s\"" % (
        case["source"],
        watched_print(case["watched"]),
    )
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c", script],
        capture_output=True,
        env=env,
    )
    lines = proc.stdout.decode("utf-8", "replace").splitlines()
    status = None
    watched_vals = None
    for line in lines:
        if line.startswith("after:"):
            status = int(line[6:])
        elif line.startswith("W:") and case["watched"]:
            watched_vals = [
                "-" if tok == "UNSET" else tok for tok in line[2:].split()
            ]
    if status is None:
        raise SystemExit(
            "Bash replay produced no continuation marker for %s: %r"
            % (case["id"], proc.stdout)
        )
    obs = "status %d" % status
    if watched_vals is not None:
        obs += " | " + " ".join(watched_vals)
    return obs


def bash_word(case):
    env = bash_env(case["bindings"])
    script = 'echo "[$((%s))]"' % case["source"]
    proc = subprocess.run(
        ["bash", "--noprofile", "--norc", "-c", script],
        capture_output=True,
        env=env,
    )
    if proc.returncode != 0:
        return "err"
    out = proc.stdout.decode("utf-8", "replace")
    if not out.startswith("[") or not out.rstrip("\n").endswith("]"):
        raise SystemExit(
            "Bash word replay produced unexpected output for %s: %r"
            % (case["id"], proc.stdout)
        )
    return "bytes " + out[1:out.rindex("]")].encode("utf-8").hex()


BASH_REPLAY = {"text": bash_text, "script": bash_script, "word": bash_word}


def main():
    if not os.path.exists(DRIVER):
        raise SystemExit(
            "bashlean-arith not built at %s; run `lake build bashlean-arith` first"
            % DRIVER
        )
    corpus = json.load(open(CORPUS))
    failures = []
    for context in ("text", "script", "word"):
        cases = [c for c in corpus["cases"] if c["context"] == context]
        lean_obs = run_driver(context, cases)
        for case in cases:
            lean = lean_obs.get(case["id"], "<missing>")
            want = "none" if case["expected"] == "unsupported" else case["expected"]
            bash = BASH_REPLAY[context](case)
            if lean != want or bash != case["bash"]:
                failures.append(
                    "%s (%s) source=%r\n  lean: got %r want %r\n  bash: got %r want %r"
                    % (case["id"], context, case["source"], lean, want, bash, case["bash"])
                )
    if failures:
        print("FAILURES: %d" % len(failures), file=sys.stderr)
        for failure in failures:
            print(failure, file=sys.stderr)
        return 1
    print("ok: %d arithmetic cases (%s)" % (len(corpus["cases"]), CORPUS))
    return 0


if __name__ == "__main__":
    sys.exit(main())
