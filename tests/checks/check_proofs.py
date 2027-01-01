#!/usr/bin/env python3
"""Forbid untrusted proof escapes in verified Lean modules."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
SELFTEST = ROOT / "BashLean" / "Audit" / "AxiomSelftest.lean"

FORBIDDEN = re.compile(
    r"(?<![A-Za-z0-9_])("
    r"sorry|admit|axiom|opaque|native_decide|bv_decide|unsafe"
    r")(?![A-Za-z0-9_])"
)


def lean_sources():
    yield ROOT / "BashLean.lean"
    yield from sorted((ROOT / "BashLean").rglob("*.lean"))


def strip_comments_and_strings(text: str) -> str:
    out = []
    depth = 0
    i = 0
    n = len(text)
    in_str = False
    while i < n:
        c = text[i]
        if depth == 0 and not in_str and c == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            i += 2
            continue
        if depth > 0:
            if c == "/" and i + 1 < n and text[i + 1] == "-":
                depth += 1
                i += 2
            elif c == "-" and i + 1 < n and text[i + 1] == "/":
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if c == '"':
            in_str = not in_str
            i += 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


def main() -> int:
    failures = []
    for path in lean_sources():
        if path == SELFTEST:
            continue
        text = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(text.splitlines(), 1):
            for match in FORBIDDEN.finditer(line):
                failures.append(f"{path.relative_to(ROOT)}:{lineno}: forbidden `{match.group(1)}`")
    selftest_text = SELFTEST.read_text(encoding="utf-8")
    if not re.search(r"(?<![A-Za-z0-9_])axiom(?![A-Za-z0-9_])", selftest_text):
        failures.append("AxiomSelftest.lean must declare a negative-test axiom")
    root_text = (ROOT / "BashLean.lean").read_text(encoding="utf-8")
    if "AxiomSelftest" in strip_comments_and_strings(root_text):
        failures.append("BashLean.lean must not import AxiomSelftest")
    if failures:
        print("check_proofs.py: FAIL")
        for f in failures:
            print("  " + f)
        return 1
    print("check_proofs.py: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
