#!/usr/bin/env python3
"""Enforce a per-file line limit for modular Lean source files."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
MAX_LINES = 800

TARGETS = [ROOT / "BashLean.lean", *sorted((ROOT / "BashLean").rglob("*.lean"))]


def main() -> int:
    failures = []
    for path in TARGETS:
        lines = path.read_text(encoding="utf-8").splitlines()
        if len(lines) > MAX_LINES:
            failures.append(f"{path.relative_to(ROOT)}: {len(lines)} lines (> {MAX_LINES})")
    if failures:
        print("check_lines.py: FAIL")
        for f in failures:
            print("  " + f)
        return 1
    print(f"check_lines.py: OK ({len(TARGETS)} files, max {MAX_LINES} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
