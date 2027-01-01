#!/usr/bin/env python3
"""Check that a PR body preserves the required template sections."""
import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TEMPLATE = ROOT / ".github" / "pull_request_template.md"
REQUIRED = ["## Summary", "## Scope", "## Verification", "## Trust base"]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--body-file", required=True)
    args = parser.parse_args()
    body = Path(args.body_file).read_text(encoding="utf-8")
    template = TEMPLATE.read_text(encoding="utf-8")
    failures = []
    for heading in REQUIRED:
        if heading not in template:
            failures.append(f"template missing heading: {heading}")
        if heading not in body:
            failures.append(f"PR body missing heading: {heading}")
    for line in template.splitlines():
        s = line.strip()
        if s.startswith("- ") and s not in body:
            failures.append(f"PR body missing template item: {s}")
    if failures:
        print("check_pr_template.py: FAIL")
        for f in failures:
            print("  " + f)
        return 1
    print("check_pr_template.py: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
