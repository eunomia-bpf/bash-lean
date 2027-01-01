#!/usr/bin/env python3
"""Check that a PR body follows the template and cites allowlisted requirement IDs."""
import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TEMPLATE = ROOT / ".github" / "pull_request_template.md"
ALLOWLIST = ROOT / "docs" / "REQUIREMENTS_ALLOWLIST.md"
REQUIRED = ["## Summary", "## Scope", "## Verification", "## Trust base",
            "## Requirements"]
REQ_ID = re.compile(r"\bV-\d{3}\b")


def allowlisted_ids() -> set[str]:
    if not ALLOWLIST.exists():
        return set()
    text = ALLOWLIST.read_text(encoding="utf-8")
    return set(REQ_ID.findall(text))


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
    allowed = allowlisted_ids()
    if not allowed:
        failures.append("docs/REQUIREMENTS_ALLOWLIST.md has no V-xxx requirement IDs")
    cited = sorted(set(REQ_ID.findall(body)) & allowed)
    unknown = sorted(set(REQ_ID.findall(body)) - allowed)
    if unknown:
        failures.append(f"PR body cites non-allowlisted IDs: {', '.join(unknown)}")
    if not cited:
        failures.append("PR body must cite at least one allowlisted V-xxx requirement ID")
    if failures:
        print("check_pr_template.py: FAIL")
        for f in failures:
            print("  " + f)
        return 1
    print(f"check_pr_template.py: OK (cited: {', '.join(cited)})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
