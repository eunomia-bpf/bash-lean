#!/usr/bin/env python3
"""Probe real corpora as bytes. No shell input is executed."""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


@dataclass
class Sample:
    suite: str
    group: str
    label: str
    source: bytes


def oils(path):
    """Split at case headings, including inline code for negative parse cases."""
    start = None
    body = []
    collecting = False
    for i, line in enumerate(path.read_bytes().splitlines(keepends=True), 1):
        if line.startswith(b"#### "):
            if start is not None:
                yield Sample("Oils", "case", f"{path.name}:{start}", b"".join(body))
            start, body, collecting = i, [], True
        elif line.startswith(b"## code: "):
            body = [line[len(b"## code: "):]]
            collecting = False
        elif line.startswith(b"## "):
            collecting = False
        elif collecting:
            body.append(line)
    if start is not None:
        yield Sample("Oils", "case", f"{path.name}:{start}", b"".join(body))


def inventory(root):
    smoosh = root / "posix-smoosh-tests"
    for path in sorted(smoosh.rglob("*")):
        if path.is_file():
            group = path.suffix or "other"
            if path.name == "timeout":
                group = "shell helper"
            yield Sample("Smoosh", group, str(path.relative_to(smoosh)), path.read_bytes())

    traces = root / "real-traces-2026h2" / "extracted"
    seen = set()
    invocations = 0
    for path in sorted(traces.glob("*.jsonl")):
        with path.open(encoding="utf-8") as f:
            for i, line in enumerate(f, 1):
                row = json.loads(line)
                if row["kind"] != "sh":
                    continue
                invocations += 1
                src = row["source"].encode()
                if src not in seen:
                    seen.add(src)
                    yield Sample("H2", "unique", f"{path.name}:{i}", src)
    print(f"H2 shell records: {invocations}", flush=True)

    for path in sorted((root / "oils-spec-tests" / "spec").glob("*.test.sh")):
        yield from oils(path)
    gnu = root / "gnu-bash-tests" / "tests"
    for path in sorted(gnu.rglob("*.tests")):
        yield Sample("GNU", "top" if path.parent == gnu else "nested",
                     str(path.relative_to(gnu)), path.read_bytes())


def probe(binary, samples):
    frames = b"".join(str(len(s.source)).encode() + b"\n" + s.source for s in samples)
    proc = subprocess.run([binary, "--batch"], input=frames, stdout=subprocess.PIPE, check=True)
    results = proc.stdout.decode().splitlines()
    if len(results) != len(samples):
        raise RuntimeError(f"received {len(results)} results for {len(samples)} inputs")
    for s, result in zip(samples, results):
        status, offset, detail = result.split("\t")
        if status not in ("parsed", "unsupported", "error"):
            raise RuntimeError(result)
        if status == "parsed" and int(offset) != len(s.source):
            raise RuntimeError(f"partial parse for {s.label}")
        yield s, status, int(offset), detail


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="parent directory of the four corpus directories")
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/bashlean-parse")
    parser.add_argument("--details", type=Path, help="write per-input results without source text")
    parser.add_argument("--bash", type=Path, help="also compare syntax acceptance with BASH -n")
    args = parser.parse_args()
    samples = list(inventory(args.root))
    if {s.suite for s in samples} != {"H2", "GNU", "Smoosh", "Oils"}:
        parser.error("all four corpora must be present")
    counts = defaultdict(Counter)
    records = []
    for sample, status, offset, detail in probe(args.binary, samples):
        record = dict(suite=sample.suite, group=sample.group, label=sample.label,
                      status=status, offset=offset, detail=detail)
        tally = Counter([status])
        if args.bash:
            result = subprocess.run([args.bash, "--noprofile", "--norc", "-n"],
                                    input=sample.source, stdout=subprocess.DEVNULL,
                                    stderr=subprocess.DEVNULL, check=False)
            record["bash_status"] = result.returncode
            if result.returncode == 0:
                tally["bash_ok"] += 1
                tally["both_ok"] += status == "parsed"
        records.append(record)
        counts[sample.suite]["total"] += 1
        counts[sample.suite].update(tally)
        key = f"  {sample.group}"
        counts[key]["total"] += 1
        counts[key].update(tally)
    columns = ["total", "parsed", "unsupported", "error"]
    if args.bash:
        columns += ["bash_ok", "both_ok"]
    print(f"{'suite':16}", *(f"{col:>11}" for col in columns))
    for label, count in counts.items():
        print(f"{label:16}", *(f"{count[col]:11}" for col in columns))
    if args.details:
        args.details.write_text("".join(json.dumps(row) + "\n" for row in records), encoding="utf-8")


if __name__ == "__main__":
    main()
