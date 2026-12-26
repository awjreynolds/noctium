"""Compare the programs of an SDK run with the digests of an independent build.

  pair_builds.py FIRST.json SECOND.json

records the digests of one run after two builds of the same commit agree. Each file is the output
of a pair runner with --build or of describe-replay-build.sh, from its own checkout and its own
Cargo target. The report of a live run is refused, because a run may not supply the value that it
is checked against.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

from replay_corpus import ROOT

RECORD = ROOT / "docs/compatibility/sdk-pair-builds.json"
STEP = ("Build both twice from the final commit and record them: refresh runbook, step R9P, and "
        "docs/development/typescript-sdk-replay.md, Independent builds for the pair runs")
PAIR = ("clientSha256", "auditorSha256")
RUNS = {
    "pair-witness": PAIR, "pair-result": PAIR, "pair-result-recovery": PAIR,
    "scalar-sdk": ("archive", "browserJournal", "browserProvider", "nativeRuntime", "receiptAuditor"),
}
SCOPE = "sdk-pair-build"
FIELDS = {"scope", "run", "commit", "checkout", "target"}


def is_digest(value, length=64):
    return type(value) is str and re.fullmatch(f"[0-9a-f]{{{length}}}", value) is not None


def check(run, digests):
    """Refuse a program that is not the recorded one, or that has no record."""
    record = (json.loads(RECORD.read_bytes()).get(run) if RECORD.is_file() else None) or {}
    for name in RUNS[run]:
        found, expected = digests[name], record.get(name)
        if not is_digest(expected):
            raise ValueError(f"{run} has no reviewed {name} in {RECORD.name}. {STEP}")
        if found != expected:
            raise ValueError(f"{run} has {name} {found}, but {RECORD.name} names {expected}. {STEP}")


def git(*arguments):
    return subprocess.run(["git", *arguments], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()


def describe(run, digests, target):
    """Name one build of a committed checkout. No ledger takes part in it."""
    if git("status", "--porcelain"):
        raise ValueError("an SDK build needs a checkout without changes")
    return {"scope": SCOPE, "run": run, "commit": git("rev-parse", "HEAD"), "checkout": str(ROOT),
            "target": str(target), **{name: digests[name] for name in RUNS[run]}}


def compare(first, second):
    """Return the record of two builds that agree, or name what differs."""
    for build in (first, second):
        if type(build) is not dict or build.get("scope") != SCOPE or build.get("run") not in RUNS \
                or build.keys() != FIELDS | set(RUNS[build["run"]]):
            raise ValueError("not the description of an SDK build")
        if not is_digest(build["commit"], 40) or not all(is_digest(build[name]) for name in RUNS[build["run"]]):
            raise ValueError("incomplete SDK build")
    digests = RUNS[first["run"]]
    for name in ("run", "commit"):
        if first[name] != second[name]:
            raise ValueError(f"the two builds are of a different {name}")
    for name in ("checkout", "target"):
        if first[name] == second[name]:
            raise ValueError(f"both builds used the {name} {first[name]}")
    if changed := [name for name in digests if first[name] != second[name]]:
        raise ValueError(f"two builds of the same commit differ in {', '.join(changed)}")
    return {name: first[name] for name in ("commit", *digests)}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    args = parser.parse_args()
    first, second = (json.loads(path.read_bytes()) for path in (args.first, args.second))
    agreed = compare(first, second)
    record = {**json.loads(RECORD.read_bytes()), first["run"]: agreed}
    RECORD.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    print(f"recorded {first['run']} of {agreed['commit']}")


if __name__ == "__main__":
    main()
