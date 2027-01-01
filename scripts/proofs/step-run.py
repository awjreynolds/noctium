#!/usr/bin/env python3
"""Write and check the record of an evidence step that ran as a long check, without a network.

  step-run.py record STEP RECORD   write the record of this checkout, after the commands of the step
  step-run.py try STEP RECORD      refuse a record that this checkout does not give
  step-run.py write RECORD         the same check for a renewal, which writes no receipt
"""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from record_form import COMMIT, fit, read

ROOT = Path(__file__).resolve().parents[2]
RECEIPTS = {}
COMPARED = {
    "R6-core": ("docs/review/core/Challenge.lean.in", "docs/review/core/Solution.lean",
                "docs/review/core/comparator.json", "docs/review/core/lines.json",
                "docs/review/core/sources.json"),
    "R6-i0": ("docs/development/sdk-scalar-policy-review.json",
              "docs/development/sdk-scalar-run-review.json"),
    "R6-i": tuple(read(ROOT / "scripts/evidence-graph.json")["R6-i"]["outputs"]),
}
UNCHECKED = "that the step ran, which only the results of the long check say"


def require(holds, reason):
    if not holds:
        raise SystemExit(f"step run: {reason}")


def git(*arguments):
    return subprocess.check_output(["git", *arguments], cwd=ROOT, text=True)


def compiler_digest():
    """Return the digest of the compiler of this commit for proofs."""
    return runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["compiler_digest"](ROOT, "HEAD")


def digests(step):
    """Return the digest of each file that a step compares its result with."""
    return {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in COMPARED[step]}


def record(step, target):
    """Write the record, or refuse a step that changed a tracked file."""
    changed = git("status", "--porcelain", "--untracked-files=no").splitlines()
    require(not changed, f"{step} changed tracked files: {[line[3:] for line in changed[:3]]}")
    value = {"commit": git("rev-parse", "HEAD").strip(), "step": step, "compiler": compiler_digest(),
             "files": digests(step)}
    target.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def check(live, compiler):
    """Refuse a record whose compiler or compared files are not those of this checkout."""
    step = live.get("step") if isinstance(live, dict) else None
    require(isinstance(step, str) and step in COMPARED, f"no suite records the step {step}")
    fit(live, {"commit": COMMIT, "step": step, "compiler": compiler, "files": digests(step)}, step)


def main():
    step, place = (sys.argv[2], sys.argv[3]) if len(sys.argv) == 4 else (None, sys.argv[-1])
    known = {"record", "try"} if step else {"write"} if len(sys.argv) == 3 else set()
    if sys.argv[1:2] == [] or sys.argv[1] not in known or step and step not in COMPARED:
        raise SystemExit(__doc__)
    if sys.argv[1] == "record":
        record(step, Path(place))
    live = read(Path(place))
    check(live, compiler_digest())
    require(step in (None, live["step"]), f"the record is of {live['step']}, not of {step}")
    print(f"PASS the record of {live['step']} has the compiler and the {len(live['files'])} compared files of this "
          f"checkout: {live['commit']}\nNot checked: {UNCHECKED}")


if __name__ == "__main__":
    main()
