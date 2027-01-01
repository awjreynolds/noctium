#!/usr/bin/env python3
"""Write and check the record of an evidence step that ran as a long check, without a network.

  step-run.py record STEP RECORD   write the record of this checkout, after the commands of the step
  step-run.py try STEP RECORD      refuse a record that this checkout does not give
  step-run.py write RECORD         check a record for a renewal, which writes no receipt and compares the pins itself
"""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "scripts/proofs")]
from evidence_pins import Pins
from record_form import COMMIT, DIGEST, fit, read

RECEIPTS = {}
REVIEW = "docs/development/sdk-scalar-policy-review.json"
COMPARED = {
    "R6-core": ("docs/review/core/Challenge.lean.in", "docs/review/core/Solution.lean",
                "docs/review/core/comparator.json", "docs/review/core/lines.json",
                "docs/review/core/sources.json"),
    "R6-i0": (REVIEW, *read(ROOT / REVIEW).get("sourceSha256", ())),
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
    """Return the digest of each file that a step judges and that no pin of the step has to name."""
    return {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in COMPARED[step]}


def record(step, target):
    """Write the record, or refuse a step that changed a tracked file or has a pin that does not fit."""
    changed = git("status", "--porcelain", "--untracked-files=no").splitlines()
    require(not changed, f"{step} changed tracked files: {[line[3:] for line in changed[:3]]}")
    pins = Pins(ROOT)
    unfit = pins.unfit(step)
    require(not unfit, f"{len(unfit)} pins of {step} do not fit their files. First: {unfit[:1]}")
    value = {"commit": git("rev-parse", "HEAD").strip(), "step": step, "compiler": compiler_digest(),
             "pins": pins.state(step), "files": digests(step)}
    target.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def check(live, compiler):
    """Refuse a record whose compiler or compared files are not those of this checkout."""
    step = live.get("step") if isinstance(live, dict) else None
    require(isinstance(step, str) and step in COMPARED, f"no suite records the step {step}")
    fit(live, {"commit": COMMIT, "step": step, "compiler": compiler, "pins": DIGEST,
               "files": digests(step)}, step)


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
    if sys.argv[1] == "try":
        require(live["pins"] == Pins(ROOT).state(step), f"the record has other pins of {step} than this checkout")
    print(f"PASS the record of {live['step']} has the compiler and the {len(live['files'])} judged files of this "
          f"checkout: {live['commit']}\nNot checked: {UNCHECKED}")


if __name__ == "__main__":
    main()
