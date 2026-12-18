#!/usr/bin/env python3
"""Exercise replay rejection paths against Rust-generated call cases."""

import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
REPLAY = ROOT / "scripts/proofs/MintParentReplay.lean"


def invoke(path):
    return subprocess.run(
        ["lean", "-DElab.async=false", "-DwarningAsError=true", "--run", str(REPLAY), str(path)],
        cwd=ROOT, env=os.environ.copy(), capture_output=True, text=True, timeout=120,
    )


def run(data, work):
    path = work / "mint-parent-replay.json"
    path.write_text(json.dumps(data, separators=(",", ":")))
    return invoke(path)


def rejected(data, work, label):
    result = run(data, work)
    if result.returncode != 1 or "mint parent replay rejected:" not in result.stderr:
        raise AssertionError(f"{label} was not rejected in a controlled way: {result.stdout}\n{result.stderr}")


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: test-mint-parent-replay.py <rust-cases.json>")
    source = Path(sys.argv[1]).resolve(strict=True)
    result = invoke(source)
    if result.returncode != 0 or "Mint parent replay matched all 8 Rust cases." not in result.stdout:
        raise AssertionError(f"valid replay failed: {result.stdout}\n{result.stderr}")
    original = json.loads(source.read_text())
    with tempfile.TemporaryDirectory(prefix="mint-parent-replay-", dir=source.parent) as temporary:
        work = Path(temporary)
        changed = copy.deepcopy(original)
        changed[0]["parents"] = None
        rejected(changed, work, "wrong parent")

        rejected(original[:-1], work, "missing row")
        changed = copy.deepcopy(original)
        changed[-1] = copy.deepcopy(changed[0])
        rejected(changed, work, "duplicate row")

        changed = copy.deepcopy(original)
        selector = [1] + changed[0]["second"]["entryPointHash"][1:]
        changed[0]["second"]["entryPointHash"] = selector
        changed[0]["first"]["claims"][0]["entryPointHash"] = selector
        rejected(changed, work, "jointly altered child and claim selector")

        changed = copy.deepcopy(original)
        changed[0]["second"]["communicationCommitment"] = "01"
        rejected(changed, work, "noncanonical commitment decimal")

        changed = copy.deepcopy(original)
        changed[0]["first"]["address"][0] = 256
        rejected(changed, work, "out-of-range byte")

        changed = copy.deepcopy(original)
        changed[0]["name"] = "linked-copy"
        rejected(changed, work, "mislabelled case")

    print("Mint parent replay passed: 1 positive case and 7 rejection mutations")


if __name__ == "__main__":
    main()
