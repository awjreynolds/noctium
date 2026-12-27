#!/usr/bin/env python3
"""Accept one reviewed PrivateClaim run for the committed records and the present source."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
compiler_digest = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["compiler_digest"]
CURRENT = "tests/private-claim-current.json"
RECORDS = {
    CURRENT: "records/private-claim-current.json",
    "tests/private-claim-restored.json": "records/private-claim-restored.json",
    "tests/deployment57-public/audit.json": "audit/audit.json",
    "tests/deployment57-public/deployment.json": "execution/deployment.json",
    "tests/deployment57-public/native-toolchain.json": "public/native-toolchain.json",
    "tests/deployment57-public/specification.json": "public/specification.json",
}
RUNTIME = ("runtime/src", "runtime/include", "runtime/Cargo.toml", "runtime/Cargo.lock", "runtime/build.rs",
           "runtime/examples/audit_claim_deployment.rs", "scripts/proofs/check-private-claim-deployment.py",
           "examples/PrivateClaim.lean")


def require(ok, label):
    if not ok:
        raise ValueError("private claim run: " + label)


def check(root, run):
    for committed, produced in RECORDS.items():
        require((root / committed).read_bytes() == (run / produced).read_bytes(),
                f"{committed} is not the file of this run")
    record = json.loads((root / CURRENT).read_bytes())
    require(record["specification"]["compilerDigest"] == compiler_digest(root, "HEAD"),
            "another compiler, make a new run")
    changed = subprocess.run(["git", "diff", "--name-only", record["runtimeSourceCommit"], "--", *RUNTIME],
                             cwd=root, check=True, capture_output=True, text=True).stdout.split()
    require(not changed, "sources changed since the run, make a new one: " + ", ".join(changed))
    return len(RECORDS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    try:
        count = check(ROOT, parser.parse_args().run)
    except (OSError, ValueError, KeyError, TypeError) as error:
        sys.exit(str(error))
    print(f"The run gives {count} committed records and matches the present source")


if __name__ == "__main__":
    main()
