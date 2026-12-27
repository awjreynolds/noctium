#!/usr/bin/env python3
"""Write the finalized ScalarWitness states that the hosts and receipt checks expect.

  write-scalar-states.py [--check] PREPARED_FIXTURE

PREPARED_FIXTURE is the `fixture` directory that sdk/typescript/test/prepare-qualification.py
writes. Its manifest must have the digest pinned there. The states come from the plan and the
verifier key of that bundle, never from a ledger, so a live run stays an independent check.
The Node test runs without the repository and needs its own copy of these values.
With --check nothing is written, and a different file is an error.
"""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from paused_hosts import active

FIXTURE = runpy.run_path(str(HERE / "stage_scalar_fixture.py"))
STATES = ROOT / "tests/fixtures/scalar-witness"
FILES = ("states.json", "deployment.bin", "call.bin", "second-call.bin")
HOST_COPIES = {
    "sdk/android/tests/DevelopmentSmoke.kt": ("callSha256",),
    "sdk/node/tests/localnet-replay.mjs": ("callSha256", "stateBytes"),
    "sdk/swift/Tests/NoctiumTests/WitnessSessionTests.swift": ("callSha256",),
}
COPIES = active(HOST_COPIES)
TEMPLATES = {
    ("sdk/node/tests/localnet-replay.mjs", "stateBytes"): "const EXPECTED_STATE_BYTES = {};",
}


def build(prepared, output):
    FIXTURE["require_digest"](prepared / "bundle/manifest.json", FIXTURE["MANIFEST"])
    subprocess.run(
        ["cargo", "+1.100.0", "run", "--locked", "--quiet", "--manifest-path", "runtime/Cargo.toml",
         "--features", "localnet", "--example", "scalar_states", "--", prepared / "bundle", FIXTURE["MANIFEST"], output],
        cwd=ROOT, check=True)


def copied(text, name, old, new):
    """Replace each value of the old record in one host test. Every value must be there once."""
    for field in HOST_COPIES[name]:
        template = TEMPLATES.get((name, field), "{}")
        before, after = template.format(old[field]), template.format(new[field])
        if text.count(before) != 1:
            sys.exit(f"{name} must have {before} once")
        text = text.replace(before, after)
    return text


def differences(fresh):
    """Give each repository file that differs from the fresh states, with its new content."""
    old = json.loads((STATES / "states.json").read_bytes())
    new = json.loads((fresh / "states.json").read_bytes())
    wanted = {STATES / name: (fresh / name).read_bytes() for name in FILES}
    for name in COPIES:
        wanted[ROOT / name] = copied((ROOT / name).read_text(), name, old, new).encode()
    return {path: data for path, data in wanted.items()
            if not path.is_file() or path.read_bytes() != data}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="write nothing, fail on a difference")
    parser.add_argument("prepared", type=Path)
    arguments = parser.parse_args()
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="scalar-states.", dir=scratch) as directory:
        fresh = Path(directory) / "states"
        build(arguments.prepared.resolve(strict=True), fresh)
        changed = differences(fresh)
    for path, data in changed.items():
        if not arguments.check:
            path.write_bytes(data)
        print(f"{'differs' if arguments.check else 'written'}: {path.relative_to(ROOT)}")
    print(f"{len(changed)} of {len(FILES) + len(COPIES)} files changed")
    if arguments.check and changed:
        sys.exit("run write-scalar-states.py without --check")


if __name__ == "__main__":
    main()
