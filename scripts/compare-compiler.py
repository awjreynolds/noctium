#!/usr/bin/env python3
"""Compare default output with a pinned manifest. Run from a built checkout.

python3 scripts/compare-compiler.py
python3 scripts/compare-compiler.py --record build/before.json
python3 scripts/compare-compiler.py --against build/before.json
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "tests/compiler-core/default.json"
SOURCES = """
examples/AggregateSerialization.lean
examples/BoundedScalars.lean
examples/DirectedDisclosure.lean
examples/Disclosure.lean
examples/DoubleBooking/Contract.lean
examples/EligibilityEscrow.lean
examples/EligibilityEscrowComposition.lean
examples/NoctiumPrivateClaim.lean
examples/Owned/Contract.lean
examples/PrivateClaim.lean
examples/PrivateStateCounter.lean
examples/ScalarCellTranscript.lean
examples/ScalarSerialization.lean
examples/SharedPrice/Contract.lean
examples/StandardEvents.lean
examples/Token/Contract.lean
examples/midnight/Counter.lean
examples/openzeppelin/ConfidentialToken.lean
examples/openzeppelin/ConfidentialTokenComposition.lean
examples/openzeppelin/PublicSupply.lean
examples/openzeppelin/ShieldedRoleGate.lean
tests/NestedRecordKeyByteValues.lean
tests/UInt128BoundProbe.lean
""".split()


def digests(directory):
    return {
        path.relative_to(directory).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in directory.rglob("*") if path.is_file()
    }


def compile_set(directory, jobs):
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    env = dict(os.environ, NOCTIUM_USE_LEAN_PATH="1", LEAN_PATH=f"{directory}{os.pathsep}{search}")
    token = Path("examples/openzeppelin/ConfidentialToken.lean")
    module = directory / token.with_suffix(".olean")
    module.parent.mkdir(parents=True)
    def failure(command, label):
        try:
            result = subprocess.run(command, env=env, capture_output=True, text=True)
        except OSError as error:
            return f"{label} failed: {error}"
        if result.returncode:
            return f"{label} failed\n{result.stdout}{result.stderr}".rstrip()
        return None

    token_error = failure(["lean", "-o", module, token], f"{token} import")

    def compile_source(source):
        if token_error and source == "examples/openzeppelin/ConfidentialTokenComposition.lean":
            return f"{source} failed: missing fresh import of {token}"
        output = directory / "files" / source
        return failure([".lake/build/bin/noctium", "compile", source, "--output", output], source)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        failures = [error for error in [token_error, *pool.map(compile_source, SOURCES)] if error]
    return digests(directory / "files"), failures


def compare(expected, actual, failures=()):
    differences = []
    for name in sorted(expected.keys() | actual.keys()):
        if name not in actual:
            differences.append(f"missing {name}")
        elif name not in expected:
            differences.append(f"extra {name}")
        elif actual[name] != expected[name]:
            differences.append(f"changed {name}")
    if failures or differences:
        summary = f"FAIL {len(differences)} differences"
        if failures:
            summary += f", {len(failures)} compilation failures"
        raise SystemExit("\n".join([*failures, *differences, summary]))
    if len(actual) != 267:
        raise SystemExit(f"FAIL expected 267 files, found {len(actual)}")
    print(f"PASS {len(actual)} files match across {len(SOURCES)} sources")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--record", type=Path)
    mode.add_argument("--against", type=Path, default=BASELINE)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    destination = args.record.resolve() if args.record else None
    expected = None if destination else json.loads(args.against.read_text())
    os.chdir(ROOT)
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as directory:
        actual, failures = compile_set(Path(directory), args.jobs)
    if destination:
        if failures:
            raise SystemExit("\n".join([*failures, "FAIL baseline not recorded"]))
        if len(actual) != 267:
            raise SystemExit(f"FAIL expected 267 files, found {len(actual)}")
        destination.write_text(json.dumps(actual, indent=2, sort_keys=True) + "\n")
        print(f"Recorded {len(actual)} files in {destination}")
    else:
        compare(expected, actual, failures)


if __name__ == "__main__":
    main()
