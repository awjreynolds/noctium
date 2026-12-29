#!/usr/bin/env python3
"""Show that renewed packaging digests hide a changed EitherKey circuit from the host.

  check-either-key-disjunction.py ARTIFACTS CHANGED_ZKIR LEAN_FIELDS PUBLIC_FIELDS

The host refuses the changed file while its digest is stale. With a renewed digest the host loads
it, and only the call fails. The Lean check of tests/EitherKey/Refusals.lean refuses the file itself.
"""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

request = runpy.run_path(str(Path(__file__).with_name("check-either-key.py")))["request"]


def refusal(program, directory, cases):
    result = subprocess.run([program, directory], input=request("EitherKey", cases), text=True,
                            capture_output=True, check=False)
    if result.returncode == 0:
        raise SystemExit("the host proved a call of the changed circuit")
    return result.stderr


def expect(text, reason):
    if reason not in text:
        raise SystemExit(f"another refusal: {text.strip()}")


def main():
    artifacts, changed, fields, program = map(Path, sys.argv[1:])
    [cases, *_] = [row["cases"] for row in json.loads(fields.read_text())
                   if row["contract"] == "EitherKey"]
    with tempfile.TemporaryDirectory() as folder:
        copy = Path(folder) / "copy"
        shutil.copytree(artifacts / "Contract", copy)
        shutil.copyfile(changed, copy / "EitherKey.stop.zkir")
        expect(refusal(program, copy, cases), "circuit differs from the compiler record")
        record = json.loads((copy / "noctium.json").read_text())
        [contract] = record["contracts"]
        [entry] = contract["entrypoints"]
        entry["nativeCircuitSha256"] = sha256(changed.read_bytes()).hexdigest()
        (copy / "noctium.json").write_text(json.dumps(record))
        expect(refusal(program, copy, cases), "native circuit assertion or preimage check failed")
    print("PASS with renewed digests the host loads the changed circuit; its call fails")


if __name__ == "__main__":
    main()
