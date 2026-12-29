#!/usr/bin/env python3
"""Compare the published fields of the EitherKey builds in Lean with those of real proofs.

  check-either-key.py ARTIFACTS LEAN_FIELDS PUBLIC_FIELDS

ARTIFACTS holds one compiler output for each build. LEAN_FIELDS is what
tests/EitherKey/Fields.lean writes to EITHER_KEY_FIELDS. PUBLIC_FIELDS is the
public_fields example of the runtime.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

DIRECTORIES = {"EitherKey": "Contract", "EitherKeyLeak": "Leak", "EitherKeyControl": "Control"}
PROOF_KEYS = {"case", "fields", "reads", "secrets", "returns", "skipped", "k"}


def encoded(values):
    return {"kind": "bytes", "values": values}


def request(contract, cases):
    def state(case, stopped):
        return {"A": encoded(case["A"]), "B": encoded(case["B"]), "stopped": stopped}

    return json.dumps({"file": f"{contract}.stop", "cases": [
        {"name": case["case"], "before": state(case, False), "after": state(case, True),
         "inputs": {"code": encoded(case["code"])}} for case in cases]})


def prove(program, artifacts, contract, cases):
    result = subprocess.run([program, artifacts / DIRECTORIES[contract]], capture_output=True,
                            input=request(contract, cases), text=True, check=False)
    if result.returncode:
        raise SystemExit(f"{contract}: {result.stderr.strip()}")
    return json.loads(result.stdout)


def same_file(artifacts, contract, digest):
    file = artifacts / DIRECTORIES[contract] / f"{contract}.stop.zkir"
    if sha256(file.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"{contract}: Lean read another circuit file")


def compare(contract, expected, proved):
    lines = []
    for model, proof in zip(expected, proved, strict=True):
        if set(proof) != PROOF_KEYS:
            raise SystemExit(f"{contract}, {model['case']}: another proof record")
        for key in ("case", "fields", "reads"):
            if model[key] != proof[key]:
                raise SystemExit(f"{contract}, {model['case']}: {key} differ from the proof")
        if (proof["returns"], proof["secrets"]) != ({"done": True}, 32):
            raise SystemExit(f"{contract}, {model['case']}: another result")
    for left, right in zip(proved[::2], proved[1::2], strict=True):
        pairs = enumerate(zip(left["fields"], right["fields"], strict=True))
        changed = [(i, *pair) for i, pair in pairs if pair[0] != pair[1]]
        if bool(changed) != (contract == "EitherKeyLeak"):
            raise SystemExit(f"{contract}, {left['case']}: the codes differ in {changed}")
        first = f"first at field {changed[0]}" if changed else "nowhere"
        skipped = [row["skipped"] for row in (left, right)]
        lines.append(f"PASS {contract}, {left['case'].split(',')[0]}: {len(left['fields'])} fields, "
                     f"skipped {skipped}, k={left['k']}, two verified proofs equal Lean, "
                     f"codes differ {first}")
    return lines


def main():
    artifacts, fields, program = map(Path, sys.argv[1:])
    builds = {}
    for row in json.loads(fields.read_text()):
        same_file(artifacts, row["contract"], row["digest"])
        builds.setdefault(row["contract"], []).extend(row["cases"])
    if set(builds) != set(DIRECTORIES) or any(len(cases) != 4 for cases in builds.values()):
        raise SystemExit("expected three builds with two codes in two states")
    with ThreadPoolExecutor(3) as pool:
        proved = pool.map(lambda item: prove(program, artifacts, *item), builds.items())
        for (contract, cases), rows in zip(builds.items(), proved, strict=True):
            print("\n".join(compare(contract, cases, rows)))


if __name__ == "__main__":
    main()
