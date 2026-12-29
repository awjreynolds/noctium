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


def sampled(contract, cases):
    def require(holds, reason):
        if not holds:
            raise SystemExit(f"{contract}: {reason}")

    require(len(cases) == 4, "another number of calls")
    require(all({"case", "code", "A", "B"} <= set(case) for case in cases), "another record")
    states = [(case["A"], case["B"]) for case in cases]
    for case, digest in zip(cases, "ABAB", strict=True):
        require(case["case"].endswith(f"code {digest}"), "another order of codes")
        require(list(sha256(bytes(case["code"])).digest()) == case[digest],
                f"a code does not open digest {digest}")
        require(case["A"] != case["B"], "both digests are the same")
    require(states[0] == states[1] and states[2] == states[3], "a pair has two states")
    require(states[0][0] != states[2][0], "both pairs start from the same digest A")


def same_file(artifacts, contract, digest):
    file = artifacts / DIRECTORIES[contract] / f"{contract}.stop.zkir"
    if sha256(file.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"{contract}: Lean read another circuit file")


def compare(contract, expected, proved):
    lines = []
    if len(expected) != 4 or len(proved) != 4:
        raise SystemExit(f"{contract}: another number of calls")
    for model, proof in zip(expected, proved, strict=True):
        if set(proof) != PROOF_KEYS or not {"case", "fields", "reads"} <= set(model):
            raise SystemExit(f"{contract}: another record")
        for key in ("case", "fields", "reads"):
            if model[key] != proof[key]:
                raise SystemExit(f"{contract}, {model['case']}: {key} differ from the proof")
        if proof["secrets"] != 32 or list(proof["returns"]) != ["done"] or (
                proof["returns"]["done"] is not True):
            raise SystemExit(f"{contract}, {model['case']}: another result")
    for left, right in zip(proved[::2], proved[1::2], strict=True):
        if len(left["fields"]) != len(right["fields"]):
            raise SystemExit(f"{contract}, {left['case']}: another number of fields")
        pairs = enumerate(zip(left["fields"], right["fields"], strict=True))
        changed = [(i, *pair) for i, pair in pairs if pair[0] != pair[1]]
        if bool(changed) != (contract == "EitherKeyLeak"):
            raise SystemExit(f"{contract}, {left['case']}: the codes differ in {changed}")
        first = f"first at field {changed[0]}" if changed else "nowhere"
        skipped = [row["skipped"] for row in (left, right)]
        state = left["case"].split(",")[0]
        lines.append(f"PASS {contract}, {state}: {len(left['fields'])} fields, "
                     f"skipped {skipped}, k={left['k']}, two verified proofs equal Lean, "
                     f"codes differ {first}")
    return lines


def main():
    artifacts, fields, program = map(Path, sys.argv[1:])
    builds = {}
    for row in json.loads(fields.read_text()):
        same_file(artifacts, row["contract"], row["digest"])
        builds.setdefault(row["contract"], []).extend(row["cases"])
    if set(builds) != set(DIRECTORIES):
        raise SystemExit("expected three builds")
    for contract, cases in builds.items():
        sampled(contract, cases)
    with ThreadPoolExecutor(3) as pool:
        proved = pool.map(lambda item: prove(program, artifacts, *item), builds.items())
        for (contract, cases), rows in zip(builds.items(), proved, strict=True):
            print("\n".join(compare(contract, cases, rows)))


if __name__ == "__main__":
    main()
