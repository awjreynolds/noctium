#!/usr/bin/env python3
"""Check the milestone inventory and reviewed result bindings without running row commands."""
import argparse
from collections import Counter
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "docs/compatibility/native-220.json"
MATRIX = ROOT / "docs/compatibility/compact-feature-matrix.json"
SOURCE = "00aaaa196402f7e2ac4be2c964837005f6f2d758"
MATRIX_SHA = "99315251cfa5494cf595595ba0233c984ed5ba92dba274a23f68dd749f318e63"
SCOPE_SHA = "c59e8f26b4d5cb114bcff595503863e9a3d0b55019448139ca402e3e81758562"
PROFILE = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
PROFILE_SHA = "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093"
STATUSES = {"accepted", "needs evidence", "needs implementation", "blocked"}
FIELDS = ("id", "behavior", "domain", "success", "boundary", "path", "check", "owner", "requiredWork")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(name):
    path = (ROOT / name).resolve()
    if not path.is_relative_to(ROOT) or not path.is_file():
        raise ValueError(f"missing or external evidence path {name}")
    return digest(path.read_bytes())


def check_scope(ids):
    counts = Counter(ids)
    duplicate = [key for key, n in counts.items() if n != 1]
    if duplicate:
        raise ValueError(f"duplicate IDs {duplicate}")
    if len(counts) != 220:
        raise ValueError(f"expected 220 IDs, found {len(counts)}")
    if digest("".join(i + "\n" for i in sorted(ids)).encode("ascii")) != SCOPE_SHA:
        raise ValueError("scope digest mismatch")


def check_source(receipt):
    sources, hashes = receipt["source"], receipt["sourceSha256"]
    if isinstance(sources, str):
        hashes = {sources: hashes}
    elif (not isinstance(sources, list) or not sources or not isinstance(hashes, dict)
          or not set(sources) <= hashes.keys()):
        raise ValueError("incomplete receipt source hashes")
    # Multi-source records also bind harnesses, public headers and the lockfile.
    for name, expected in hashes.items():
        if file_hash(name) != expected:
            raise ValueError(f"stale source for {name}")


def check_receipts(files):
    for name in files:
        if name.endswith(".json"):
            data = json.loads((ROOT / name).read_bytes())
            if isinstance(data, dict) and "sourceSha256" in data and "source" in data:
                check_source(data)


def subject(row):
    fields = {key: row[key] for key in (*FIELDS, "dependencies", "evidence")}
    return digest(json.dumps(fields, sort_keys=True, separators=(",", ":")).encode())


def production_paths(row):
    return re.split(r" -> | \+ |, ", row["path"])


def check_inputs(key, inputs):
    if not isinstance(inputs, dict) or not inputs:
        raise ValueError(f"{key} missing input hashes")
    for name, expected in inputs.items():
        if file_hash(name) != expected:
            raise ValueError(f"{key} stale evidence {name}")
    check_receipts(inputs)


def check_result(row):
    key = row["id"]
    result = row.get("result")
    if not result or result.get("subjectSha256") != subject(row):
        raise ValueError(f"{key} missing or mismatched result")
    inputs = result["files"]
    required = set(row["evidence"]) | set(production_paths(row))
    if not required <= inputs.keys() or inputs.get(PROFILE) != PROFILE_SHA:
        raise ValueError(f"{key} incomplete inputs or wrong profile")
    check_inputs(key, inputs)
    if not all(result.get(field, "").strip() for field in
               ("revision", "positive", "negative", "review", "record", "resolution")):
        raise ValueError(f"{key} incomplete review")
    if result["record"] not in inputs:
        raise ValueError(f"{key} unbound observation record")
    record = json.loads((ROOT / result["record"]).read_bytes())
    check_inputs(key, record["sharedInputs"])
    observation = record["observations"][key]
    checks = observation["checks"]
    if (not isinstance(checks, list) or not checks
            or not all(isinstance(name, str) and name.strip() for name in checks)
            or len(set(checks)) != len(checks)):
        raise ValueError(f"{key} missing or duplicate check names")
    if (record["revision"] != result["revision"] or
            not re.fullmatch(r"[0-9a-f]{40}", record["revision"]) or
            record["profileSha256"] != PROFILE_SHA or
            observation["subjectSha256"] != subject(row) or
            observation["positive"] != result["positive"] or
            observation["negative"] != result["negative"] or
            observation["passed"] is not True):
        raise ValueError(f"{key} mismatched observation")


def validate(table, final=False):
    if table["source"] != SOURCE or table["version"] != 1:
        raise ValueError("wrong frozen revision or schema")
    if digest(MATRIX.read_bytes()) != MATRIX_SHA or file_hash(PROFILE) != PROFILE_SHA:
        raise ValueError("matrix or native target changed")
    frozen = [f["id"] for f in json.loads(MATRIX.read_bytes())["features"]
              if f["layer"] != "noctium-extension"]
    check_scope(frozen)
    rows = table["rows"]
    check_scope([r["id"] for r in rows])
    index = {r["id"]: r for r in rows}
    graph = TopologicalSorter()
    for key, row in index.items():
        status = row["status"]
        if status not in STATUSES or not all(row[k].strip() for k in FIELDS):
            raise ValueError(f"{key} invalid status or empty criterion")
        if not row["evidence"]:
            raise ValueError(f"{key} missing evidence location")
        for name in row["evidence"] + production_paths(row):
            if not (ROOT / name).resolve().is_relative_to(ROOT) or not (ROOT / name).is_file():
                raise ValueError(f"{key} unknown evidence {name}")
        dependencies = row["dependencies"]
        if set(dependencies) - index.keys():
            raise ValueError(f"{key} unknown dependency")
        graph.add(key, *dependencies)
        if status == "accepted":
            if any(index[d]["status"] != "accepted" for d in dependencies):
                raise ValueError(f"{key} unresolved gap or prerequisite")
            check_result(row)
    graph.prepare()
    counts = Counter(r["status"] for r in rows)
    if final and counts["accepted"] != 220:
        raise ValueError(f"only {counts['accepted']} of 220 accepted")
    return {s: counts[s] for s in sorted(STATUSES)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--final", action="store_true", help="require all native outcomes")
    args = parser.parse_args()
    try:
        print(json.dumps(validate(json.loads(TABLE.read_bytes()), args.final)))
    except (OSError, KeyError, TypeError, ValueError, AttributeError) as error:
        raise SystemExit(str(error)) from error
