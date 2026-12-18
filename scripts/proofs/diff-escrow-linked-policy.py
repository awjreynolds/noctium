#!/usr/bin/env python3
"""Compare a linked-vault policy record with the pinned candidate baseline."""

import argparse
import json
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
BASELINE = HERE.parents[1] / "docs/development/escrow-linked-policy-candidate.json"
BASELINE_PIN = "b64ee47b69ab1b57dda8ac7d4346844865a8c4c7475f405a2eea8e30e88978ac"
OBSERVER_DIFF = runpy.run_path(str(HERE / "diff-observer-evidence.py"))
ARTIFACT = runpy.run_path(str(HERE / "check-source-operation-artifacts.py"))
read = OBSERVER_DIFF["read"]
require, sha, parse = ARTIFACT["require"], ARTIFACT["sha256"], ARTIFACT["strict_json"]


def object_member(record, name):
    value = record.get(name, {})
    require(type(value) is dict, f"invalid_policy_object:{name}")
    return value


def sections(record, known_fields):
    scope = object_member(record, "scope")
    observers = {f"observers.{name}": value for name, value in object_member(scope, "observers").items()}
    if "visibility" in scope:
        observers["visibility"] = scope["visibility"]
    evidence = object_member(record, "evidence")
    rows = evidence.get("roots", [])
    require(type(rows) is list, "invalid_policy_roots")
    roles = {}
    for row in rows:
        require(type(row) is dict and row.keys() == {"declaration", "channel", "kind"}
                and all(type(value) is str and value.strip() for value in row.values()), "invalid_policy_root")
        name = row["declaration"]
        require(name not in roles, f"duplicate_policy_root:{name}")
        roles[name] = {"channel": row["channel"], "kind": row["kind"]}
    artifacts = {f"artifactSha256.{name}": pin for name, pin in object_member(record, "artifactSha256").items()}
    if "targetProfileSha256" in record:
        artifacts["targetProfileSha256"] = record["targetProfileSha256"]
    return {
        "policy": {key: record[key] for key in ("schemaVersion", "operation", "childOperation") if key in record},
        "policy-scope": {key: value for key, value in scope.items() if key not in ("observers", "visibility")},
        "observer-scope": observers,
        "source": object_member(record, "sourceSha256"),
        "artifact": artifacts,
        "role": roles,
        "evidence": {key: value for key, value in evidence.items() if key != "roots"},
        "approval": {key: record[key] for key in ("status", "independentPolicyReviewVerified", "releaseApproved")
                     if key in record},
        "unrecognized": {key: value for key, value in record.items() if key not in known_fields},
    }


def field_changes(category, before, after):
    for field in sorted(before.keys() | after.keys()):
        change = {"category": category, "field": field}
        if field in before:
            change["before"] = before[field]
        if field in after:
            change["after"] = after[field]
        # JSON types matter. In particular, false and 0 are distinct approval claims.
        if ("before" not in change or "after" not in change
                or json.dumps(change["before"], sort_keys=True) != json.dumps(change["after"], sort_keys=True)):
            yield change


def compare(candidate):
    require(type(candidate) is bytes and len(candidate) <= OBSERVER_DIFF["LIMIT"], "invalid_linked_policy_bytes")
    baseline = read(BASELINE)
    require(sha(baseline) == BASELINE_PIN, "linked_policy_baseline_pin_mismatch")
    prior = parse(baseline, "linked_policy_baseline")
    latest = parse(candidate, "linked_policy_candidate")
    json.dumps(latest, allow_nan=False)
    before, after = sections(prior, prior.keys()), sections(latest, prior.keys())
    changes = [change for category in before for change in field_changes(category, before[category], after[category])]

    shared_roots = before["role"].keys() & after["role"].keys()
    old_order, new_order = ([name for name in side["role"] if name in shared_roots] for side in (before, after))
    if old_order != new_order:
        changes.append({"category": "evidence", "field": "rootOrder", "before": old_order, "after": new_order})
    matched = candidate == baseline
    return {"operation": prior["operation"], "childOperation": prior["childOperation"],
            "baselineSha256": BASELINE_PIN, "candidateSha256": sha(candidate), "bytesMatch": matched,
            "formatOnly": not matched and not changes, "changes": changes,
            "invalidated": sorted({change["category"] for change in changes}),
            "independentPolicyReviewVerified": False, "releaseApproved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    try:
        result = compare(read(args.candidate))
    except (OSError, ValueError, RecursionError):
        parser.exit(2, "Invalid linked-vault policy comparison.\n")
    print(json.dumps(result, sort_keys=True))
    return 0 if result["bytesMatch"] else 1


if __name__ == "__main__":
    sys.exit(main())
