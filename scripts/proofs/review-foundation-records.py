#!/usr/bin/env python3
"""Review both retained Foundation records under an explicit local policy."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
FOUNDATION = runpy.run_path(str(HERE / "check-foundation-source-profile.py"))
RECORD = runpy.run_path(str(HERE / "verify-proof-profile.py"))
SOURCE = ("source-functional", "source-privacy", "artifact-identity")


def review(values, policy):
    profile, raw, target = FOUNDATION["profile_data"]()
    directories = FOUNDATION["operation_paths"](values, "record")
    expected = [op["operation"] for op in profile["operations"]]
    if set(expected) != set(RECORD["PINS"]) or len(expected) != len(set(expected)):
        raise ValueError("review the retained pins against the Foundation operation list")
    if set(directories) != set(expected):
        raise ValueError(f"provide one record for each of {expected}, received {sorted(directories)}")
    records = []
    for op in profile["operations"]:
        name = op["operation"]
        try:
            report = RECORD["verify"](name, directories[name])
        except (OSError, ValueError) as error:
            raise ValueError(f"{name} {error}") from error
        if report["profile"] != {k: target[k] for k in ("name", "sha256")}:
            raise ValueError(f"{name} target profile mismatch")
        roles = {role["role"]: role for role in report["roles"]}
        for kind in ("functional", "privacy"):
            role = roles.get(kind, {})
            if (role.get("proofDeclaration") != op[kind + "Proof"]
                    or role.get("policyDeclaration") != op["policy"]):
                raise ValueError(f"{name} replay the registered {kind} proof and policy")
        gates = {g["name"]: g for g in report["gates"]}
        if not set(SOURCE) <= gates.keys():
            raise ValueError(f"{name} regenerate all source and artifact gates")
        gaps = [gate for gate in gates.values() if gate["status"] != "checked"]
        unmet = [gate["name"] for gate in gaps if policy == "strict-v1" or gate["name"] in SOURCE]
        # Foundation also tracks requirements absent from individual reports.
        if policy == "strict-v1":
            unmet.extend("foundation/" + item["name"] for item in profile["openRequirements"])
        records.append({"operation": name, "gates": report["gates"], "unmet": unmet,
                        "proofs": [role["proofDeclaration"] for role in report["roles"]],
                        "recordSha256": RECORD["PINS"][name][0]})
    return {"policy": policy, "profile": profile["name"], "target": target,
            "profileSha256": hashlib.sha256(raw).hexdigest(), "records": records,
            "openRequirements": profile["openRequirements"], "excludedScope": profile["excludedScope"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--policy", required=True, choices=("source-v1", "strict-v1"))
    parser.add_argument("--record", required=True, action="append", metavar="OPERATION=DIR")
    args = parser.parse_args()
    try:
        result = review(args.record, args.policy)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))
    for record in result["records"]:
        repairs = {gate["name"]: gate["repairAction"] for gate in record["gates"]}
        repairs.update({"foundation/" + item["name"]: item["requiredEvidence"]
                        for item in result["openRequirements"]})
        for gap in record["unmet"]:
            print(f"{record['operation']} {result['target']['name']} {args.policy} "
                  f"{gap}: {repairs[gap]}", file=sys.stderr)
    return int(any(record["unmet"] for record in result["records"]))


if __name__ == "__main__":
    sys.exit(main())
