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
    if policy not in ("source-v1", "strict-v1"):
        raise ValueError(f"unknown Foundation review policy {policy}")
    profile, raw, target = FOUNDATION["profile_data"]()
    directories = FOUNDATION["operation_paths"](values, "record")
    expected = [op["operation"] for op in profile["operations"]]
    # The verifier also serves independent profiles such as ConfidentialToken.mint.
    # Only submitted records must match this pinned operation registry exactly.
    if len(expected) != len(set(expected)):
        raise ValueError("duplicate Foundation operation")
    missing = sorted(set(expected) - RECORD["PINS"].keys())
    if missing:
        raise ValueError(f"{profile['name']} missing reviewed report pins for {missing}")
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
                        "evidence": report, "recordSha256": RECORD["PINS"][name][0]})
    return {"policy": policy, "profile": profile["name"], "target": target,
            "profileSha256": hashlib.sha256(raw).hexdigest(), "records": records,
            "privacyObservation": profile["privacyObservation"],
            "admittedFragment": profile["admittedFragment"],
            "openRequirements": profile["openRequirements"], "excludedScope": profile["excludedScope"]}


def markdown(result):
    lines = [f"# {result['profile']} review", "",
             f"Policy `{result['policy']}`. Profile SHA-256 `{result['profileSha256']}`.", "",
             "## Observer and scope", ""]
    for field, value in result["privacyObservation"].items():
        lines.append(f"- `{field}` {value}")
    lines.extend(["", "## Admitted fragment", ""])
    for field, value in result["admittedFragment"].items():
        lines.append(f"- `{field}` {', '.join(value) if isinstance(value, list) else value}")
    lines.extend(["", "Outside this profile", ""])
    lines.extend(f"- {scope}" for scope in result["excludedScope"])
    lines.extend(["", "## Requirements beyond the operation reports", ""])
    for item in result["openRequirements"]:
        lines.append(f"- `{item['name']}` {item['requiredEvidence']}")
    for record in result["records"]:
        lines.extend(["", RECORD["RENDER"]["render_markdown"](record["evidence"]).rstrip(), "",
                      f"Record SHA-256 `{record['recordSha256']}`.", ""])
        if record["unmet"]:
            lines.append("Unmet under this policy")
            lines.extend(f"- `{gap}`" for gap in record["unmet"])
        else:
            lines.append("The selected checks passed. Release approval is separate.")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--policy", required=True, choices=("source-v1", "strict-v1"))
    parser.add_argument("--record", required=True, action="append", metavar="OPERATION=DIR")
    parser.add_argument("--format", choices=("json", "markdown"), default="json")
    args = parser.parse_args()
    try:
        result = review(args.record, args.policy)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(markdown(result) if args.format == "markdown" else json.dumps(result, indent=2))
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
