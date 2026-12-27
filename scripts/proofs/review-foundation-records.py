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
SOURCE_BRIDGE_RECORD = HERE.parents[1] / "docs/development/foundation-source-bridge.json"
SOURCE_BRIDGE_PIN = "781a827225947e84406eecc888f2e4f3daa3e8cafb5112f1053ed4d6261c0d67"
SOURCE_BRIDGE_ROOTS = {
    "PrivateClaim.claim": "Noctium.FoundationSourceBridge.claim",
    "BoundedScalars.apply": "Noctium.FoundationSourceBridge.bounded",
}


EXECUTION_RECORD = HERE.parents[1] / "docs/development/foundation-source-execution.json"
EXECUTION_PIN = "ba545882d27ff5a0445cf5d426df92c4d3a012994ad7f6144f3679e7834d9b2d"
EXECUTION_NAMESPACE = "Noctium.FoundationSourceExecution."
EXECUTION_SCOPES = {
    "BoundedScalars.apply": {
        "bounded_execution": "Full evaluator result in the fixed context for any environment and initial state",
        "bounded_decision": "Outputs, state and refusal for bounded inputs and the configured total cell",
    },
    "PrivateClaim.claim": {
        "claim_execution": "Full evaluator result for modulus above three, any environment and initial state",
        "claim_decision": "Outputs, state and refusal for canonical inputs and bounded root and campaign",
    },
}
SELECTION = "crossed_entrypoints"


SUPPLEMENT = runpy.run_path(str(HERE / "check-foundation-supplement.py"))
SUPPLEMENT_RECORD = HERE.parents[1] / "docs/development/foundation-supplement.json"
CHANNELS = {
    "foundation.bounded-scalars-abi": (
        "BoundedScalars.apply", "BoundedScalarsABI",
        "Parsed input map and observed prior cell, excluding the host parser"),
    "foundation.bounded-scalars-raw-abi": (
        "BoundedScalars.apply", "BoundedScalarsRawABI",
        "Lean ASCII configuration parser and synthetic prior cell, excluding general Rust parser agreement"),
    "foundation.private-claim-impact-lowering": (
        "PrivateClaim.claim", "PrivateClaimImpactLowering",
        "Selected claim entrypoint and Impact lowering mode"),
    "foundation.private-claim-history": (
        "PrivateClaim.claim", "PrivateClaimHistory",
        "Source claim retries after intervening successful claims"),
    "foundation.private-claim-native-history": (
        "PrivateClaim.claim", "PrivateClaimNativeHistory",
        "Linked steps and retries in the decoded VM model, excluding processor agreement"),
}


def read_supplement():
    raw = RECORD["checked"](SUPPLEMENT_RECORD, SUPPLEMENT["REPORT"], subject="Foundation supplement")
    report = FOUNDATION["ARTIFACT_CHECKER"]["strict_json"](raw, "foundation_supplement")
    groups = {channel: [] for channel in CHANNELS}
    seen = set()
    for theorem in report["evidence"]:
        channel, root = theorem["channel"], theorem["declaration"]
        if (channel not in CHANNELS or root in seen
                or not root.startswith("Noctium." + CHANNELS[channel][1] + ".")):
            raise ValueError("Foundation supplement declaration mismatch")
        seen.add(root)
        groups[channel].append(theorem)
    if not all(groups.values()):
        raise ValueError("missing Foundation supplement channel")
    return groups


def read_execution():
    raw = RECORD["checked"](EXECUTION_RECORD, EXECUTION_PIN, subject="Foundation source execution")
    theorems = FOUNDATION["ARTIFACT_CHECKER"]["strict_json"](raw, "foundation_source_execution")
    expected = {EXECUTION_NAMESPACE + name for rows in EXECUTION_SCOPES.values() for name in rows}
    if set(theorems) != expected | {EXECUTION_NAMESPACE + SELECTION}:
        raise ValueError("Foundation source execution declaration set mismatch")
    return theorems


def read_source_bridge():
    raw = RECORD["checked"](SOURCE_BRIDGE_RECORD, SOURCE_BRIDGE_PIN, subject="Foundation source bridge")
    theorems = FOUNDATION["ARTIFACT_CHECKER"]["strict_json"](raw, "foundation_source_bridge")
    if set(theorems) != set(SOURCE_BRIDGE_ROOTS.values()):
        raise ValueError("Foundation source bridge declaration set mismatch")
    return theorems


def review(values, policy, completeness_record=None, completeness_pin=None,
           private_claim_ledger_record=None, private_claim_ledger_pin=None):
    if (completeness_record is None) != (completeness_pin is None):
        raise ValueError("the optional BoundedScalars record requires a separate reviewed digest")
    if (private_claim_ledger_record is None) != (private_claim_ledger_pin is None):
        raise ValueError("the PrivateClaim ledger review requires a separate reviewed digest")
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
    digest = hashlib.sha256(raw).hexdigest()
    syntax = read_source_bridge()
    execution = read_execution()
    supplement = read_supplement()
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
        if len(roles) != len(report["roles"]):
            raise ValueError(f"{name} duplicated proof role")
        for kind in ("functional", "privacy"):
            role = roles.get(kind, {})
            if (role.get("proofDeclaration") != op[kind + "Proof"]
                    or role.get("policyDeclaration") != op["policy"]):
                raise ValueError(f"{name} replay the registered {kind} proof and policy")
        gates = {g["name"]: g for g in report["gates"]}
        if len(gates) != len(report["gates"]) or not set(SOURCE) <= gates.keys():
            raise ValueError(f"{name} regenerate all source and artifact gates")
        # Only these three checked gates establish Foundation roles. In particular,
        # BoundedScalars' generic relation and funded receipt reference do not
        # discharge native preservation or deployed identity.
        pin = RECORD["PINS"][name][0]
        discharges = {}
        for kind, role_name in (("functional", "source-policy"), ("privacy", "privacy")):
            role = roles[kind]
            provenance = role["provenance"]
            if (provenance["operation"] != name
                    or provenance["modelSha256"] != FOUNDATION["model_pin"](op)
                    or provenance["proofExportSha256"] != FOUNDATION["PROOF_EXPORT_PINS"][name]
                    or provenance["artifactSha256"] != FOUNDATION["ARTIFACT_PINS"][name]
                    or any(provenance["sourceSha256"].get(path) != sha
                           for path, sha in FOUNDATION["SOURCE_PINS"][name].items())):
                raise ValueError(f"{name} {kind} provenance differs from the Foundation pins")
            gate = "source-" + kind
            if gates[gate]["status"] == "checked":
                discharges[role_name] = {
                    "kind": "retained-source-proof-role", "recordSha256": pin, "gate": gate,
                    "proofDeclaration": role["proofDeclaration"], "proposition": role["proposition"],
                    "roleIdentitySha256": provenance["roleIdentitySha256"],
                }
        if gates["artifact-identity"]["status"] == "checked":
            discharges["artifact-bytes"] = {
                "kind": "retained-operation-artifacts", "recordSha256": pin,
                "gate": "artifact-identity", "nativeIdentitySha256": FOUNDATION["ARTIFACT_PINS"][name],
            }
        assurance = FOUNDATION["assurance_rows"](profile, digest, name, discharges)
        elaboration = next(row for row in assurance if row["role"] == "elaboration")
        if elaboration["status"] == "open" and elaboration.get("supplementaryEvidence"):
            root = SOURCE_BRIDGE_ROOTS[name]
            theorem = syntax[root]
            elaboration["supplementaryEvidence"].append({
                "kind": "retained-source-syntax",
                "proofDeclaration": root,
                "proposition": theorem["proposition"],
                "kernelAxioms": theorem["axioms"],
                "recordSha256": SOURCE_BRIDGE_PIN,
                "profileSha256": digest,
                "operation": name,
                "executionScope": ("Exact parsed fixture and imported typed contract after erasing source "
                                   "locations, with Lean parser trust"),
                "unmetCriterion": "General source-to-elaboration preservation remains open.",
            })
            scopes = {**EXECUTION_SCOPES[name], SELECTION: "Four specific wrong contract or entrypoint names"}
            for suffix, scope in scopes.items():
                root = EXECUTION_NAMESPACE + suffix
                elaboration["supplementaryEvidence"].append({
                    "kind": "retained-source-execution",
                    "proofDeclaration": root,
                    "proposition": execution[root]["proposition"],
                    "kernelAxioms": execution[root]["axioms"],
                    "recordSha256": EXECUTION_PIN,
                    "profileSha256": digest,
                    "operation": name,
                    "executionScope": scope,
                    "unmetCriterion": "Lean parser trust and general elaboration preservation remain open.",
                })
        if completeness_record is not None and name == "BoundedScalars.apply":
            completeness = runpy.run_path(str(HERE / "foundation-bounded-completeness.py"))
            if not set(SOURCE) <= {gate for gate, row in gates.items() if row["status"] == "checked"}:
                raise ValueError(f"{name} optional completeness requires checked source and artifact gates")
            identity = completeness["provenance"](
                digest, target, FOUNDATION["model_pin"](op), FOUNDATION["PROOF_EXPORT_PINS"][name],
                FOUNDATION["SOURCE_PINS"][name], FOUNDATION["ARTIFACT_PINS"][name])
            raw_completeness = RECORD["checked"](completeness_record, completeness_pin)
            evidence = completeness["retained"](raw_completeness, identity)
            completeness["attach"](assurance, evidence)
        if private_claim_ledger_record is not None and name == "PrivateClaim.claim":
            if not set(SOURCE) <= {gate for gate, row in gates.items() if row["status"] == "checked"}:
                raise ValueError(f"{name} ledger review requires checked source and artifact gates")
            FOUNDATION["attach_private_claim_ledger"](
                assurance, private_claim_ledger_record, private_claim_ledger_pin, profile, digest, op, target)
        unmet_gates = [g["name"] for g in report["gates"] if g["status"] != "checked"
                       and (policy == "strict-v1" or g["name"] in SOURCE)]
        # Keep these scoped statements separate from all gate discharges.
        channels = [{"channel": channel, "scope": scope, "evidence": supplement[channel]}
                    for channel, (operation, _, scope) in CHANNELS.items() if operation == name]
        records.append({"operation": name, "supportingChannels": channels,
                        "gates": report["gates"], "unmetGates": unmet_gates,
                        "assuranceRoles": assurance,
                        "proofs": [role["proofDeclaration"] for role in report["roles"]],
                        "evidence": report, "recordSha256": pin})
    findings = FOUNDATION["strict_findings"]({"profileSha256": digest, "operations": records}) \
        if policy == "strict-v1" else []
    for record in records:
        record["unmet"] = ([item["requirement"] for item in findings
                            if item["operation"] == record["operation"]]
                           if policy == "strict-v1" else record["unmetGates"])
    return {"policy": policy, "profile": profile["name"], "target": target,
            "profileSha256": digest, "records": records, "findings": findings,
            "supplement": {"recordSha256": SUPPLEMENT["REPORT"], "modelSha256": SUPPLEMENT["MODEL"],
                           "proofExportSha256": SUPPLEMENT["PROOFS"]},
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
        lines.append("Foundation assurance roles")
        for row in record["assuranceRoles"]:
            lines.append(f"- `{row['role']}` {row['status']}")
            if "repairAction" in row:
                lines.append(f"  Repair: {row['repairAction']}")
            for item in row.get("supplementaryEvidence", []):
                lines.extend([f"  Supporting theorem `{item['proofDeclaration']}`",
                              "", "  ```lean", f"  {item['proposition']}", "  ```", "",
                              (f"  Aggregate artifact audit axioms {', '.join(item['artifactAuditAxioms'])}. "
                               f"Ledger review SHA-256 `{item['recordSha256']}`."
                               if "artifactAuditAxioms" in item else f"  Axioms {', '.join(item['kernelAxioms'])}.")])
                if item.get("kind") == "retained-source-syntax":
                    lines.append(f"  Source syntax review SHA-256 `{item['recordSha256']}`.")
                if item.get("kind") == "retained-source-execution":
                    lines.append(f"  Source execution review SHA-256 `{item['recordSha256']}`.")
                for premise in item.get("premises", []):
                    lines.append(f"  Premise `{premise['origin']}` (`{premise['recordPointer']}`). "
                                 f"{premise['description']}")
                lines.extend([f"  Scope {item['executionScope']}.", f"  {item['unmetCriterion']}"])
        lines.extend(["", "Supporting propositions outside the gate decisions", ""])
        for field, sha in result["supplement"].items():
            lines.append(f"- {field} `{sha}`")
        for group in record["supportingChannels"]:
            lines.extend(["", f"### `{group['channel']}`", "", group["scope"] + "."])
            for theorem in group["evidence"]:
                lines.extend(["", f"Supporting theorem `{theorem['declaration']}`", "",
                              "```lean", theorem["proposition"], "```", "",
                              f"Axioms {', '.join(theorem['axioms']) or 'none'}."])
        lines.append("")
        if record["unmetGates"]:
            lines.append("Unmet operation gates")
            lines.extend(f"- `{gate}`" for gate in record["unmetGates"])
        if record["unmet"] and result["policy"] == "strict-v1":
            lines.append("Unmet Foundation requirements")
            lines.extend(f"- `{gap}`" for gap in record["unmet"])
        if not record["unmet"] and not record["unmetGates"]:
            lines.append("The selected checks passed. Release approval is separate.")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--policy", required=True, choices=("source-v1", "strict-v1"))
    parser.add_argument("--record", required=True, action="append", metavar="OPERATION=DIR")
    parser.add_argument("--format", choices=("json", "markdown"), default="json")
    parser.add_argument("--bounded-completeness-record", type=Path)
    parser.add_argument("--bounded-completeness-sha256",
                        help="independently reviewed digest of the optional completeness record")
    parser.add_argument("--private-claim-ledger-record", type=Path)
    parser.add_argument("--private-claim-ledger-sha256",
                        help="independently reviewed digest of the optional PrivateClaim ledger record")
    args = parser.parse_args()
    try:
        result = review(args.record, args.policy, args.bounded_completeness_record,
                        args.bounded_completeness_sha256, args.private_claim_ledger_record,
                        args.private_claim_ledger_sha256)
    except (KeyError, TypeError, ValueError, OSError) as error:
        parser.error(str(error))
    print(markdown(result) if args.format == "markdown" else json.dumps(result, indent=2))
    for finding in result["findings"]:
        print(finding["diagnostic"], file=sys.stderr)
    # The operation check remains independently mandatory. Its repairs are
    # attached to the unmodified report in both renderings.
    missing = any(record["unmetGates"] for record in result["records"])
    if missing and not result["findings"]:
        for record in result["records"]:
            for gate in record["gates"]:
                if gate["name"] in record["unmetGates"]:
                    print(f"{record['operation']} {result['target']['name']} {args.policy} "
                          f"{gate['name']}: {gate['repairAction']}", file=sys.stderr)
    return int(missing or bool(result["findings"]))


if __name__ == "__main__":
    sys.exit(main())
