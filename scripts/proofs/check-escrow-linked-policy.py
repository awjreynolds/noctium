#!/usr/bin/env python3
"""Check the exact linked-vault candidate, theorem report, sources and emission."""

import argparse
import json
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REGISTRY = runpy.run_path(str(HERE / "report-eligibility-registry.py"))
ARTIFACT = REGISTRY["ARTIFACT"]
require, sha = ARTIFACT["require"], ARTIFACT["sha256"]
REPORT_PATH = ROOT / "docs/development/escrow-linked-evidence.json"
REPORT_PIN = runpy.run_path(str(HERE / "check-escrow-linked-evidence.py"))["REPORT"]
MANIFEST_PIN = "3771f796aa9188ad902971a0b37d12102c53bc7e66f648feebd9f8cacb380f37"
SCOPE_PIN = "0d7b745ea131a64a0478b2e32423419f4d43df16de66745cd4cc9b6f76ff85fa"
OPERATION, CHILD = "EscrowVault.release", "EligibilityRegistry.authorize"
EXAMPLES = {
    "Noctium.EligibilityEscrowLinkedFunctional.funded_witness",
    "Noctium.EligibilityEscrowLinkedFunctional.changed_child_control",
    "Noctium.EligibilityEscrowLinkedPrivacy.distinct_witnesses_same_observation",
    "Noctium.EligibilityEscrowCommittedComparison.changed_opening_separates_child_commitments",
    "Noctium.EligibilityEscrowCommittedComparison.changed_opening_separates_committed_reports",
}
SOURCE_FILES = {
    "examples/EligibilityEscrowComposition.lean",
    "proofs/EligibilityEscrowAuthenticated.lean",
    "proofs/EligibilityEscrowCommittedComparison.lean",
    "proofs/EligibilityEscrowLinkedFunctional.lean",
    "proofs/EligibilityEscrowLinkedPrivacy.lean",
    "proofs/EligibilityEscrowObserver.lean",
    "proofs/EligibilityEscrowPair.lean",
    "proofs/EligibilityEscrowPairHistory.lean",
    "proofs/EligibilityEscrowPayoutBridge.lean",
    "proofs/EligibilityRegistryIdentity.lean",
    "proofs/EligibilityRegistryImpact.lean",
    "proofs/EligibilityRegistryOperation.lean",
    "proofs/EscrowVaultIdentity.lean",
    "proofs/EscrowVaultSchedule.lean",
}
CANDIDATE_KEYS = {
    "schemaVersion", "status", "operation", "childOperation", "independentPolicyReviewVerified", "releaseApproved",
    "scope", "evidence", "sourceSha256", "artifactSha256", "targetProfileSha256",
}


def pinned_object(path: Path, pin: str, label: str) -> dict:
    require(re.fullmatch(r"[0-9a-f]{64}", pin) is not None, f"invalid_{label}_sha256")
    require(path.is_file() and not path.is_symlink(), f"invalid_{label}_file")
    raw = path.read_bytes()
    require(sha(raw) == pin, f"{label}_pin_mismatch")
    return ARTIFACT["strict_json"](raw, label)


def check(candidate: Path, candidate_pin: str, artifacts: Path, *, report_path: Path = REPORT_PATH) -> dict:
    policy = pinned_object(candidate, candidate_pin, "candidate")
    require(policy.keys() == CANDIDATE_KEYS and type(policy["schemaVersion"]) is int
            and policy["schemaVersion"] == 1, "invalid_candidate_schema")
    require((policy["status"], policy["operation"], policy["childOperation"]) == ("candidate", OPERATION, CHILD),
            "candidate_subject_mismatch")
    require(policy["independentPolicyReviewVerified"] is False and policy["releaseApproved"] is False,
            "candidate_approval_mismatch")
    require(sha(REGISTRY["GATE"]["stable_json"](policy["scope"]).encode()) == SCOPE_PIN, "candidate_scope_mismatch")

    report = pinned_object(report_path, REPORT_PIN, "linked_evidence")
    rows = report["evidence"]
    require(len(rows) == 17 and len({row["declaration"] for row in rows}) == 17, "linked_evidence_root_count")
    roots = [dict(channel=row["channel"], declaration=row["declaration"],
                  kind="example" if row["declaration"] in EXAMPLES else "universal") for row in rows]
    require(policy["evidence"] == {"reportSha256": REPORT_PIN, "roots": roots}, "candidate_evidence_mismatch")

    sources = policy["sourceSha256"]
    require(type(sources) is dict and sources.keys() == SOURCE_FILES, "candidate_source_inventory_mismatch")
    for name in sorted(sources):
        _, raw = ARTIFACT["safe_artifact"](ROOT, name, "reviewed_source")
        require(sha(raw) == sources[name], f"candidate_source_mismatch:{name}")

    bound, operations, _, related = REGISTRY["bind"](artifacts)
    require(operations == REGISTRY["OPERATIONS"], "candidate_emitted_entrypoint_mismatch")
    require(bound["manifest"]["sha256"] == MANIFEST_PIN, "candidate_manifest_mismatch")
    files = {row["file"]: row["sha256"] for row in (bound["manifest"], *bound["artifacts"])}
    files.update({OPERATION + suffix: related[OPERATION + suffix] for suffix in (".impact.json", ".zkir")})
    require({path.name for path in artifacts.iterdir()} == files.keys(), "candidate_artifact_inventory_mismatch")
    require(policy["artifactSha256"] == files, "candidate_artifact_mismatch")
    require(policy["targetProfileSha256"] == bound["targetProfile"]["sha256"], "candidate_target_mismatch")

    return {"status": "candidate-checked", "operation": OPERATION, "childOperation": CHILD,
            "candidateSha256": candidate_pin, "reportSha256": REPORT_PIN, "manifestSha256": MANIFEST_PIN,
            "theoremRoots": len(roots), "independentPolicyReviewVerified": False, "releaseApproved": False}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--candidate-sha256", required=True, help="expected digest from a separately trusted reference")
    parser.add_argument("--artifacts", type=Path, required=True)
    args = parser.parse_args()
    try:
        report = check(args.candidate, args.candidate_sha256, args.artifacts)
    except (OSError, ValueError, TypeError, KeyError) as error:
        parser.exit(1, f"{OPERATION}: {error}\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
