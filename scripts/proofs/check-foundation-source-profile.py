#!/usr/bin/env python3
"""Generate stable, offline assurance reports for the pinned Foundation source profile.

Produce each report with its existing source audit driver. Pass the report JSON
and the corresponding fresh compiler output directory to this gate. This profile
checks the source and proof export pins, the successful-only observer and the
complete manifest inventory against each operation's reviewed native digests.
It rejects additional constructors or operations outside this source profile.

The reports must come from check-private-claim-audit.py --report and
check-bounded-scalars-audit.py --trusted-model-export. This gate checks report
content and artifact binding. It does not authenticate report authorship or
establish native semantics, deployment identity, or independent review.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
PROFILE_PATH = ROOT / "profiles/foundation-source-v1.json"
ARTIFACT_CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-source-operation-artifacts.py"))
PRIVATE_CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-private-claim-audit.py"))
CURRENT_TARGET = PRIVATE_CHECKER["CURRENT_TARGET"]
BOUNDED_CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-bounded-scalars-audit.py"))
APPROVED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
EXPECTED_OPERATIONS = ["PrivateClaim.claim", "BoundedScalars.apply"]
# Both source audit drivers preserve this ordered list from ExportAudit.lean.
REMAINING_GATES = [
    "native preservation",
    "exact artifact certificate",
    "deployed identity",
    "reviewed privacy/native observation correspondence",
]
BOUNDED_REJECTIONS = {
    "missingRequestedPrivacyProof": "unknown_proof: privacy",
    "substitutedProofRole": "wrong_obligation: functional",
}
# Pin the admitted observer, exclusions, open requirements and both operation identities.
PROFILE_SHA256 = "14cb00ad52efed0fcfa531324c9319999944a7fe33e65cc2ea069cbf926374a9"
ASSURANCE_ROLE_NAMES = [
    "source-policy", "elaboration", "native-soundness", "native-completeness",
    "privacy", "abi-witness", "artifact-bytes", "deployed-identity",
]
# Fresh source replays matched the reviewed Foundation reports from the
# evaluator pin update. These identities cover only the two source roles.
PROOF_EXPORT_PINS = {
    "PrivateClaim.claim": "8662fa2bc9ce279db5d7d2dad5e5deaf90c54d90e63073d89caeb21f56b5ccc9",
    "BoundedScalars.apply": "3ce0f9df162c81358e2d0ae7ad629c701b4616796ddd08a575806831531cd1b7",
}
SOURCE_PINS = {
    "PrivateClaim.claim": {
        "examples/PrivateClaim.lean": "4dce149a260071015fea1e9fd00cba3c167ef465b90f0eea585ee43105dd39d2",
        "proofs/PrivateClaim.lean": "84a9d4bf8db89481a6eaae9610badd8df0d111c5821634972c593bc87596e337",
        "proofs/PrivateClaimVerification.lean": "1b85f743ecc93a47dbca727006b49a5ad46767d3162c2783eb857fb19a1eacc8",
    },
    "BoundedScalars.apply": {
        "examples/BoundedScalars.lean": "5777e0bfef7818517c9f83e1c65212460066b05a9adac49335118026645d6e27",
        "proofs/BoundedScalarsVerification.lean": "e6b27ea65ce134c5da42f553dffa05365f6ea87526cfa3cd7edbb68be6d76054",
    },
}
# PrivateClaim's native pair matches private-claim-model-review-1771.md.
# BoundedScalars native identities remain from its historical fixture; its
# source model and proof exports use the current pins above.
ARTIFACT_PINS = {
    "PrivateClaim.claim": {
        "noctium.json": "233214ae04c6d6096f76e83cdde0bb8082ee6f1d8f4a562e9b9777c77bb23ec7",
        "PrivateClaim.claim.impact.json": "5a6bef6b852869ba7e8ea63f7c73eccaf7daefe1208baa08742a9439d1869a0b",
        "PrivateClaim.claim.zkir": "5eff684bae68dafcd4cee2037e1368c39e84e1f7af3d40188d4bb14226b59eb2",
    },
    "BoundedScalars.apply": {
        "noctium.json": "a2c25877f5fb681c5984fc4cd8067129e7696acee0837fc792ad8a366a17c8c6",
        "BoundedScalars.apply.impact.json": "dfd99dc9af831a8dc7bbf1bd3d5a9298b590e625684c3db9551c973fb979f410",
        "BoundedScalars.apply.zkir": "8aeb08d81940acc480c24f1fc0bb7a091217b4f4c93fdcf15852016a8005093f",
    },
}


def fail(operation: str, reason: str) -> ValueError:
    if any(term in reason for term in ("artifact", "native", "registry", "inventory", "constructor")):
        repair = ("Re-emit the selected source with --emit ledger and the pinned "
                  f"ZKIR {CURRENT_TARGET.zkir} target.")
    else:
        repair = "Replay both registered source proofs against the reviewed policy and model."
    return ValueError(f"{operation}: foundation-source-v1: {reason}. {repair}")


def strict_object(path: Path, label: str) -> tuple[dict[str, Any], bytes]:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"{label}_file_missing_or_symlinked")
    contents = path.read_bytes()
    return ARTIFACT_CHECKER["strict_json"](contents, label), contents


def stable_json(value: Any) -> str:
    return json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(",", ":"))


def profile_data() -> tuple[dict[str, Any], bytes, dict[str, Any]]:
    profile, profile_bytes = strict_object(PROFILE_PATH, "foundation_profile")
    if type(profile.get("schemaVersion")) is not int or profile.get("schemaVersion") != 2:
        raise ValueError("unsupported_foundation_profile_schema")
    if profile.get("name") != "foundation-source-v1":
        raise ValueError("foundation_profile_name_mismatch")
    operations = profile.get("operations")
    operation_names = [item.get("operation") if isinstance(item, dict) else None
                       for item in operations] if isinstance(operations, list) else []
    if (not operation_names or any(not isinstance(name, str) or not name for name in operation_names)
            or len(operation_names) != len(set(operation_names))):
        raise ValueError("foundation_profile_operation_set_mismatch")
    if set(operation_names) != set(EXPECTED_OPERATIONS):
        raise ValueError("foundation_profile_operation_set_mismatch")
    private = next(item for item in operations if item["operation"] == "PrivateClaim.claim")
    bounded = next(item for item in operations if item["operation"] == "BoundedScalars.apply")
    if private.get("sourceFile") != "examples/PrivateClaim.lean":
        raise ValueError("foundation_profile_private_claim_source_file_mismatch")
    replay = bounded.get("replay")
    if (bounded.get("sourceFile"), replay.get("proofModuleSource") if isinstance(replay, dict) else None,
            replay.get("proofModule") if isinstance(replay, dict) else None,
            replay.get("policy") if isinstance(replay, dict) else None,
            replay.get("functionalObligation") if isinstance(replay, dict) else None,
            replay.get("privacyObligation") if isinstance(replay, dict) else None,
            replay.get("allowedAxioms") if isinstance(replay, dict) else None) != (
            "examples/BoundedScalars.lean", "proofs/BoundedScalarsVerification.lean",
            "proofs.BoundedScalarsVerification", bounded.get("policy"),
            "Noctium.Verification.FunctionalObligation", "Noctium.Verification.PrivacyObligation",
            APPROVED_AXIOMS):
        raise ValueError("foundation_profile_bounded_scalars_replay_config_mismatch")
    if (private.get("contract"), private.get("entrypoint"), private.get("policy"),
            private.get("functionalProof"), private.get("privacyProof"),
            private.get("modelPinPath")) != (
            PRIVATE_CHECKER["OPERATION"].split(".", 1)[0],
            PRIVATE_CHECKER["OPERATION"].split(".", 1)[1],
            PRIVATE_CHECKER["NS"] + ".policy",
            PRIVATE_CHECKER["NS"] + ".functional",
            PRIVATE_CHECKER["NS"] + ".privacy",
            PRIVATE_CHECKER["MODEL_PIN"].relative_to(ROOT).as_posix()):
        raise ValueError("foundation_profile_private_claim_identity_mismatch")
    if (private.get("circuit") != "claimRelation"
            or (ROOT / PRIVATE_CHECKER["TARGET"]).relative_to(ROOT).as_posix()
            != profile.get("targetProfile", {}).get("path")):
        raise ValueError("foundation_profile_private_claim_source_mismatch")
    if (bounded.get("contract"), bounded.get("entrypoint"), bounded.get("policy"),
            bounded.get("functionalProof"), bounded.get("privacyProof"),
            bounded.get("modelPinSha256")) != (
            BOUNDED_CHECKER["OPERATION"].split(".", 1)[0],
            BOUNDED_CHECKER["OPERATION"].split(".", 1)[1],
            BOUNDED_CHECKER["POLICY"],
            BOUNDED_CHECKER["FUNCTIONAL_PROOF"],
            BOUNDED_CHECKER["PRIVACY_PROOF"],
            BOUNDED_CHECKER["TRUSTED_MODEL_SHA256"]):
        raise ValueError("foundation_profile_bounded_scalars_identity_mismatch")
    if (bounded.get("circuit") != "boundedRelation"
            or Path(BOUNDED_CHECKER["TARGET_PROFILE"]).as_posix()
            != profile.get("targetProfile", {}).get("path")):
        raise ValueError("foundation_profile_bounded_scalars_source_mismatch")

    target = profile.get("targetProfile")
    if not isinstance(target, dict):
        raise ValueError("foundation_profile_target_missing")
    target_path = ROOT / target.get("path", "")
    target_data, target_bytes = strict_object(target_path, "target_profile")
    if not CURRENT_TARGET.names_profile(target_data):
        raise ValueError("foundation_profile_target_not_in_release_list")
    target_sha256 = hashlib.sha256(target_bytes).hexdigest()
    expected_target = {
        "name": target_data.get("name"),
        "ledger": target_data.get("ledger"),
        "zkir": target_data.get("zkir"),
        "sha256": target_sha256,
    }
    if (target.get("sha256") != PRIVATE_CHECKER["TARGET_PROFILE_SHA256"]
            or target.get("sha256") != BOUNDED_CHECKER["TARGET_PROFILE_SHA256"]
            or target.get("sha256") != target_sha256
            or any(target.get(key) != value for key, value in expected_target.items() if key != "sha256")):
        raise ValueError("foundation_profile_target_pin_mismatch")
    assurance_roles = profile.get("assuranceRoles")
    if (not isinstance(assurance_roles, list)
            or [item.get("name") if isinstance(item, dict) else None for item in assurance_roles]
            != ASSURANCE_ROLE_NAMES
            or any(not isinstance(item.get("criterion"), str) or not item["criterion"].strip()
                   or not isinstance(item.get("repairAction"), str) or not item["repairAction"].strip()
                   for item in assurance_roles)):
        raise ValueError("foundation_profile_assurance_role_set_mismatch")
    admitted_fragment = profile.get("admittedFragment")
    if (not isinstance(admitted_fragment, dict)
            or not all(isinstance(admitted_fragment.get(key), str)
                       and admitted_fragment[key].strip()
                       for key in ("entrypointScope", "functional", "privacy"))
            or admitted_fragment.get("excluded") != [
                "elaboration preservation", "native soundness", "native completeness",
                "ABI and witness conformance", "deployed identity"]):
        raise ValueError("foundation_profile_admitted_fragment_mismatch")
    if hashlib.sha256(profile_bytes).hexdigest() != PROFILE_SHA256:
        raise ValueError("foundation_profile_pin_mismatch")
    return profile, profile_bytes, expected_target


def model_pin(operation: dict[str, Any]) -> str:
    name = operation["operation"]
    if name == "PrivateClaim.claim":
        pin_path = ROOT / operation["modelPinPath"]
        if pin_path.is_symlink() or not pin_path.is_file():
            raise fail(name, "fixture_model_pin_file_missing_or_symlinked")
        try:
            pin = pin_path.read_text(encoding="ascii").strip()
        except (OSError, UnicodeDecodeError) as error:
            raise fail(name, "fixture_model_pin_unreadable") from error
    else:
        pin = operation.get("modelPinSha256")
        if pin != BOUNDED_CHECKER["TRUSTED_MODEL_SHA256"]:
            raise fail(name, "profile_model_pin_differs_from_source_report_driver")
    if not isinstance(pin, str) or re.fullmatch(r"[0-9a-f]{64}", pin) is None:
        raise fail(name, "invalid_fixture_model_pin")
    return pin


def expected_roles(operation: dict[str, Any]) -> list[dict[str, str]]:
    policy = operation["policy"]
    return [
        {"role": "functional", "obligation": "Noctium.Verification.FunctionalObligation",
         "proof": operation["functionalProof"], "policy": policy},
        {"role": "privacy", "obligation": "Noctium.Verification.PrivacyObligation",
         "proof": operation["privacyProof"], "policy": policy},
    ]


def validate_role_records(operation: str, report: dict[str, Any],
                          expected: list[dict[str, str]]) -> list[dict[str, Any]]:
    records = report.get("roleRecords")
    if not isinstance(records, list) or len(records) != 2:
        raise fail(operation, "required_role_records_missing_or_duplicated")
    all_axioms: set[str] = set()
    normalized = []
    for record, identity in zip(records, expected, strict=True):
        role = identity["role"]
        if not isinstance(record, dict):
            raise fail(operation, f"{role}_role_record_malformed")
        fields = {
            "role": role,
            "obligationDeclaration": identity["obligation"],
            "policyDeclaration": identity["policy"],
            "proofDeclaration": identity["proof"],
            "proposition": f"{identity['obligation']} {identity['policy']}",
        }
        if (type(record.get("schemaVersion")) is not int or record.get("schemaVersion") != 1
                or any(record.get(key) != value for key, value in fields.items())):
            raise fail(operation, f"{role}_role_identity_mismatch")
        normalized_proposition = record.get("policyNormalizedProposition")
        if (not isinstance(normalized_proposition, str)
                or " ".join(normalized_proposition.split()) != PRIVATE_CHECKER["normalized_statement"](role, identity["policy"])):
            raise fail(operation, f"{role}_normalized_policy_mismatch")
        axioms = record.get("axioms")
        # All four reviewed roles use exactly these dependencies. A subset
        # would silently erase provenance, even with a matching aggregate.
        if axioms != APPROVED_AXIOMS:
            raise fail(operation, f"{role}_axiom_provenance_mismatch")
        all_axioms.update(axioms)
        normalized.append({"schemaVersion": 1, **fields, "axioms": axioms})

    aggregate = report.get("axioms")
    expected_aggregate = [item for item in APPROVED_AXIOMS if item in all_axioms]
    if aggregate != expected_aggregate:
        raise fail(operation, "aggregate_axiom_provenance_mismatch")
    return normalized


def validate_registration(operation: dict[str, Any], report: dict[str, Any]) -> None:
    name = operation["operation"]
    if report.get("selectedOperations") != [name]:
        raise fail(name, "selected_operation_mismatch")
    operations = [(operation["contract"], 0, operation["entrypoint"])]
    try:
        PRIVATE_CHECKER["validate_selected_registration"](operation, operations, report.get("sourceProofCoverage"))
    except ValueError as error:
        raise fail(name, str(error)) from error


def selected_registry(operation: dict[str, Any], artifacts: Path) -> dict[str, Any]:
    """Decode the complete manifest inventory before joining any submitted roles.

    The pinned fixture for each operation emits one ledger entry and no
    constructor. An additional alias or generated entry still needs its own
    profile row, even when it calls the already covered circuit.
    """
    manifest, contents = strict_object(artifacts / "noctium.json", "registry_manifest")
    entry = PRIVATE_CHECKER["selected_ledger_entry"](operation, manifest)
    return {"kind": "entrypoint", "index": 0, "contract": operation["contract"],
            "entrypoint": entry["name"], "circuit": entry["circuit"],
            "manifestSha256": hashlib.sha256(contents).hexdigest()}


def source_files(name: str) -> dict[str, str]:
    for path, digest in SOURCE_PINS[name].items():
        _, source = ARTIFACT_CHECKER["safe_artifact"](ROOT, path, "foundation_source")
        if hashlib.sha256(source).hexdigest() != digest:
            raise fail(name, f"reviewed_source_mismatch:{path}")
    return SOURCE_PINS[name].copy()


def assumptions(operation: dict[str, Any], roles: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Point each trust or domain premise at its declarations in this operation's model."""
    policy = operation["policy"]
    namespace = policy.removesuffix(".policy")
    private = operation["operation"] == "PrivateClaim.claim"
    records = [
        {"kind": "kernel-axiom", "origin": axiom, "status": "trusted",
         "usedBy": [role["proofDeclaration"] for role in roles if axiom in role["axioms"]]}
        for axiom in APPROVED_AXIOMS
    ]
    both = [operation["functionalProof"], operation["privacyProof"]]
    for declaration, description, proofs in [
        ("initial", "Canonical configured claim state with an empty spent map." if private else
         "The initial total is zero.", [operation["functionalProof"]]),
        ("invariant", "Canonical configured claim state with unique spent keys and every spent flag set to true." if private else
         "The total cell is canonical and at most 510.", both),
        ("precondition", "Canonical claim inputs and the native field modulus." if private else
         "The fixed evaluation context, expected at most 510 and operands at most 255.", both),
        ("enabled", "Progress requires a matching hash trace, configured inputs and an unused key."
         if private else "Progress requires zero total and expected equal to the sum.",
         [operation["functionalProof"]]),
    ]:
        records.append({"kind": "source-domain", "origin": f"{namespace}.{declaration}",
                        "status": "premise", "description": description, "usedBy": proofs})
    records.append({"kind": "observer", "origin": policy + ".privacy", "status": "scoped",
                    "description": "Only successful source outcomes under the pinned precondition.",
                    "usedBy": [operation["privacyProof"]]})
    return [{"schemaVersion": 1, **record} for record in records]


def validate_report(operation: dict[str, Any], report: dict[str, Any], report_bytes: bytes,
                    artifacts: Path, target: dict[str, Any], profile: dict[str, Any],
                    profile_digest: str) -> dict[str, Any]:
    name = operation["operation"]
    if report.get("operation") != name:
        raise fail(name, "crossed_source_operation")
    pin = model_pin(operation)
    if report.get("trustedModelSha256") != pin:
        raise fail(name, "fixture_model_pin_mismatch")
    if (report.get("policy") != operation["policy"]
            or report.get("functionalProof") != operation["functionalProof"]
            or report.get("privacyProof") != operation["privacyProof"]):
        raise fail(name, "source_report_proof_identity_mismatch")
    report_target = report.get("targetProfile")
    if not isinstance(report_target, dict) or report_target.get("name") != target["name"]:
        raise fail(name, "target_profile_name_mismatch")
    for key in ("ledger", "zkir", "sha256"):
        if report_target.get(key) != target[key]:
            raise fail(name, "target_profile_mismatch")
    if name == "BoundedScalars.apply" and report_target.get("path") != profile["targetProfile"]["path"]:
        raise fail(name, "target_profile_path_mismatch")
    if report.get("remainingGates") != REMAINING_GATES:
        raise fail(name, "source_remaining_gates_mismatch")
    if report.get("constructorCoveredByTheorem") is not False:
        raise fail(name, "constructor_coverage_claim")

    if name == "PrivateClaim.claim":
        if type(report.get("schemaVersion")) is not int or report["schemaVersion"] != 1:
            raise fail(name, "private_claim_report_schema_mismatch")
        if (report.get("status") != "source-functional-and-scoped-privacy-checked"
                or report.get("sourceFunctionalChecked") is not True
                or report.get("sourcePrivacyChecked") is not True):
            raise fail(name, "source_proof_report_incomplete")
        observation = report.get("specification")
        if not isinstance(observation, dict):
            raise fail(name, "privacy_observation_missing")
    else:
        if (report.get("status") != "passed" or report.get("scope") != name
                or report.get("operationSubjectCheckedByKernel") is not True):
            raise fail(name, "source_proof_report_incomplete")
        if report.get("externalModelRoots") != BOUNDED_CHECKER["MODEL_ROOTS"]:
            raise fail(name, "bounded_scalars_model_roots_mismatch")
        if report.get("reviewedModelRevision") != BOUNDED_CHECKER["REVIEWED_MODEL_REVISION"]:
            raise fail(name, "bounded_scalars_model_revision_mismatch")
        if report.get("byteStableAuditReport") is not True:
            raise fail(name, "bounded_scalars_unstable_audit_report")
        if report.get("rejections") != BOUNDED_REJECTIONS:
            raise fail(name, "bounded_scalars_rejections_mismatch")
        observation = report.get("privacyObservation")
        if not isinstance(observation, dict):
            raise fail(name, "privacy_observation_missing")

    validate_registration(operation, report)
    for key, expected in profile["privacyObservation"].items():
        if observation.get(key) != expected:
            raise fail(name, f"privacy_observation_mismatch:{key}")
    if (report.get("compiledContractVerified") is not False
            or report.get("specificationReviewVerified") is not False
            or report.get("sourceAuthorizationCorrespondenceProved") is not False):
        raise fail(name, "source_report_overstates_qualification")
    if name == "PrivateClaim.claim" and report.get("externalModelPinChecked") is not True:
        raise fail(name, "private_claim_external_model_pin_not_checked")

    expected = expected_roles(operation)
    role_records = validate_role_records(name, report, expected)
    proof_digest = report.get("proofExportSha256")
    if not isinstance(proof_digest, str) or not re.fullmatch("[0-9a-f]{64}", proof_digest):
        raise fail(name, "invalid_proof_export_digest")
    if proof_digest != PROOF_EXPORT_PINS[name]:
        raise fail(name, "unreviewed_proof_export")
    actual_artifacts = report.get("operationArtifacts")
    try:
        registry = selected_registry(operation, artifacts)
        checked_artifacts = ARTIFACT_CHECKER["bind_operation"](
            artifacts, ROOT / profile["targetProfile"]["path"], profile["targetProfile"]["sha256"],
            operation["contract"], operation["entrypoint"],
        )
    except (OSError, ValueError) as error:
        raise fail(name, f"operation_artifact_check_failed:{error}") from error
    if stable_json(actual_artifacts) != stable_json(checked_artifacts):
        raise fail(name, "reported_operation_artifact_identity_mismatch")
    if checked_artifacts["manifest"]["sha256"] != registry["manifestSha256"]:
        raise fail(name, "manifest_changed_during_binding")
    identities = [checked_artifacts["manifest"], *checked_artifacts["artifacts"]]
    if {item["file"]: item["sha256"] for item in identities} != ARTIFACT_PINS[name]:
        raise fail(name, "unreviewed_native_identity")

    source_file_pins = source_files(name)
    proof_roles = role_records
    role_by_name = {role["role"]: role for role in proof_roles}
    discharges = {
        "artifact-bytes": {
            "kind": "pinned-operation-artifacts",
            "registry": registry,
            "operationArtifacts": checked_artifacts,
            "nativeIdentitySha256": ARTIFACT_PINS[name],
            "targetProfile": profile["targetProfile"],
        }
    }
    for role, proof in (("source-policy", "functional"), ("privacy", "privacy")):
        identity = role_by_name[proof]
        discharges[role] = {
            "kind": "lean-source-proof-role",
            "proofDeclaration": identity["proofDeclaration"],
            "proposition": identity["proposition"],
            "sourceSha256": source_file_pins,
            "modelSha256": pin,
            "proofExportSha256": proof_digest,
            "kernelAxioms": identity["axioms"],
        }
    discharges["privacy"].update(
        observer={key: observation[key] for key in profile["privacyObservation"]},
        admittedScope=profile["admittedFragment"]["privacy"],
    )

    return {
        "operation": name,
        "reportKind": operation["reportKind"],
        "registry": registry,
        "statementIdentity": {
            "subject": operation["policy"] + ".subject",
            "policy": operation["policy"],
            "functionalProposition": role_by_name["functional"]["proposition"],
            "privacyProposition": role_by_name["privacy"]["proposition"],
            "sourceSha256": source_file_pins,
            "modelSha256": pin,
            "proofExportSha256": proof_digest,
            "profile": profile["name"],
            "profileSha256": profile_digest,
        },
        "admittedFragment": profile["admittedFragment"],
        "dependencies": [
            {"proofDeclaration": role["proofDeclaration"],
             "proposition": role["proposition"],
             "kernelAxioms": role["axioms"],
             "sourceSha256": source_file_pins,
             "modelSha256": pin,
             "proofExportSha256": proof_digest}
            for role in proof_roles
        ],
        "sourceFiles": source_file_pins,
        "proofExportSha256": proof_digest,
        "assumptions": assumptions(operation, role_records),
        "sourceReportSha256": hashlib.sha256(report_bytes).hexdigest(),
        "modelSha256": pin,
        "proofRoles": role_records,
        "assuranceRoles": assurance_rows(profile, profile_digest, name, discharges),
        "privacyObservation": {key: observation[key] for key in profile["privacyObservation"]},
        "operationArtifacts": checked_artifacts,
        "compiledContractVerified": False,
        "specificationReviewVerified": False,
    }


def run_profile(reports: dict[str, Path], artifact_dirs: dict[str, Path],
                completeness_output: Path | None = None,
                private_claim_ledger_record: Path | None = None,
                private_claim_ledger_sha256: str | None = None) -> dict[str, Any]:
    profile, profile_bytes, target = profile_data()
    operation_names = [item["operation"] for item in profile["operations"]]
    for label, paths in (("reports", reports), ("artifact_dirs", artifact_dirs)):
        if set(paths) != set(operation_names):
            raise ValueError(f"foundation-source-v1: {label}_scope_mismatch:{sorted(paths)}")
    operations = []
    for operation in profile["operations"]:
        name = operation["operation"]
        report, report_bytes = strict_object(reports[name], f"{name}_source_report")
        operations.append(validate_report(operation, report, report_bytes,
                                          artifact_dirs[name], target, profile,
                                          hashlib.sha256(profile_bytes).hexdigest()))
    if completeness_output is not None:
        completeness = runpy.run_path(str(Path(__file__).with_name("foundation-bounded-completeness.py")))
        name = completeness["OPERATION"]
        operation = next(row for row in operations if row["operation"] == name)
        identity = completeness["provenance"](
            hashlib.sha256(profile_bytes).hexdigest(), target, operation["modelSha256"],
            operation["proofExportSha256"], operation["sourceFiles"], ARTIFACT_PINS[name])
        record = completeness["replay"](identity, artifact_dirs[name])
        completeness["attach"](operation["assuranceRoles"], record)
        with completeness_output.open("xb") as handle:
            handle.write(completeness["encode"](record))
    if private_claim_ledger_record is not None or private_claim_ledger_sha256 is not None:
        name = "PrivateClaim.claim"
        operation = next(item for item in profile["operations"] if item["operation"] == name)
        source = next(item for item in operations if item["operation"] == name)
        attach_private_claim_ledger(source["assuranceRoles"], private_claim_ledger_record,
                                    private_claim_ledger_sha256, profile, hashlib.sha256(profile_bytes).hexdigest(),
                                    operation, target, source["sourceReportSha256"])
    requirements = [
        {"operation": operation["operation"], "name": requirement["name"], "status": "open",
         "requiredEvidence": requirement["requiredEvidence"],
         "origin": f"profiles/foundation-source-v1.json#/openRequirements/{index}"}
        for operation in profile["operations"]
        for index, requirement in enumerate(profile["openRequirements"])
    ]
    return {
        "schemaVersion": 1,
        "profile": profile["name"],
        "profileSha256": hashlib.sha256(profile_bytes).hexdigest(),
        "status": "source-evidence-checked",
        "targetProfile": target,
        "scope": {
            "operations": operation_names,
            "evidence": "Pinned Lean functional and successful-only privacy roles plus exact emitted operation artifacts.",
            "excluded": profile["excludedScope"],
        },
        "operations": operations,
        "openRequirements": requirements,
    }


def attach_private_claim_ledger(rows, path, pin, profile, profile_sha, operation, target, source_report_sha=None):
    attachment = runpy.run_path(str(Path(__file__).with_name("foundation-private-claim-ledger.py")))
    name = operation["operation"]
    attachment["attach"](rows, path=path, pin=pin, profile=profile, profile_sha=profile_sha,
                         operation=operation, target=target, model_sha=model_pin(operation),
                         proof_sha=PROOF_EXPORT_PINS[name], source_files=SOURCE_PINS[name],
                         artifacts=ARTIFACT_PINS[name], axioms=APPROVED_AXIOMS,
                         source_report_sha=source_report_sha)


def render_text(evidence: dict[str, Any]) -> str:
    target = evidence["targetProfile"]
    lines = [f"{evidence['profile']}: {evidence['status']}",
             f"Profile SHA-256: {evidence['profileSha256']}",
             f"Target: {target['name']} (Ledger {target['ledger']}, ZKIR {target['zkir']})",
             "Scope: source proof roles and exact emitted operation artifacts.",
             "Excluded: " + ", ".join(evidence["scope"]["excluded"])]
    for operation in evidence["operations"]:
        registry = operation["registry"]
        lines.extend(["", operation["operation"],
                      f"  Entrypoint {registry['index']} uses {registry['circuit']}",
                      f"  Source report SHA-256: {operation['sourceReportSha256']}",
                      f"  Fixture model SHA-256: {operation['modelSha256']}",
                      f"  Proof export SHA-256: {operation['proofExportSha256']}",
                      f"  Manifest SHA-256: {operation['registry']['manifestSha256']}"])
        for path, digest in sorted(operation["sourceFiles"].items()):
            lines.append(f"  Source: {path} (SHA-256 {digest})")
        for role in operation["proofRoles"]:
            lines.append(f"  {role['role']}: {role['proofDeclaration']} proves {role['proposition']}")
            lines.append(f"    Axioms: {', '.join(role['axioms']) or 'none'}")
        for role in operation["assuranceRoles"]:
            lines.append(f"  Release role {role['role']}: {role['status']} ({role['criterion']})")
            if "repairAction" in role:
                lines.append(f"    Repair: {role['repairAction']}")
            for item in role.get("supplementaryEvidence", []):
                lines.append(f"    Supporting theorem {item['proofDeclaration']} proves {item['proposition']}")
                if "artifactAuditAxioms" in item:
                    lines.append(f"    Aggregate artifact audit axioms {', '.join(item['artifactAuditAxioms'])}")
                    lines.append(f"    Ledger review SHA-256 {item['recordSha256']}")
                else:
                    lines.append(f"    Axioms: {', '.join(item['kernelAxioms'])}")
                for premise in item.get("premises", []):
                    lines.append(f"    Premise {premise['origin']} ({premise['recordPointer']}). "
                                 f"{premise['description']}")
                lines.append(f"    Scope: {item['executionScope']}")
                lines.append(f"    Open criterion: {item['unmetCriterion']}")
        for assumption in operation["assumptions"]:
            proofs = ", ".join(assumption["usedBy"])
            lines.append(f"  {assumption['kind']} [{assumption['status']}]: {assumption['origin']} "
                         f"used by {proofs}")
            if "description" in assumption:
                lines.append(f"    {assumption['description']}")
        observer = operation["privacyObservation"]
        lines.append(f"  Privacy scope: {observer['privacyScope']}, release policy {observer['releasePolicy']}")
        lines.append(f"  Public observer: {observer['publicObserver']}")
        lines.append(f"  Public equivalence: {observer['publicEquivalence']}")
        lines.append(f"  Privacy domain: {observer['privacyDomain']}")
        for artifact in operation["operationArtifacts"]["artifacts"]:
            lines.append(f"  {artifact['role']}: {artifact['file']} ({artifact['bytes']} bytes, SHA-256 {artifact['sha256']})")
    lines.extend(["", f"Open requirements: {len(evidence['openRequirements'])}"])
    for requirement in evidence["openRequirements"]:
        lines.append(f"  {requirement['operation']} [{requirement['name']}]: {requirement['requiredEvidence']}")
        lines.append(f"    Profile requirement: {requirement['origin']}")
    lines.append("Native execution, deployment, and independent review require separate evidence.")
    return "\n".join(lines) + "\n"


def render_json(evidence: dict[str, Any]) -> str:
    return json.dumps(evidence, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def operation_paths(values: list[str], label: str) -> dict[str, Path]:
    paths: dict[str, Path] = {}
    for value in values:
        operation, separator, path = value.partition("=")
        if not separator or not operation or not path:
            raise ValueError(f"{label}_argument_must_be_OPERATION_EQUALS_PATH")
        if operation in paths:
            raise ValueError(f"{label}_duplicate_operation:{operation}")
        paths[operation] = Path(path)
    return paths


ELABORATION_PINS = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("elaboration")
ELABORATION = {
    "PrivateClaim.claim": {
        "report": ROOT / "docs/development/private-claim-elaboration.json",
        "reportPin": ELABORATION_PINS["private-claim-elaboration"],
        "source": "proofs/PrivateClaimElaboration.lean",
        "sourcePin": "b0da71745cb4ef081382a8ba04723dfe78c53b3ce50bc4cce99aca8693c75cc5",
        "scope": "Canonical inputs and stored root and campaign below the field modulus",
    },
    "BoundedScalars.apply": {
        "report": ROOT / "docs/development/bounded-scalars-elaboration.json",
        "reportPin": ELABORATION_PINS["bounded-scalars-elaboration"],
        "source": "proofs/BoundedScalarsElaboration.lean",
        "sourcePin": "28f048318149298d92737877c7cb973ef36cc6b141b295ab6dfa9afe4ac35b8b",
        "scope": "Typed declaration and bounded evaluator after parsing",
    },
}


def elaboration_support(operation, profile_digest, expected_model):
    """Read the operation's pinned kernel result without widening the admitted fragment."""
    spec = ELABORATION[operation]
    record, raw = strict_object(spec["report"], "foundation_elaboration")
    _, proof = ARTIFACT_CHECKER["safe_artifact"](ROOT, spec["source"], "foundation_elaboration")
    if (hashlib.sha256(raw).hexdigest() != spec["reportPin"]
            or hashlib.sha256(proof).hexdigest() != spec["sourcePin"]
            or record["operation"] != operation
            or record["sourceModelSha256"] != expected_model):
        raise fail(operation, "elaboration_identity_mismatch")
    return [{
        "proofDeclaration": root,
        "proposition": record["theorems"][root]["proposition"],
        "kernelAxioms": record["theorems"][root]["axioms"],
        "recordSha256": spec["reportPin"],
        "proofExportSha256": record["proofExportSha256"],
        "modelSha256": record["sourceModelSha256"],
        "sourceSha256": {**SOURCE_PINS[operation], spec["source"]: spec["sourcePin"]},
        "profileSha256": profile_digest, "operation": operation,
        "executionScope": spec["scope"],
        "unmetCriterion": "The source profile excludes elaboration preservation and trusts the frontend.",
    } for root in record["proofDeclarations"]]


def assurance_rows(profile: dict[str, Any], profile_digest: str, operation: str,
                   discharges: dict[str, Any]) -> list[dict[str, Any]]:
    """Use one ordered inventory for fresh checks and pinned offline records."""
    rows = []
    for spec in profile["assuranceRoles"]:
        role = spec["name"]
        discharge = discharges.get(role)
        row = {
            "schemaVersion": 1,
            "role": role,
            "operation": operation,
            "profile": profile["name"],
            "profileSha256": profile_digest,
            "criterion": spec["criterion"],
            "dischargeEvidence": discharge,
        }
        if discharge:
            row["status"] = "checked-within-admitted-fragment" if role == "privacy" else "checked"
        else:
            row.update(status="open", repairAction=spec["repairAction"])
        if (operation in ELABORATION and role == "elaboration"
                and all(discharges.get(key) for key in ("source-policy", "privacy", "artifact-bytes"))):
            selected = next(op for op in profile["operations"] if op["operation"] == operation)
            row["supplementaryEvidence"] = elaboration_support(operation, profile_digest, model_pin(selected))
        rows.append(row)
    return rows


def strict_findings(evidence: dict[str, Any]) -> list[dict[str, str]]:
    """Check both evidence sources under a single Foundation policy."""
    profile, raw, _ = profile_data()
    if evidence["profileSha256"] != hashlib.sha256(raw).hexdigest():
        raise ValueError("strict-v1: profile changed during review")
    expected = [item["operation"] for item in profile["operations"]]
    if [item["operation"] for item in evidence["operations"]] != expected:
        raise ValueError("strict-v1: incomplete or duplicated operation registry")
    target = profile["targetProfile"]["name"]
    prefix = f"strict-v1 {profile['name']} {target}"
    gaps = []
    for operation in evidence["operations"]:
        name = operation["operation"]
        rows = operation["assuranceRoles"]

        def missing(requirement: str, repair: str) -> None:
            gaps.append({"operation": name, "requirement": requirement, "repairAction": repair,
                         "diagnostic": f"{prefix} {name} {requirement}: {repair}"})

        if [row["role"] for row in rows] != [spec["name"] for spec in profile["assuranceRoles"]]:
            raise ValueError(f"{prefix} {name}: regenerate the complete ordered role inventory")
        for spec, row in zip(profile["assuranceRoles"], rows):
            role = spec["name"]
            if (row.get("operation") != name or row.get("profileSha256") != evidence["profileSha256"]
                    or row.get("profile") != profile["name"]):
                raise ValueError(f"{prefix} {name}: crossed {role} assurance identity")
            accepted = "checked-within-admitted-fragment" if role == "privacy" else "checked"
            if row["status"] != accepted or not row.get("dischargeEvidence"):
                missing(role, spec["repairAction"])
        for item in profile["openRequirements"]:
            missing("foundation/" + item["name"], item["requiredEvidence"])
    return gaps


def strict_gaps(evidence: dict[str, Any]) -> list[str]:
    return [finding["diagnostic"] for finding in strict_findings(evidence)]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--policy", choices=("source-v1", "strict-v1"),
                        help="strict-v1 also requires all assurance roles and Foundation requirements")
    parser.add_argument("--report", action="append", default=[], metavar="OPERATION=PATH",
                        help="source audit JSON; repeat once for every profile operation")
    parser.add_argument("--artifacts", action="append", default=[], metavar="OPERATION=DIR",
                        help="fresh ledger compile output; repeat for every profile operation")
    parser.add_argument("--validate-profile", action="store_true",
                        help="validate the pinned profile before a replay reads its paths")
    parser.add_argument("--format", choices=["text", "json"], default="text")
    parser.add_argument("--json-output", type=Path,
                        help="also write JSON for the same validated evidence printed to stdout")
    parser.add_argument("--bounded-completeness-output", type=Path,
                        help="replay and write the optional decoded BoundedScalars completeness evidence")
    parser.add_argument("--private-claim-ledger-record", type=Path)
    parser.add_argument("--private-claim-ledger-sha256",
                        help="independently reviewed digest of the optional PrivateClaim ledger record")
    args = parser.parse_args()
    try:
        if args.validate_profile:
            if (args.policy or args.report or args.artifacts or args.json_output or args.bounded_completeness_output
                    or args.private_claim_ledger_record is not None or args.private_claim_ledger_sha256 is not None):
                raise ValueError("profile validation cannot replace an evidence review")
            profile_data()
            return 0
        if not args.report or not args.artifacts:
            raise ValueError("reports_and_artifacts_required_unless_validating_profile")
        if (args.bounded_completeness_output is not None and args.json_output is not None
                and args.bounded_completeness_output.resolve() == args.json_output.resolve()):
            raise ValueError("the completeness evidence requires its own output file")
        if (args.private_claim_ledger_record is not None and args.json_output is not None
                and args.json_output.exists() and args.json_output.samefile(args.private_claim_ledger_record)):
            raise ValueError("the PrivateClaim input record cannot be the report output")
        reports = operation_paths(args.report, "reports")
        artifact_dirs = operation_paths(args.artifacts, "artifact_dirs")
        evidence = run_profile(reports, artifact_dirs, args.bounded_completeness_output,
                               args.private_claim_ledger_record, args.private_claim_ledger_sha256)
        gaps = strict_gaps(evidence) if args.policy == "strict-v1" else []
        if args.json_output is not None:
            args.json_output.write_text(render_json(evidence), encoding="utf-8")
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print(str(error), file=sys.stderr)
        return 2 if args.policy else 1
    if args.format == "json":
        print(render_json(evidence), end="")
    else:
        print(render_text(evidence), end="")
    for gap in gaps:
        print(gap, file=sys.stderr)
    return 1 if gaps else 0


if __name__ == "__main__":
    raise SystemExit(main())
