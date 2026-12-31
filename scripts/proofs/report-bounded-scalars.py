#!/usr/bin/env python3
"""Reproduce the BoundedScalars.apply evidence from reviewed roots and fresh emission."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
PROOFS = ROOT / "scripts/proofs"
FOUNDATION = runpy.run_path(str(PROOFS / "check-foundation-source-profile.py"))
OP = runpy.run_path(str(PROOFS / "check-bounded-scalars-operation.py"))
PROFILE_V1 = runpy.run_path(str(PROOFS / "proof-profile-v1.py"))
SOURCE = FOUNDATION["BOUNDED_CHECKER"]
REFERENCE = json.loads((ROOT / "tests/bounded-scalars-audit-evidence.json").read_bytes())
OPERATION_PIN = "930b2afb3fb73aed41c944e57a2f5e06a5c4e2eb83b00b71af1be7e3aafe395b"
# Captured from the checked operation declarations and accepted wrapper export.
OPERATION_PROOF_EXPORT_PIN = "6fdcc9f6e560b7d7cd8abadfa4d66926c1344640cf3d586385125ccb828459f9"
OPERATION_ROLE_PROPOSITION_SHA256 = {
    "operation-soundness": "5888527107604248792af0e4a7b536da76c1b2089e0e2a18914c7f7f94638f0e",
    "operation-completeness": "e94fea0ca9172dbaf03267ddce6ea4cebbcd541dbaacb8621c73615e1e61e10d",
}
SOURCE_PINS = {
    "examples/BoundedScalars.lean": "8f7e26b12626c079a4b92c91af66817ddbeca4f3b10c4e40663eec2ee6238144",
    "proofs/BoundedScalarsVerification.lean": "e6b27ea65ce134c5da42f553dffa05365f6ea87526cfa3cd7edbb68be6d76054",
    "proofs/BoundedScalarsOperation.lean": "04febca78913781de017ff16df2f352ef90de76bbc9488fe3551a0c9188b7460",
}
require = FOUNDATION["ARTIFACT_CHECKER"]["require"]
RECEIPT = ROOT / "docs/development/bounded-scalars-funded-receipt.json"
RECEIPT_SHA256 = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("bounded")["bounded-scalars-funded-receipt"]


def funded_reference(identity: dict, path: Path = RECEIPT) -> tuple[dict, str]:
    """Compare fresh operation bytes with a pinned historical run only."""
    receipt, raw = FOUNDATION["strict_object"](path, "bounded_receipt")
    require(hashlib.sha256(raw).hexdigest() == RECEIPT_SHA256, "changed_funded_receipt")
    target = identity["targetProfile"]
    require(identity["operation"] == REFERENCE["operationArtifacts"]["operation"]
            and target["name"] == receipt["profile"] and target["sha256"] == SOURCE["TARGET_PROFILE_SHA256"]
            and receipt["sourceSha256"] == SOURCE_PINS["examples/BoundedScalars.lean"]
            and identity["manifest"]["sha256"] == receipt["compilerManifestSha256"],
            "funded_operation_mismatch")
    files = sorted((item["role"], item["file"], item["sha256"]) for item in identity["artifacts"])
    require(files == [("impact", "BoundedScalars.apply.impact.json", receipt["impactSha256"]),
                      ("zkir", "BoundedScalars.apply.zkir", receipt["zkirSha256"])],
            "funded_artifact_mismatch")
    return ({"fundedReceipt": RECEIPT_SHA256, "fundedVerifierKey": receipt["verifierKeySha256"],
             "fundedParameters": receipt["srsSha256"], "fundedBundle": receipt["manifestSha256"]},
            f"Fresh manifest, plan and circuit match the recorded development chain run at block "
            f"{receipt['inclusionHeight']} from compiler revision {receipt['compilerRevision']}. "
            f"The run rejected {receipt['rejectedExpected']} before submission and finalized "
            f"total {receipt['finalTotal']}. This comparison does not verify chain finality.")


def bind(artifacts: Path, profile: Path) -> dict:
    identity = FOUNDATION["ARTIFACT_CHECKER"]["bind_operation"](
        artifacts, profile, SOURCE["TARGET_PROFILE_SHA256"], "BoundedScalars", "apply")
    require(identity == REFERENCE["operationArtifacts"], "unreviewed native identity")
    return identity


def checked_operation_roles(preservation: dict, accepted: dict) -> list[dict]:
    records = preservation.get("roleRecords")
    binding = preservation.get("roleBinding")
    require(isinstance(records, list) and len(records) == 2, "operation_role_records_missing")
    require(isinstance(binding, dict), "operation_role_binding_missing")
    require(preservation.get("trustedModelSha256") == OPERATION_PIN
            and accepted.get("trustedModelSha256") == OPERATION_PIN,
            "operation_role_model_provenance_mismatch")
    require(accepted.get("proofExportSha256") == OPERATION_PROOF_EXPORT_PIN,
            "operation_role_proof_export_pin_mismatch")
    declarations = [OP["SOUND"], OP["COMPLETE"]]
    roles = ["operation-soundness", "operation-completeness"]
    wrappers = [OP["FIXTURE"] + ".soundness", OP["FIXTURE"] + ".completeness"]
    require(accepted.get("soundnessRole") == declarations[0]
            and accepted.get("completenessRole") == declarations[1]
            and accepted.get("soundnessProof") == wrappers[0]
            and accepted.get("completenessProof") == wrappers[1],
            "operation_role_wrapper_mismatch")
    for record, role, declaration, proof in zip(records, roles, declarations, wrappers, strict=True):
        require(isinstance(record, dict) and set(record) == {
            "schemaVersion", "role", "obligationDeclaration", "policyDeclaration",
            "proofDeclaration", "proposition", "policyNormalizedProposition", "axioms",
        }, "invalid_operation_role_fields")
        require(type(record["schemaVersion"]) is int and record["schemaVersion"] == 1
                and record["role"] == role and record["obligationDeclaration"] == declaration
                and record["proofDeclaration"] == proof
                and record["policyDeclaration"] == "Noctium.BoundedScalarsVerification.policy",
                f"operation_role_identity_mismatch:{role}")
        proposition = record["proposition"]
        normalized = record["policyNormalizedProposition"]
        require(isinstance(proposition, str) and proposition.startswith(declaration)
                and " : " in " ".join(proposition.split()),
                f"missing_checked_operation_proposition:{role}")
        require(hashlib.sha256(proposition.encode()).hexdigest() ==
                OPERATION_ROLE_PROPOSITION_SHA256[role],
                f"operation_proposition_pin_mismatch:{role}")
        require(isinstance(normalized, str) and normalized == " ".join(proposition.split()),
                f"operation_proposition_normalization_mismatch:{role}")
        axioms = record["axioms"]
        require(axioms == OP["AXIOMS"], f"invalid_operation_role_axioms:{role}")

    require(set(axiom for role in records for axiom in role["axioms"]) == set(accepted.get("axioms", [])),
            "operation_role_axiom_aggregate_mismatch")
    expected_binding = {
        "modelSha256": OPERATION_PIN,
        "proofExportSha256": OPERATION_PROOF_EXPORT_PIN,
        "soundnessWrapper": OP["FIXTURE"] + ".soundness",
        "completenessWrapper": OP["FIXTURE"] + ".completeness",
    }
    expected_binding["sha256"] = OP["role_binding_digest"](
        records, expected_binding["modelSha256"], expected_binding["proofExportSha256"],
        expected_binding["soundnessWrapper"], expected_binding["completenessWrapper"])
    require(binding == expected_binding, "operation_role_provenance_mismatch")
    return records


def assemble(source: dict, preservation: dict, identity: dict) -> dict:
    """Join only in-process replay results. The CLI never imports a submitted report."""
    profile, _, _ = FOUNDATION["profile_data"]()
    operation = profile["operations"][1]
    for name, pin in SOURCE_PINS.items():
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == pin, f"changed {name}")
    require(source.get("operationArtifacts") == identity == REFERENCE["operationArtifacts"],
            "forged native identity")
    FOUNDATION["validate_registration"](operation, source)
    # Reuse the reviewed observer and exact normalized propositions, not the old model pin.
    for key in ("roleRecords", "privacyObservation", "operation", "policy", "functionalProof",
                "privacyProof", "externalModelRoots", "axioms", "targetProfile"):
        require(source.get(key) == REFERENCE[key], f"changed {key}")
    require(source.get("status") == "passed" and source.get("operationSubjectCheckedByKernel") is True
            and source.get("compiledContractVerified") is False
            and source.get("trustedModelSha256") == FOUNDATION["model_pin"](operation),
            "source replay incomplete")
    roles = FOUNDATION["validate_role_records"](
        operation["operation"], source, FOUNDATION["expected_roles"](operation))
    checks = preservation.get("reports", {})
    accepted = checks.get("accepted", {})
    require(preservation.get("status") == "passed" and preservation.get("trustedModelSha256") == OPERATION_PIN
            and preservation.get("compiledContractVerified") is False, "operation replay incomplete")
    expected = {
        "status": "generic-native-state-proofs-checked",
        "soundnessRole": OP["SOUND"], "completenessRole": OP["COMPLETE"],
        "soundnessProof": OP["FIXTURE"] + ".soundness",
        "completenessProof": OP["FIXTURE"] + ".completeness",
        "freshKernelReplay": True, "externalModelPinChecked": True, "trustedModelSha256": OPERATION_PIN,
        "compiledContractVerified": False, "wholeCompilerVerified": False,
        "rawArtifactAuthenticated": False, "nativeImplementationVerified": False,
        "compilerBuildAuthenticated": False, "chainAcceptanceVerified": False,
    }
    for key, value in expected.items():
        require(accepted.get(key) == value and type(accepted[key]) is type(value), f"changed {key}")
    require(accepted.get("axioms") == OP["AXIOMS"], "unexpected operation axioms")
    operation_roles = checked_operation_roles(preservation, accepted)
    for control in ("wrongPin", "missing", "swapped", "weakened", "forgedAxiom"):
        require(checks.get(control, {}).get("status") == "rejected", f"missing rejection {control}")
    return {
        "schemaVersion": 1, "operation": operation["operation"], "sourceFiles": SOURCE_PINS,
        "policy": source["policy"], "sourceRoles": roles, "privacy": source["privacyObservation"],
        "preservation": {key: accepted[key] for key in ("soundnessRole", "completenessRole", "axioms")},
        "sha256": {"sourceModel": source["trustedModelSha256"], "sourceProofs": source["proofExportSha256"],
                   "operationModel": OPERATION_PIN, "operationProofs": accepted["proofExportSha256"]},
        "targetProfile": source["targetProfile"], "identity": identity,
        "bindings": {"public": ["expected", "old"], "private": ["left", "right"],
                     "committedReturns": [], "initialCell": "total", "finalValue": "expected"},
        "gates": {"sourcePolicy": "passed", "scopedPrivacy": "passed", "artifactIdentity": "passed",
                  "completeness": "passed", "soundness": "passed", "nativeChecker": "passed",
                  "nativeProof": "missing", "host": "missing", "finalizedLedger": "missing",
                  "wholeCompiler": "missing"},
        "observations": [
            "The optimized relation has 35 instructions. Impact executes eight operations.",
            "Private left and right range from 0 to 255. Public expected and old range from 0 to 510.",
            "Check expected equals left plus right, read total as old, require zero and write expected.",
            "255 + 255 accepts 510 and rejects 509. A nonzero read rejects the next write.",
        ],
        "assumptions": [
            "The host supplies canonical encodings and the actual initial cell.",
            "Both theorems require the executable byte certificate checked during this replay.",
            "Trust the source build, imports, file I/O, SHA-256 and profile selection.",
            "Rust parsing, field arithmetic, VM execution, proving and ledger agreement are external.",
            "Privacy covers successful source executions under the pinned precondition only.",
        ],
    }


def render(report: dict) -> str:
    target = report["targetProfile"]
    lines = [f"# {report['operation']}", "", f"Ledger {target['ledger']} / ZKIR {target['zkir']}", "",
             "## Proof roles", "", f"Policy `{report['policy']}`", ""]
    lines.extend(f"- `{role['proofDeclaration']}` proves `{role['proposition']}`"
                 for role in report["sourceRoles"])
    lines.extend(f"- `{report['preservation'][key]}`" for key in ("completenessRole", "soundnessRole"))
    axioms = ", ".join(f"`{axiom}`" for axiom in report["preservation"]["axioms"])
    lines.extend(["", f"Kernel axioms {axioms}", "", "## Evidence gates", ""])
    lines.extend(f"- `{key}` {value}" for key, value in report["gates"].items())
    lines.extend(["", "## Observations", "",
                  "Public stream `[expected, old]`. Private stream `[left, right]`. No committed return.",
                  "", *(f"- {observation}" for observation in report["observations"]),
                  "", "## Source privacy", "",
                  *(f"- `{key}` {value}" for key, value in report["privacy"].items()),
                  "", "## Assumptions and limits", "",
                  *(f"- {assumption}" for assumption in report["assumptions"]), "", "## SHA-256", ""])
    for name, digest in {**report["sourceFiles"], **report["sha256"]}.items():
        lines.append(f"- `{digest}` `{name}`")
    identity = report["identity"]
    lines.append(f"- `{target['sha256']}` `{target['path']}`")
    for item in [identity["manifest"], *identity["artifacts"]]:
        lines.append(f"- `{item['sha256']}` `{item['file']}`")
    return "\n".join(lines) + "\n"


def proof_profile(source: dict, preservation: dict, identity: dict) -> dict:
    """Bind fresh source and operation roles to the shared v1 contract."""
    FOUNDATION["validate_registration"](SOURCE["SELECTED"], source)
    related, evidence = funded_reference(identity)
    source_roles = source["roleRecords"]
    accepted = preservation["reports"]["accepted"]
    operation_roles = checked_operation_roles(preservation, accepted)
    role_records = source_roles + operation_roles
    expected_roles = [{key: role[key] for key in (
        "schemaVersion", "role", "obligationDeclaration", "policyDeclaration",
        "proofDeclaration", "proposition", "policyNormalizedProposition", "axioms")}
        for role in REFERENCE["roleRecords"]]
    artifact_digests = {item["file"]: item["sha256"]
                        for item in [identity["manifest"], *identity["artifacts"]]}
    source_provenance = {
        "sourceSha256": SOURCE_PINS,
        "modelSha256": source["trustedModelSha256"],
        "proofExportSha256": source["proofExportSha256"],
        "artifactSha256": artifact_digests,
        "relatedEvidenceSha256": {},
    }
    operation_provenance = {
        "sourceSha256": SOURCE_PINS,
        "modelSha256": OPERATION_PIN,
        "proofExportSha256": accepted["proofExportSha256"],
        "artifactSha256": artifact_digests,
        "relatedEvidenceSha256": related,
    }
    for role in expected_roles:
        role["provenance"] = source_provenance
    operation_expected = []
    for role in operation_roles:
        expected = {key: role[key] for key in (
            "schemaVersion", "role", "obligationDeclaration", "policyDeclaration",
            "proofDeclaration", "proposition", "policyNormalizedProposition", "axioms")}
        expected["provenance"] = operation_provenance
        operation_expected.append(expected)
    expected_roles.extend(operation_expected)
    functional, privacy = (role["proofDeclaration"] for role in source_roles)
    operation_proofs = [role["proofDeclaration"] for role in operation_roles]
    all_checked_roles = [functional, privacy, *operation_proofs]
    assumptions = PROFILE_V1["kernel_axiom_assumptions"](role_records)
    assumptions.extend([
        {"kind": "reviewed-source-model", "identity": source["trustedModelSha256"],
         "status": "pinned", "description": "The source policy and obligations are bound to the reviewed model digest.",
         "usedBy": [functional, privacy]},
        {"kind": "reviewed-operation-model", "identity": OPERATION_PIN,
         "status": "pinned", "description": "Operation soundness and completeness are bound to the reviewed relation model.",
         "usedBy": operation_proofs},
        {"kind": "operation-proof-export", "identity": accepted["proofExportSha256"],
         "status": "freshly-replayed", "description": (
             "The checker replayed the exported wrappers against the exact operation role declarations."),
         "usedBy": operation_proofs},
        {"kind": "source-privacy-observer", "identity": source["privacyObservation"]["privacyScope"],
         "status": "scoped", "description": (
             f"{source['privacyObservation']['publicObserver']}; "
             f"{source['privacyObservation']['publicEquivalence']}; "
             f"{source['privacyObservation']['privacyDomain']}"),
         "usedBy": [privacy]},
        {"kind": "external-host-input", "identity": "canonical encodings and actual initial cell",
         "status": "assumed", "description": "The host supplies canonical encodings and the actual initial cell outside these proof replays.",
         "usedBy": all_checked_roles},
        {"kind": "external-runtime", "identity": "Rust parsing, field arithmetic, VM, proving, ledger agreement",
         "status": "not-checked", "description": (
             "These runtime and ledger behaviors are outside the source and relation proof replays."),
         "usedBy": all_checked_roles},
    ])
    return PROFILE_V1["build"](
        operation=source["operation"],
        profile={"name": source["targetProfile"]["name"], "sha256": source["targetProfile"]["sha256"]},
        role_records=role_records,
        expected_roles=expected_roles,
        provenance=source_provenance,
        assumptions=assumptions,
        gates=[
            {"name": "source-functional", "status": "checked",
             "evidence": f"Fresh kernel replay checked `{functional}` against the pinned source model.",
             "repairAction": None},
            {"name": "source-privacy", "status": "checked",
             "evidence": f"Fresh kernel replay checked `{privacy}` for successful source executions in the declared scope.",
             "repairAction": None},
            {"name": "operation-soundness-completeness-roles", "status": "checked",
             "evidence": (f"Fresh checker replay passed `{accepted['soundnessRole']}` and "
                          f"`{accepted['completenessRole']}` under model "
                          f"`{accepted['trustedModelSha256']}` and proof export "
                          f"`{accepted['proofExportSha256']}`. The profile records each exact proposition and axiom closure."),
             "repairAction": None},
            {"name": "artifact-identity", "status": "checked",
             "evidence": "Fresh manifest binding matched the pinned operation artifact identities.",
             "repairAction": None},
            {"name": "funded-receipt-reference", "status": "checked",
             "evidence": evidence, "repairAction": None},
            {"name": "native-semantics", "status": "missing",
             "evidence": "No native execution preservation result binds the checked source roles to ZKIR and Impact behavior.",
             "repairAction": "Prove soundness and completeness for BoundedScalars.apply over the pinned ZKIR and Impact plan."},
            {"name": "host-abi", "status": "missing",
             "evidence": "Rust parsing, canonical encodings, witness layout, field arithmetic, and host state are not checked here.",
             "repairAction": "Verify the Rust host ABI, witness layout, canonical inputs, and state mapping for BoundedScalars.apply."},
            {"name": "finalized-ledger", "status": "missing",
             "evidence": "The report compares historical hashes without replaying the deployment or verifying inclusion.",
             "repairAction": "Bind the BoundedScalars.apply bundle to authenticated keys, deployment identity, network, and finalized receipt."},
            {"name": "whole-compiler", "status": "missing",
             "evidence": "The source proofs and operation-role checker do not verify the whole compiler or compiler build.",
             "repairAction": "Prove source-to-artifact preservation for the compiler build that emits BoundedScalars.apply."},
        ])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--serial", action="store_true",
                        help="Run one checker at a time on memory-constrained hosts")
    args = parser.parse_args()
    output = args.output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        parser.error("use an empty output directory")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="bounded-report.") as temp:
        work = Path(temp)
        subprocess.run(["bash", "tests/scalars/replay-bounded-scalars.sh", "--report-inputs", work],
                       cwd=ROOT, check=True)
        subprocess.run(["lake", "build", "Noctium.Verification.GenericStateEncoding",
                        "Noctium.Backend.NativeProducer", "Noctium.Backend.ArtifactBytes",
                        "Noctium.Verification.BoundedScalarsRelation"],
                       cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                        "proofs/BoundedScalarsModelReview.lean"], cwd=ROOT, check=True)
        artifacts = work / "artifacts"
        identity = bind(artifacts, ROOT / SOURCE["TARGET_PROFILE"])
        source_path = work / "source.json"
        replay = work / "operation"
        workers = 1 if args.serial else 2
        if not args.serial:
            # Finish remaining shared Lake targets before starting private checker workspaces.
            subprocess.run(["lake", "build", "Noctium", "Noctium.Verification.ExportAudit",
                            "Noctium.Verification.GenericStateExportAudit"], cwd=ROOT, check=True)
        with source_path.open("wb") as stream, ThreadPoolExecutor(max_workers=workers) as pool:
            source_job = pool.submit(subprocess.run, [
                sys.executable, PROOFS / "check-bounded-scalars-audit.py",
                "--trusted-model-export", work / "source-model.ndjson",
            ], cwd=ROOT, stdout=stream, check=True)
            operation_job = pool.submit(subprocess.run, [
                sys.executable, PROOFS / "check-bounded-scalars-operation.py",
                "--trusted-model-export", work / "operation-model.ndjson",
                "--trusted-model-sha256", OPERATION_PIN, "--output-dir", replay,
                "--negative-workers", str(workers),
            ], cwd=ROOT, check=True)
            source_job.result()
            operation_job.result()
        summary = replay / "summary.json"
        source = FOUNDATION["ARTIFACT_CHECKER"]["strict_json"](source_path.read_bytes(), "source.json")
        preservation = json.loads(summary.read_bytes())
        report = assemble(source, preservation, identity)
        subprocess.run([sys.executable, "tests/test_bounded_scalars_report.py", "--artifacts", artifacts,
                        "--source", source_path, "--preservation", summary], cwd=ROOT, check=True)
        profile_report = proof_profile(source, preservation, identity)
        (output / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
        (output / "report.md").write_text(render(report))
        (output / "proof-profile.json").write_text(PROFILE_V1["render_json"](profile_report))
        (output / "proof-profile.md").write_text(PROFILE_V1["render_markdown"](profile_report))


if __name__ == "__main__":
    main()
