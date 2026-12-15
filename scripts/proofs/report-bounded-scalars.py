#!/usr/bin/env python3
"""Reproduce the BoundedScalars.apply evidence from reviewed roots and fresh emission."""
from __future__ import annotations

import argparse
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
OPERATION_PIN = "29dbd29d163481896ff02ef1c948a91a5242426f8f5d560570e84c8695fcf48d"
SOURCE_PINS = {
    "examples/BoundedScalars.lean": "e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e",
    "proofs/BoundedScalarsVerification.lean": "9bf898d9d388b3d64dc9dc0e533c4b0d62523618ba7a026cd28f6c8cceb30691",
}
require = FOUNDATION["ARTIFACT_CHECKER"]["require"]


def bind(artifacts: Path, profile: Path) -> dict:
    identity = FOUNDATION["ARTIFACT_CHECKER"]["bind_operation"](
        artifacts, profile, SOURCE["TARGET_PROFILE_SHA256"], "BoundedScalars", "apply")
    require(identity == REFERENCE["operationArtifacts"], "unreviewed native identity")
    return identity


def assemble(source: dict, preservation: dict, identity: dict) -> dict:
    """Join only in-process replay results. The CLI never imports a submitted report."""
    profile, _, _ = FOUNDATION["profile_data"]()
    operation = profile["operations"][1]
    for name, pin in SOURCE_PINS.items():
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == pin, f"changed {name}")
    require(source.get("operationArtifacts") == identity == REFERENCE["operationArtifacts"],
            "forged native identity")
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
    """Bind the freshly replayed source roles and limits to the shared v1 contract."""
    role_records = source["roleRecords"]
    expected_roles = [{key: role[key] for key in (
        "schemaVersion", "role", "obligationDeclaration", "policyDeclaration",
        "proofDeclaration", "proposition", "policyNormalizedProposition", "axioms")}
        for role in REFERENCE["roleRecords"]]
    functional, privacy = (role["proofDeclaration"] for role in role_records)
    accepted = preservation["reports"]["accepted"]
    artifact_digests = {item["file"]: item["sha256"]
                        for item in [identity["manifest"], *identity["artifacts"]]}
    assumptions = PROFILE_V1["kernel_axiom_assumptions"](role_records)
    assumptions.extend([
        {"kind": "reviewed-source-model", "identity": source["trustedModelSha256"],
         "status": "pinned", "description": "The source policy and obligations are bound to the reviewed model digest.",
         "usedBy": [functional, privacy]},
        {"kind": "source-privacy-observer", "identity": source["privacyObservation"]["privacyScope"],
         "status": "scoped", "description": (
             f"{source['privacyObservation']['publicObserver']}; "
             f"{source['privacyObservation']['publicEquivalence']}; "
             f"{source['privacyObservation']['privacyDomain']}"),
         "usedBy": [privacy]},
        {"kind": "external-host-input", "identity": "canonical encodings and actual initial cell",
         "status": "assumed", "description": "The host supplies canonical encodings and the actual initial cell.",
         "usedBy": [functional]},
        {"kind": "external-runtime", "identity": "Rust parsing, field arithmetic, VM, proving, ledger agreement",
         "status": "not-checked", "description": (
             "These runtime and ledger behaviors are outside the source proof and current replay."),
         "usedBy": [functional, privacy]},
    ])
    return PROFILE_V1["build"](
        operation=source["operation"],
        profile={"name": source["targetProfile"]["name"], "sha256": source["targetProfile"]["sha256"]},
        role_records=role_records,
        expected_roles=expected_roles,
        provenance={
            "sourceSha256": SOURCE_PINS,
            "modelSha256": source["trustedModelSha256"],
            "proofExportSha256": source["proofExportSha256"],
            "artifactSha256": artifact_digests,
            "relatedEvidenceSha256": {
                "operation-model": accepted["trustedModelSha256"],
                "operation-proof-export": accepted["proofExportSha256"],
            },
        },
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
                          f"`{accepted['proofExportSha256']}`. This checks named relation roles only."),
             "repairAction": None},
            {"name": "artifact-identity", "status": "checked",
             "evidence": "Fresh manifest binding matched the pinned operation artifact identities.",
             "repairAction": None},
            {"name": "native-semantics", "status": "missing",
             "evidence": "No native execution preservation result binds the checked source roles to ZKIR and Impact behavior.",
             "repairAction": "Prove soundness and completeness for BoundedScalars.apply over the pinned ZKIR and Impact plan."},
            {"name": "host-abi", "status": "missing",
             "evidence": "Rust parsing, canonical encodings, witness layout, field arithmetic, and host state are not checked here.",
             "repairAction": "Verify the Rust host ABI, witness layout, canonical inputs, and state mapping for BoundedScalars.apply."},
            {"name": "finalized-ledger", "status": "missing",
             "evidence": "No authenticated deployed identity or finalized receipt is bound to these operation bytes.",
             "repairAction": "Bind the BoundedScalars.apply bundle to authenticated keys, deployment identity, network, and finalized receipt."},
            {"name": "whole-compiler", "status": "missing",
             "evidence": "The source proofs and operation-role checker do not verify the whole compiler or compiler build.",
             "repairAction": "Prove source-to-artifact preservation for the compiler build that emits BoundedScalars.apply."},
        ])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, required=True)
    output = parser.parse_args().output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        parser.error("use an empty output directory")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="bounded-report.") as temp:
        work = Path(temp)
        subprocess.run(["bash", "tests/scalars/replay-bounded-scalars.sh", "--report-inputs", work],
                       cwd=ROOT, check=True)
        artifacts = work / "artifacts"
        identity = bind(artifacts, ROOT / SOURCE["TARGET_PROFILE"])
        source_path = work / "source.json"
        with source_path.open("wb") as stream:
            subprocess.run([sys.executable, PROOFS / "check-bounded-scalars-audit.py",
                            "--trusted-model-export", work / "source-model.ndjson"],
                           cwd=ROOT, stdout=stream, check=True)
        replay = work / "operation"
        subprocess.run([sys.executable, PROOFS / "check-bounded-scalars-operation.py",
                        "--trusted-model-export", work / "operation-model.ndjson",
                        "--trusted-model-sha256", OPERATION_PIN, "--output-dir", replay], cwd=ROOT, check=True)
        summary = replay / "summary.json"
        report = assemble(json.loads(source_path.read_bytes()), json.loads(summary.read_bytes()), identity)
        subprocess.run([sys.executable, "tests/test_bounded_scalars_report.py", "--artifacts", artifacts,
                        "--source", source_path, "--preservation", summary], cwd=ROOT, check=True)
        source = json.loads(source_path.read_bytes())
        preservation = json.loads(summary.read_bytes())
        profile_report = proof_profile(source, preservation, identity)
        (output / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
        (output / "report.md").write_text(render(report))
        (output / "proof-profile.json").write_text(PROFILE_V1["render_json"](profile_report))
        (output / "proof-profile.md").write_text(PROFILE_V1["render_markdown"](profile_report))


if __name__ == "__main__":
    main()
