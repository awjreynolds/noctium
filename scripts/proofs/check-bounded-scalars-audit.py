#!/usr/bin/env python3
"""Check the reviewed BoundedScalars source policy and both proof roles offline.

The trusted model export is fixed at SHA-256
9c0e6bf794db788025e38709e3e5841e645302c15065cb367d0e45ae15fcad79, exported
from source revision cb37609bc493e12f6f00716531dd550290037b87. To reproduce
its bytes after compiling the policy module, run:

  lake env leanexport proofs.BoundedScalarsVerification -- Noctium.Verification.FunctionalObligation Noctium.Verification.PrivacyObligation Noctium.BoundedScalarsVerification.policy propext Classical.choice Quot.sound

Supply those bytes with --trusted-model-export. The checker does not claim
compiled-contract or native verification.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
PRIVATE_CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-private-claim-audit.py"))
PROOF_SOURCE = "proofs/BoundedScalarsVerification.lean"
PROOF_MODULE = "proofs.BoundedScalarsVerification"
POLICY = "Noctium.BoundedScalarsVerification.policy"
FUNCTIONAL_PROOF = "Noctium.BoundedScalarsVerification.functional"
PRIVACY_PROOF = "Noctium.BoundedScalarsVerification.privacy"
OPERATION = "BoundedScalars.apply"
SELECTED = {"operation": OPERATION, "contract": "BoundedScalars", "entrypoint": "apply", "circuit": "boundedRelation",
            "policy": POLICY, "functionalProof": FUNCTIONAL_PROOF, "privacyProof": PRIVACY_PROOF}
TARGET_CHECK = f'''import {PROOF_MODULE}
example : Noctium.BoundedScalarsVerification.subject.contract.name = "BoundedScalars" := by rfl
example : Noctium.BoundedScalarsVerification.subject.entry.name = "apply" := by rfl
#noctium_source_proof_coverage BoundedScalars
'''
CURRENT_TARGET = PRIVATE_CHECKER["CURRENT_TARGET"]
TARGET_PROFILE = CURRENT_TARGET.profile_path
TARGET_PROFILE_SHA256 = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
REVIEWED_MODEL_REVISION = "cb37609bc493e12f6f00716531dd550290037b87"
TRUSTED_MODEL_SHA256 = "9c0e6bf794db788025e38709e3e5841e645302c15065cb367d0e45ae15fcad79"
MODEL_ROOTS = [
    "Noctium.Verification.FunctionalObligation",
    "Noctium.Verification.PrivacyObligation",
    POLICY,
    "propext",
    "Classical.choice",
    "Quot.sound",
]


def source_registration(manifest: bytes, output: str) -> dict:
    """Join the compiler's complete entrypoint inventory to the imported Lean registry."""
    strict = PRIVATE_CHECKER["STRICT_JSON"]
    metadata = strict(manifest, "noctium.json")
    PRIVATE_CHECKER["selected_ledger_entry"](SELECTED, metadata)
    operations = PRIVATE_CHECKER["expected_source_operations"](metadata)
    reports = PRIVATE_CHECKER["coverage_rows"](output)
    selected = PRIVATE_CHECKER["validate_selected_registration"](SELECTED, operations, reports)
    return {"selectedOperations": selected, "sourceProofCoverage": reports}


def run(args: list[str], environment: dict[str, str] | None = None) -> str:
    result = subprocess.run(args, cwd=ROOT, env=environment, capture_output=True,
                            text=True, timeout=300, check=False)
    if result.returncode:
        raise RuntimeError(f"command failed: {args}\n{result.stdout}\n{result.stderr}")
    return result.stdout


def export(module: str, roots: list[str], environment: dict[str, str],
           lake_tool: list[str] | None = None) -> bytes:
    command = [*(lake_tool or ["lake", "env"]), "leanexport", module, "--", *roots]
    result = subprocess.run(command,
                            cwd=ROOT, env=environment, capture_output=True,
                            timeout=300, check=False)
    if result.returncode or result.stderr or not result.stdout:
        raise RuntimeError(
            f"leanexport failed for {module} {roots}: "
            f"exit={result.returncode}, stderr={result.stderr.decode(errors='replace')}"
        )
    return result.stdout


def audit(model: Path, proofs: Path, functional: str = FUNCTIONAL_PROOF,
          privacy: str = PRIVACY_PROOF) -> tuple[subprocess.CompletedProcess[bytes], dict]:
    result = subprocess.run([
        "python3", "scripts/proofs/audit-source-proof.py",
        "--model-export", str(model),
        "--proof-export", str(proofs),
        "--trusted-model-sha256", TRUSTED_MODEL_SHA256,
        "--policy", POLICY,
        "--functional-proof", functional,
        "--privacy-proof", privacy,
    ], cwd=ROOT, capture_output=True, timeout=300, check=False)
    try:
        report = json.loads(result.stdout)
    except (json.JSONDecodeError, UnicodeDecodeError) as error:
        raise AssertionError(
            f"audit helper returned non-JSON output: {result.stdout!r} {result.stderr!r}"
        ) from error
    return result, report


def require_rejection(result: subprocess.CompletedProcess[bytes], report: dict,
                      expected_error: str) -> None:
    if result.returncode != 1 or expected_error not in str(report.get("error", "")):
        raise AssertionError(f"expected {expected_error!r}, got {result.returncode}: {report}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trusted-model-export", type=Path, required=True,
                        help="reviewed model export containing the exact BoundedScalars policy")
    args = parser.parse_args()

    model = args.trusted_model_export.resolve()
    if not model.is_file():
        parser.error("--trusted-model-export must name a regular file")
    with model.open("rb") as handle:
        actual_pin = hashlib.file_digest(handle, "sha256").hexdigest()
    if actual_pin != TRUSTED_MODEL_SHA256:
        runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"]("BoundedScalars model", TRUSTED_MODEL_SHA256, actual_pin,
            after=model.read_bytes(), sources=("proofs/BoundedScalarsVerification.lean", "examples/BoundedScalars.lean", "Noctium"))
        parser.error("trusted model export does not match the reviewed BoundedScalars model pin")

    run(["lake", "build", "Noctium", "Noctium.Cli", "Noctium.Compiler", "Noctium.Frontend",
         "Noctium.Verification.ExportAudit",
         "Noctium.Verification.ScalarNormalization", "Noctium.Verification.SourceEffects"])
    with tempfile.TemporaryDirectory(prefix="noctium-bounded-scalars-audit-") as directory:
        scratch = Path(directory)
        imports = scratch / "imports"
        (imports / "examples").mkdir(parents=True)
        (imports / "proofs").mkdir(parents=True)
        environment = os.environ.copy()
        environment.pop("LEAN_PATH", None)
        lake_import_path = run(["lake", "env", "printenv", "LEAN_PATH"], environment).strip()
        audit_import_path = os.pathsep.join((str(imports), lake_import_path))
        audit_tool = ["lake", "env", "env", f"LEAN_PATH={audit_import_path}"]

        run([*audit_tool, "lean", "-D", "Elab.async=false", "-o",
             str(imports / "examples/BoundedScalars.olean"), "examples/BoundedScalars.lean"],
            environment)
        run([*audit_tool, "lean", "-D", "Elab.async=false", "-o",
             str(imports / "proofs/BoundedScalarsVerification.olean"), PROOF_SOURCE],
            environment)
        target_source = scratch / "source" / "BoundedScalarsTarget.lean"
        target_source.parent.mkdir(parents=True)
        target_source.write_text(TARGET_CHECK)
        coverage_output = run([*audit_tool, "lean", "-D", "Elab.async=false", "--root",
                               str(target_source.parent), "-o", str(imports / "BoundedScalarsTarget.olean"),
                               str(target_source)], environment)

        functional = FUNCTIONAL_PROOF
        privacy = PRIVACY_PROOF
        positive_roots = [functional, privacy]
        positive = scratch / "proofs.ndjson"
        positive.write_bytes(export(PROOF_MODULE, positive_roots, environment, audit_tool))
        first, accepted = audit(model, positive)
        second, repeated = audit(model, positive)
        if first.returncode or second.returncode:
            raise AssertionError(f"positive audit rejected: {accepted}")
        if first.stdout != second.stdout:
            raise AssertionError("repeated source-proof audit reports are not byte-stable")
        if accepted.get("sourceFunctionalChecked") is not True or \
                accepted.get("sourcePrivacyChecked") is not True:
            raise AssertionError(f"both proof roles are required: {accepted}")
        if accepted.get("compiledContractVerified") is not False:
            raise AssertionError(f"unexpected compiled-contract status: {accepted}")
        if accepted.get("status") != "source-functional-and-scoped-privacy-checked" or \
                accepted.get("trustedModelSha256") != TRUSTED_MODEL_SHA256 or \
                accepted.get("externalModelPinChecked") is not True:
            raise AssertionError(f"unexpected report identity or role status: {accepted}")
        if accepted.get("specificationReviewVerified") is not False or \
                accepted.get("sourceAuthorizationCorrespondenceProved") is not False:
            raise AssertionError(f"unexpected specification or authorization status: {accepted}")
        if set(accepted.get("axioms", [])) - {"propext", "Classical.choice", "Quot.sound"}:
            raise AssertionError(f"unexpected proof axioms: {accepted}")

        missing = scratch / "missing-privacy.ndjson"
        missing.write_bytes(export(PROOF_MODULE, [functional], environment, audit_tool))
        missing_result, missing_report = audit(model, missing)
        require_rejection(missing_result, missing_report, "unknown_proof")

        substituted_result, substituted_report = audit(
            model, positive, functional=privacy, privacy=functional)
        require_rejection(substituted_result, substituted_report, "wrong_obligation")

        specification = accepted["specification"]
        profile_path = ROOT / TARGET_PROFILE
        profile = json.loads(profile_path.read_text())
        if not CURRENT_TARGET.names_profile(profile):
            raise AssertionError(f"unexpected target profile identity: {profile}")
        artifacts = scratch / "ledger"
        run(["lake", "env", "lean", "--run", "NoctiumMain.lean", "compile",
             "examples/BoundedScalars.lean", "--target", TARGET_PROFILE, "--emit", "ledger",
             "--output", str(artifacts)])
        manifest = (artifacts / "noctium.json").read_bytes()
        try:
            registration = source_registration(manifest, coverage_output)
        except ValueError as error:
            parser.error(f"{OPERATION}: {error}")
        contract, entrypoint = OPERATION.split(".")
        association = json.loads(run([
            "python3", "scripts/proofs/check-source-operation-artifacts.py",
            "--artifacts", str(artifacts), "--profile", TARGET_PROFILE,
            "--profile-sha256", TARGET_PROFILE_SHA256,
            "--contract", contract, "--entrypoint", entrypoint,
        ]))
        if association["manifest"]["sha256"] != hashlib.sha256(manifest).hexdigest():
            parser.error(f"{OPERATION}: manifest_changed_during_binding")
        report = {
            **registration,
            "status": "passed",
            "reviewedModelRevision": REVIEWED_MODEL_REVISION,
            "externalModelRoots": MODEL_ROOTS,
            "scope": OPERATION,
            "policy": POLICY,
            "functionalProof": functional,
            "privacyProof": privacy,
            "operation": OPERATION,
            "operationSubjectCheckedByKernel": True,
            "targetProfile": {
                "path": TARGET_PROFILE,
                "name": profile["name"],
                "ledger": profile["ledger"],
                "zkir": profile["zkir"],
                "sha256": TARGET_PROFILE_SHA256,
            },
            "operationArtifacts": association,
            "trustedModelSha256": TRUSTED_MODEL_SHA256,
            "proofExportSha256": hashlib.sha256(positive.read_bytes()).hexdigest(),
            "byteStableAuditReport": True,
            "roleRecords": accepted["roleRecords"],
            "axioms": accepted["axioms"],
            "privacyObservation": {
                key: specification[key]
                for key in ["releasePolicy", "privacyScope", "publicObserver",
                            "publicEquivalence", "privacyDomain"]
            },
            "rejections": {
                "missingRequestedPrivacyProof": missing_report["error"],
                "substitutedProofRole": substituted_report["error"],
            },
            "specificationReviewVerified": accepted["specificationReviewVerified"],
            "sourceAuthorizationCorrespondenceProved": accepted["sourceAuthorizationCorrespondenceProved"],
            "remainingGates": accepted["remainingGates"],
            "compiledContractVerified": False,
            "constructorCoveredByTheorem": False,
        }
        print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
