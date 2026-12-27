#!/usr/bin/env python3
"""Check supplemental PrivateClaim ledger correspondence against an external authority."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FOUNDATION = runpy.run_path(str(HERE / "check-foundation-source-profile.py"))
ARTIFACT = runpy.run_path(str(HERE / "check-private-claim-artifacts.py"))
DEPLOYMENT = runpy.run_path(str(HERE / "check-private-claim-deployment.py"))
IDENTITY = runpy.run_path(str(HERE.parent / "compiler_identity.py"))
SOURCE = FOUNDATION["PRIVATE_CHECKER"]
OPERATION = SOURCE["OPERATION"]


def foundation_record(report_path: Path, artifacts: Path) -> dict:
    profile, raw, target = FOUNDATION["profile_data"]()
    operation = next(item for item in profile["operations"] if item["operation"] == OPERATION)
    report, data = FOUNDATION["strict_object"](report_path, "private_claim_source_report")
    checked = FOUNDATION["validate_report"](
        operation, report, data, artifacts, target, profile, ARTIFACT["digest"](raw)
    )
    return {**checked, "openFoundationRequirements": [item["name"] for item in profile["openRequirements"]]}


def source_exports(trusted: Path, toolchain: Path) -> dict:
    """Replay the narrower source export selection from isolated authority products."""
    source = trusted / "source"
    imports = os.pathsep.join(map(str, [trusted / "proof-imports", source / ".lake/build/lib/lean"]))
    env = ARTIFACT["clean_env"](toolchain, Path(imports))

    def exported(roots: list[str]) -> str:
        command = [str(toolchain / "bin/leanexport"), SOURCE["MODULE"], "--", *roots]
        result = subprocess.run(command, cwd=source, env=env, capture_output=True,
                                check=True, timeout=300)
        return ARTIFACT["digest"](result.stdout)

    namespace = SOURCE["NS"]
    return {
        "modelSha256": exported([*SOURCE["MODEL_ROOTS"], *SOURCE["OPERATION_ROOTS"], *SOURCE["AXIOMS"]]),
        "proofExportSha256": exported([namespace + ".functional", namespace + ".privacy"]),
    }


def checked_audit(audit, build, pin):
    required = (
        "retainedBytesKernelMatched", "externalAuthorityKernelMatched", "sourceFunctionalChecked",
        "sourcePrivacyChecked", "nativePrivacyChecked", "concreteBytePrivacyCompositionChecked",
        "concreteByteFunctionalPreservationChecked", "eligibleSourceCompletenessChecked",
        "reproduciblePublicBuildChecked", "exactArtifactByteBuildBindingVerified",
        "successfulValidExecutionsOnly", "hashAndNativeImplementationAgreementRequired",
        "finalBindingImplementationAgreementRequired",
    )
    disclaimed = (
        "specificationReviewVerified", "deployedIdentityAuthenticated", "compiledContractVerified",
        "privateInvocationInputsConsumed", "proofByteZeroKnowledgeProved", "bootstrapVerified",
    )
    expected_audit = {
        "status": "exact-retained-artifact-bytes-and-scoped-privacy-checked",
        "externalAuthoritySha256": pin,
        "observer": "successfulClaimPublicTranscriptV1",
        **{key: build[key] for key in ("sourceCommit", "sourceTree", "toolchainSha256")},
        **dict.fromkeys(required, True),
        **dict.fromkeys(disclaimed, False),
    }
    for key, expected_value in expected_audit.items():
        if type(audit.get(key)) is not type(expected_value) or audit[key] != expected_value:
            raise ValueError(f"incomplete_or_crossed_artifact_audit: {key}")
    if sorted(audit["axioms"]) != sorted(FOUNDATION["APPROVED_AXIOMS"]):
        raise ValueError("incomplete_or_crossed_artifact_audit: axioms")

    public_fields = ("status", "externalAuthoritySha256", "sourceCommit", "sourceTree",
                     "toolchainSha256", "observer", "axioms", *required, *disclaimed)
    return public_fields


def correspondence(record: dict, authority: dict, pin: str, audit: dict, exports: dict) -> dict:
    build = authority["build"]
    products = authority["record"]
    statement = record["statementIdentity"]
    if (record["operation"] != OPERATION or statement["policy"] != build["sourcePolicy"]
            or build["nativePolicy"] != ARTIFACT["NATIVE_POLICY"]):
        raise ValueError("crossed_operation_or_policy")
    for path, digest in record["sourceFiles"].items():
        if products["source"]["files"].get(path) != digest:
            raise ValueError(f"authority_source_mismatch:{path}")
    if exports != {key: statement[key] for key in ("modelSha256", "proofExportSha256")}:
        raise ValueError("authority_source_exports_differ_from_foundation")

    bound = record["operationArtifacts"]
    ledger = {item["file"]: item["sha256"] for item in [bound["manifest"], *bound["artifacts"]]}
    target = bound["targetProfile"]["sha256"]
    files = products["artifacts"]
    if (set(files) != set(ARTIFACT["ARTIFACTS"]) or files["target-profile.json"] != target
            or any(files.get(path) != digest for path, digest in ledger.items())):
        raise ValueError("authority_ledger_or_target_mismatch")

    public_fields = checked_audit(audit, build, pin)
    return {
        "schemaVersion": 1, "status": "supplemental-private-claim-ledger-correspondence-checked",
        "operation": OPERATION, "registry": record["registry"], "targetProfileSha256": target,
        "sourceReportSha256": record["sourceReportSha256"], "statementIdentity": statement,
        "sourceProofs": {role["role"]: role["proofDeclaration"] for role in record["proofRoles"]},
        "authoritySourceExportsMatched": True, "sourceObserver": record["privacyObservation"],
        "ledgerSha256": ledger, "auxiliaryStandaloneSha256": files["claimRelation.zkir"],
        "artifactModelSha256": products["modelSha256"], "baseProofSha256": products["baseProofSha256"],
        "certificateSha256": authority["certificateSha256"], "nativePolicy": build["nativePolicy"],
        "sourceClosureSha256": build["sourceClosureSha256"],
        "compilerProductSha256": build["compilerProductSha256"],
        "compilerDigest": IDENTITY["compiler_digest"](HERE.parents[1], build["sourceCommit"]),
        "artifactAudit": {key: audit[key] for key in public_fields},
        "openFoundationRoles": [row["role"] for row in record["assuranceRoles"] if row["status"] == "open"],
        "openFoundationRequirements": record["openFoundationRequirements"],
        "releaseApproved": False, "compiledContractVerified": False,
        "constructorCoveredByTheorem": False,
    }


def candidate_manifest(path: Path, authority: dict, pin: str) -> bytes:
    # Reconstruct every field from the external authority and the public build
    # contract. Byte equality also rejects duplicate keys and integer booleans.
    expected = {"schemaVersion": 1, "externalAuthoritySha256": pin,
                "sourceCommit": authority["build"]["sourceCommit"],
                "sourceTree": authority["build"]["sourceTree"],
                "certificateSha256": authority["certificateSha256"],
                "privateInvocationInputsConsumed": False, "compiledContractVerified": False}
    raw = DEPLOYMENT["retained"](path)
    if raw != ARTIFACT["canonical"](expected):
        raise ValueError("candidate_manifest_mismatch")
    return raw


def review(authority_path: Path, pin: str, bundle: Path, report_path: Path) -> dict:
    if not __debug__:
        raise ValueError("Python assertions required for artifact verification")
    if not isinstance(pin, str):
        raise ValueError("external_authority_pin_required")
    bundle = bundle.resolve(strict=True)
    if bundle == authority_path.parent.resolve():
        raise ValueError("separate_candidate_required")
    raw = DEPLOYMENT["retained"](authority_path, pin)
    authority = ARTIFACT["HELPERS"]["strict_json_bytes"](raw)
    ARTIFACT["check_authority_record"](authority)
    manifest = candidate_manifest(bundle / "manifest.json", authority, pin)
    record = foundation_record(report_path, bundle / "artifacts")
    scratch = HERE.parents[1] / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="private-claim-review-", dir=scratch) as temp:
        # Only pinned imports enter LEAN_PATH. Never execute candidate products.
        snapshot = DEPLOYMENT["trusted_authority_snapshot"](
            authority, raw, authority_path.parent, Path(temp) / "authority"
        )
        # verify writes audit.json. Keep that write private and ignore any previous audit.
        candidate = Path(temp) / "candidate"
        candidate.mkdir()
        (candidate / "manifest.json").write_bytes(manifest)
        for name in ("source-identity.json", "source", "products", "proof-imports",
                     "artifacts", "model.ndjson", "base-proof-closure.ndjson", "certificate.ndjson",
                     "certificate-axioms.txt", "kernel-replay.txt"):
            (candidate / name).symlink_to(bundle / name)
        audit = ARTIFACT["verify"](snapshot, pin, candidate)
        exports = source_exports(snapshot.parent, Path(authority["trustInput"]["toolchain"]["root"]))
        return correspondence(record, authority, pin, audit, exports)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--authority", type=Path, required=True)
    parser.add_argument("--authority-sha256", required=True)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--source-report", type=Path, required=True)
    args = parser.parse_args()
    try:
        result = review(args.authority, args.authority_sha256, args.bundle, args.source_report)
    except (AssertionError, KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"{OPERATION}: supplemental review rejected: {error}", file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
