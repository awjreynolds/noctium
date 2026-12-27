"""Attach a separately pinned PrivateClaim exact-byte review without closing strict gates."""
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
CHECKED = runpy.run_path(str(HERE / "verify-proof-profile.py"))["checked"]
STRICT_JSON = runpy.run_path(str(HERE / "check-source-operation-artifacts.py"))["strict_json"]
OPERATION = "PrivateClaim.claim"
HASH_AGREEMENT_FIELD = "hashAndNativeImplementationAgreementRequired"
REQUIRED = (
    "retainedBytesKernelMatched", "externalAuthorityKernelMatched", "sourceFunctionalChecked",
    "sourcePrivacyChecked", "nativePrivacyChecked", "concreteBytePrivacyCompositionChecked",
    "concreteByteFunctionalPreservationChecked", "eligibleSourceCompletenessChecked",
    "reproduciblePublicBuildChecked", "exactArtifactByteBuildBindingVerified",
    "successfulValidExecutionsOnly", HASH_AGREEMENT_FIELD,
    "finalBindingImplementationAgreementRequired",
)
LIMITS = (
    "specificationReviewVerified", "deployedIdentityAuthenticated", "compiledContractVerified",
    "privateInvocationInputsConsumed", "proofByteZeroKnowledgeProved", "bootstrapVerified",
)


def check_audit(audit, axioms):
    expected_audit = {
        "status": "exact-retained-artifact-bytes-and-scoped-privacy-checked",
        "observer": "successfulClaimPublicTranscriptV1",
        "axioms": axioms,
        **dict.fromkeys(REQUIRED, True),
        **dict.fromkeys(LIMITS, False),
    }
    for key, value in expected_audit.items():
        if type(audit.get(key)) is not type(value) or audit[key] != value:
            raise ValueError(f"PrivateClaim ledger review has an incomplete artifact audit: {key}")


def attach(rows, *, path, pin, profile, profile_sha, operation, target,
           model_sha, proof_sha, source_files, artifacts, axioms, source_report_sha=None):
    if (path is None) != (pin is None):
        raise ValueError("the PrivateClaim ledger review requires a separate reviewed digest")
    if path is None:
        return
    record = STRICT_JSON(CHECKED(path, pin), "private_claim_ledger_review")
    if not isinstance(record, dict) or not isinstance(record.get("artifactAudit"), dict):
        raise ValueError("expected PrivateClaim ledger review and artifact audit objects")
    policy = operation["policy"]
    statement = {
        "subject": policy + ".subject", "policy": policy,
        "functionalProposition": "Noctium.Verification.FunctionalObligation " + policy,
        "privacyProposition": "Noctium.Verification.PrivacyObligation " + policy,
        "sourceSha256": source_files, "modelSha256": model_sha, "proofExportSha256": proof_sha,
        "profile": profile["name"], "profileSha256": profile_sha,
    }
    registry = {
        "contract": operation["contract"], "entrypoint": operation["entrypoint"],
        "circuit": operation["circuit"], "kind": "entrypoint", "index": 0,
        "manifestSha256": artifacts["noctium.json"],
    }
    expected = {
        "schemaVersion": 1, "status": "supplemental-private-claim-ledger-correspondence-checked",
        "operation": OPERATION, "registry": registry, "statementIdentity": statement,
        "sourceProofs": {role: operation[role + "Proof"] for role in ("functional", "privacy")},
        "sourceObserver": profile["privacyObservation"], "targetProfileSha256": target["sha256"],
        "ledgerSha256": artifacts, "nativePolicy": "Noctium.PrivateClaimNativePrivacy.policy",
        "authoritySourceExportsMatched": True, "releaseApproved": False,
        "compiledContractVerified": False, "constructorCoveredByTheorem": False,
        "openFoundationRequirements": [item["name"] for item in profile["openRequirements"]],
        "openFoundationRoles": [row["role"] for row in rows
                                if row["role"] not in ("source-policy", "privacy", "artifact-bytes")],
    }
    if source_report_sha is not None:
        expected["sourceReportSha256"] = source_report_sha
    if operation["operation"] != OPERATION:
        raise ValueError("wrong Foundation operation")
    for key, value in expected.items():
        if json.dumps(record.get(key), sort_keys=True) != json.dumps(value, sort_keys=True):
            raise ValueError(f"PrivateClaim ledger review differs from the Foundation identity: {key}")
    audit = record["artifactAudit"]
    for key in ("auxiliaryStandaloneSha256", "sourceReportSha256", "compilerDigest"):
        if not isinstance(record.get(key), str) or not re.fullmatch("[0-9a-f]{64}", record[key]):
            raise ValueError(f"invalid PrivateClaim ledger review {key}")
    check_audit(audit, axioms)
    identity = {
        "operation": OPERATION, "foundationProfileSha256": profile_sha,
        "targetProfileSha256": target["sha256"], "sourceModelSha256": model_sha,
        "sourceProofExportSha256": proof_sha, "sourceFilesSha256": source_files,
        "ledgerSha256": artifacts, "sourceReportSha256": record["sourceReportSha256"],
        "auxiliaryStandaloneSha256": record["auxiliaryStandaloneSha256"],
        **{key: record.get(key) for key in ("artifactModelSha256", "baseProofSha256", "certificateSha256",
                                        "sourceClosureSha256", "compilerProductSha256")},
        **{key: audit.get(key) for key in ("externalAuthoritySha256", "toolchainSha256",
                                      "sourceCommit", "sourceTree")},
    }
    for key, size in (("sourceCommit", 40), ("sourceTree", 40), ("toolchainSha256", 64),
                      ("externalAuthoritySha256", 64), ("certificateSha256", 64),
                      ("artifactModelSha256", 64), ("baseProofSha256", 64),
                      ("sourceClosureSha256", 64), ("compilerProductSha256", 64)):
        if not isinstance(identity[key], str) or re.fullmatch(f"[0-9a-f]{{{size}}}", identity[key]) is None:
            raise ValueError(f"invalid PrivateClaim ledger identity {key}")
    for role, theorem, proposition in (
        ("native-soundness", "functional", "FunctionalPreservation"),
        ("native-completeness", "complete", "EligibleCompleteness"),
    ):
        (row,) = [row for row in rows if row["operation"] == OPERATION and row["role"] == role]
        if row["status"] != "open" or row["dischargeEvidence"] is not None:
            raise ValueError(f"PrivateClaim supplemental review belongs to the open {role} role")
        proof_declaration = "PrivateClaimArtifactCertificate." + theorem
        row["supplementaryEvidence"] = [{
            "schemaVersion": 1, "kind": "pinned-private-claim-ledger-review", "role": role,
            "recordSha256": pin, "identity": identity, "artifactAuditAxioms": axioms,
            "proofDeclaration": proof_declaration,
            "premises": [{
                "kind": "implementation-agreement",
                "origin": "Noctium.Verification.NativeRelation.HashAgreement",
                "status": "premise",
                "description": "The source evaluation context uses the native field modulus and its "
                               "Poseidon2 calls agree with the modeled hash on all scalar triples.",
                "usedBy": [proof_declaration],
                "recordPointer": f"/artifactAudit/{HASH_AGREEMENT_FIELD}",
            }],
            "proposition": "Noctium.PrivateClaimArtifacts." + proposition
                + " (Noctium.Verification.ArtifactBytes.tree PrivateClaimArtifactCertificate.planBytes)"
                + " (Noctium.Verification.ArtifactBytes.tree PrivateClaimArtifactCertificate.callBytes)",
            "executionScope": "Decoded PrivateClaim ZKIR and Impact on exact reviewed ledger bytes",
            "unmetCriterion": "Correspondence with supported native execution in the production implementation.",
        }]
