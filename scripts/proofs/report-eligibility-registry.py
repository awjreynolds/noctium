#!/usr/bin/env python3
"""Join a fresh local export audit and compiler emission for one registry operation.

Run inside the workbench after audit-source-proof.py. This adapter checks the
association and scope of its inputs. It does not authenticate the audit producer.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import runpy
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GATE = runpy.run_path(str(HERE / "check-foundation-source-profile.py"))
SOURCE = GATE["PRIVATE_CHECKER"]
ARTIFACT = GATE["ARTIFACT_CHECKER"]
PROFILE = SOURCE["PROFILE_V1"]
retained_file = runpy.run_path(str(HERE / "audit-source-proof.py"))["retained_file"]
require, sha = ARTIFACT["require"], ARTIFACT["sha256"]
NS = "Noctium.EligibilityRegistryVerification"
OP = "EligibilityRegistry.authorize"
SELECTED = {"operation": OP, "contract": "EligibilityRegistry", "entrypoint": "authorize",
            "policy": f"{NS}.policy", "functionalProof": f"{NS}.functional", "privacyProof": f"{NS}.privacy"}
OPERATIONS = [("EligibilityRegistry", 0, "authorize"), ("EscrowVault", 0, "release")]
LINKED_VAULT_GATE = {
    "name": "linked-vault-source-roles", "status": "missing",
    "evidence": (
        "In `examples/EligibilityEscrowComposition.lean`, `EscrowVault.release` claims "
        "`EligibilityRegistry.authorize` before payout. "
        "`Noctium.EligibilityEscrowCompositionProof.vault_cannot_run_alone` in "
        "`proofs/EligibilityEscrowComposition.lean` rules out any successful `vault.run` result "
        "in the single-contract evaluator. The standalone `EligibilityEscrow.release` source roles "
        "cover a different contract. See `scripts/proofs/replay-eligibility-escrow-composition.sh` "
        "for the separate composition replay."
    ),
    "repairAction": (
        "Independently review and replay functional and privacy obligations for the "
        "ordered registry and vault calls under host authentication and atomic settlement."
    ),
}
FILES = ("examples/EligibilityEscrowComposition.lean", "proofs/EligibilityEscrowComposition.lean",
         "proofs/EligibilityRegistryVerification.lean", "proofs/EligibilityRegistryPrivacy.lean",
         "proofs/EligibilityRegistryIdentity.lean", "proofs/EligibilityRegistryRelation.lean",
         "proofs/EligibilityRegistryImpact.lean", "proofs/EligibilityRegistryOperation.lean",
         "scripts/proofs/EligibilityRegistryCheck.lean", "scripts/proofs/check-eligibility-registry-native.sh")


def check_registration(work: Path, operations: list[tuple[str, int, str]]) -> dict:
    require(operations == OPERATIONS, "escrow_emitted_entrypoint_mismatch")
    reports = SOURCE["coverage_rows"]((work / "coverage.log").read_text())
    coverage = ARTIFACT["named_inventory"](reports, "contract", "escrow_coverage")
    require(coverage.keys() == {contract for contract, _, _ in operations}, "escrow_coverage_contract_mismatch")
    SOURCE["validate_selected_registration"](SELECTED, operations[:1], [coverage[SELECTED["contract"]]])
    vault, index, entrypoint = operations[1]
    missing = ["functional", "privacy"]
    expected = {
        "schemaVersion": 1, "kind": "source-proof-coverage", "contract": vault, "status": "incomplete",
        "binding": SOURCE["COVERAGE_BINDING"], "invalidRegistrations": [], "sourceProofsRechecked": True,
        "nativeVerification": False, "deployedVerification": False,
        "entrypoints": [{"index": index, "entrypoint": entrypoint, "status": "incomplete",
                         "policyPairing": "incomplete", "compatiblePolicyPairs": [],
                         "mismatchedPolicyPairs": [], "missingRoles": missing, "ambiguousRoles": [],
                         "roles": [dict(role=role, status="missing", duplicateRegistrationCount=0,
                                        registrations=[]) for role in missing]}],
    }
    require(GATE["stable_json"](coverage[vault]) == GATE["stable_json"](expected), "vault_coverage_mismatch")
    return coverage


def check_audit(work: Path, pin: str) -> tuple[dict, bytes, list]:
    audit, raw = GATE["strict_object"](work / "audit.json", "audit")
    require(all(audit[key] == SELECTED[key] for key in ("operation", "policy", "functionalProof", "privacyProof")),
            "registry_operation_or_role_mismatch")
    require(audit["status"] == "source-functional-and-scoped-privacy-checked"
            and all(audit[key] is True for key in ("sourceFunctionalChecked", "sourcePrivacyChecked",
                                                   "externalModelPinChecked"))
            and all(audit[key] is False for key in ("compiledContractVerified", "specificationReviewVerified",
                                                    "sourceAuthorizationCorrespondenceProved"))
            and audit["remainingGates"] == GATE["REMAINING_GATES"], "registry_audit_scope_mismatch")
    require(pin == audit["trustedModelSha256"] == sha(retained_file(work / "model.ndjson")), "model_pin_mismatch")
    require(audit["proofExportSha256"] == sha(retained_file(work / "proofs.ndjson")), "proof_export_mismatch")
    observer = GATE["strict_object"](GATE["PROFILE_PATH"], "source_profile")[0]["privacyObservation"]
    require(all(audit["specification"][key] == value for key, value in observer.items()),
            "registry_privacy_scope_mismatch")
    roles = GATE["validate_role_records"](OP, audit, GATE["expected_roles"](SELECTED))
    log = (work / "axioms.log").read_text()
    for role in roles:
        proof = role["proofDeclaration"]
        require(log.count(f"'{proof}' depends on axioms:") == 1
                and SOURCE["direct_axioms"](log, proof) == role["axioms"], "registry_axiom_mismatch")
    return audit, raw, roles


RECEIPT = ROOT / "docs/development/eligibility-escrow-funded-receipt.json"
RECEIPT_SHA256 = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("bounded")["eligibility-escrow-funded-receipt"]


def funded_reference(path: Path, registry: dict, vault: dict) -> tuple[str, dict]:
    receipt, raw = GATE["strict_object"](path, "reference")
    # Pin the complete historical record, including finality and post-call replay results.
    require(sha(raw) == RECEIPT_SHA256, "funded_receipt_mismatch")
    require(registry["manifest"] == vault["manifest"] and
            registry["targetProfile"]["name"] == vault["targetProfile"]["name"] == receipt["chain"]["profile"],
            "funded_emission_mismatch")
    related = {path.name: RECEIPT_SHA256}
    for role, operation in (("registry", registry), ("vault", vault)):
        reference = receipt["bundles"][role]
        require({item["role"]: item["sha256"] for item in operation["artifacts"]} ==
                {"impact": reference["impactSha256"], "zkir": reference["circuitSha256"]},
                f"{role}_artifact_mismatch")
        related[f"{role}Statement"] = receipt["leanVerifiedStatements"][role]["sha256"]
    for item in vault["artifacts"]:
        related[item["file"]] = item["sha256"]
    revision = receipt["bundles"]["registry"]["compilerRevision"]
    statements = receipt["leanVerifiedStatements"]
    evidence = (f"Both emitted plans and circuits match the pinned localnet receipt at height "
                f"{receipt['finalizedHeight']} from compiler revision {revision}. The receipt records "
                f"{statements['registry']['fields']} registry and {statements['vault']['fields']} vault "
                "fields. This comparison does not replay proofs or verify ledger finality.")
    return evidence, related


def bind(directory: Path) -> tuple[dict, list[tuple[str, int, str]], str, dict]:
    bound = ARTIFACT["bind_operation"](directory, SOURCE["TARGET"], SOURCE["TARGET_PROFILE_SHA256"],
                                       SELECTED["contract"], SELECTED["entrypoint"])
    manifest, raw = GATE["strict_object"](directory / "noctium.json", "manifest")
    entries = SOURCE["expected_source_operations"](manifest)
    require(sha(raw) == bound["manifest"]["sha256"] and bound["operation"]["circuit"] == "authorizeEligibility",
            "registry_selection_mismatch")
    vault = ARTIFACT["bind_operation"](directory, SOURCE["TARGET"], SOURCE["TARGET_PROFILE_SHA256"],
                                       "EscrowVault", "release")
    evidence, related = funded_reference(RECEIPT, bound, vault)
    return bound, entries, evidence, related


def build(work: Path, pin: str) -> dict:
    audit, raw, roles = check_audit(work, pin)
    bound, entries, evidence, related = bind(work / "artifacts")
    coverage = check_registration(work, entries)
    result = subprocess.run(["bash", str(HERE / "check-eligibility-registry-native.sh"),
                             str(work.resolve())], cwd=ROOT, stdout=subprocess.PIPE, check=False)
    require(result.returncode == 0 and result.stdout.splitlines() == [
        b"EligibilityRegistry.authorize: 28 instructions, 12 operations, 12 mutations rejected"
    ], "registry_native_certificate_failed")
    proofs = [role["proofDeclaration"] for role in roles]
    assumptions = PROFILE["kernel_axiom_assumptions"](roles) + [
        dict(kind="source-model", identity=pin, status="digest-matched", usedBy=proofs,
             description="The caller supplied the model digest. Independent review is open."),
        dict(kind="source-oracle", identity="EvalContext.poseidon2", status="assumed", usedBy=proofs,
             description="The source model uses an oracle for domain 17, credential and beneficiary."),
        dict(kind="source-privacy-observer", identity=audit["specification"]["privacyScope"],
             status="scoped", usedBy=[SELECTED["privacyProof"]],
             description="For admissible successful calls with equal public inputs, state and context, "
                         "outputs and final state agree. No releases. Failures are excluded."),
    ]
    checked = {"source-functional": "The export audit checked the registry transition and replay rejection.",
               "source-privacy": "The export audit checked the successful-only source privacy obligation.",
               "source-entrypoint-inventory": "Lean coverage matches both emitted entrypoints at index 0. "
                   "EscrowVault.release has neither source proof role in this coverage report.",
               "artifact-identity": "The selected registry plan and relation match the emitted manifest and reference.",
               "funded-receipt-reference": evidence,
               "registry-preservation": "Local Lean replay checked soundness, completeness and replay "
                   "rejection for 28 instructions and 12 Impact operations. Assumes canonical scalar "
                   "inputs, a three-cell ledger representation and agreement of the hash oracles."}
    missing = {"independent-model-review": "Independently rebuild and authenticate the registry model export.",
               "independent-policy-review": "Review the precondition, oracle, authorization policy and privacy scope.",
               "native-semantics": "Qualify the Rust execution against the modeled circuit and ledger semantics.",
               "host-abi": "Check host encodings, witness layout and state correspondence.",
               "finalized-ledger": "Bind this audit to a verified deployment identity and finalized receipt.",
               "whole-compiler": "Prove preservation for the compiler build producing these artifacts."}
    return PROFILE["build"](
        operation=OP, profile={key: bound["targetProfile"][key] for key in ("name", "sha256")},
        role_records=audit["roleRecords"], expected_roles=roles, assumptions=assumptions,
        provenance={"sourceSha256": {name: sha((ROOT / name).read_bytes()) for name in FILES},
                    "modelSha256": pin, "proofExportSha256": audit["proofExportSha256"],
                    "artifactSha256": {x["file"]: x["sha256"] for x in [bound["manifest"], *bound["artifacts"]]},
                    "relatedEvidenceSha256": {**related, "audit.json": sha(raw),
                                              "registryCoverage": sha(GATE["stable_json"](
                                                  coverage[SELECTED["contract"]]).encode()),
                                              "vaultCoverage": sha(GATE["stable_json"](
                                                  coverage["EscrowVault"]).encode())}},
        gates=[dict(name=name, status="checked", evidence=evidence, repairAction=None)
               for name, evidence in checked.items()] + [LINKED_VAULT_GATE] +
              [dict(name=name, status="missing", evidence="Outside the selected source audit.", repairAction=action)
               for name, action in missing.items()])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--trusted-model-sha256", required=True)
    args = parser.parse_args()
    try:
        report = build(args.work, args.trusted_model_sha256)
        outputs = {"proof-profile.json": PROFILE["render_json"](report),
                   "proof-profile.md": PROFILE["render_markdown"](report)}
        require(not any((args.work / name).exists() for name in outputs), "profile_output_exists")
        for name, text in outputs.items():
            with (args.work / name).open("x", encoding="utf-8") as stream:
                stream.write(text)
    except (OSError, ValueError, KeyError, TypeError, AssertionError) as error:
        parser.exit(1, f"{OP}: {error}\n")


if __name__ == "__main__":
    main()
