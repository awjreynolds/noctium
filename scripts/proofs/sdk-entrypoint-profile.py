#!/usr/bin/env python3
"""Check pinned source and native exports for SDK entrypoints."""
import json
from pathlib import Path
import runpy

SCALAR = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar.py")))
SDK, PROFILE = SCALAR["SDK"], SCALAR["PROFILE"]
require, digest = SDK["require"], SDK["digest"]


def proof_roles(prefix):
    source, native = [], []
    for role in ("functional", "privacy"):
        obligation = "Noctium.Verification." + role.title() + "Obligation"
        source.append({"role": role, "proofDeclaration": prefix + role, "policyDeclaration": prefix + "policy",
                       "obligationDeclaration": obligation, "proposition": obligation + " " + prefix + "policy"})
    for role in ("soundness", "completeness"):
        anchor = prefix + role.title()
        native.append({"role": "native-" + role, "proofDeclaration": prefix + role,
                       "policyDeclaration": anchor, "obligationDeclaration": anchor, "proposition": anchor})
    return source, native


def profile(data, inventory, native_roles, proof_pin, *, operation, prefix, model, proofs,
            native_model, native_proofs, scope, sources, artifacts, gates, premises):
    source_roles, decoded_roles = proof_roles(prefix)
    require(digest(inventory) == SDK["registry_pin"], "wrong SDK inventory")
    require(data["operation"] == operation and data["policy"] == (prefix + "policy") and data["trustedModelSha256"] == model and
            data["functionalProof"] == prefix + "functional" and data["privacyProof"] == prefix + "privacy" and
            data["proofExportSha256"] == proofs and data["externalModelPinChecked"] is True and
            data["sourceFunctionalChecked"] is True and data["sourcePrivacyChecked"] is True and
            data["specificationReviewVerified"] is False and data["sourceAuthorizationCorrespondenceProved"] is False and
            data["compiledContractVerified"] is False, "wrong SDK entrypoint source subject or proof")
    require(proof_pin == native_proofs, "wrong SDK entrypoint native proof export")
    spec = data["specification"]
    require(spec["postcondition"]["rootDeclaration"] == prefix + "postcondition" and
            spec["privacyScope"] == scope and
            spec["releasePolicy"] == "none", "wrong SDK entrypoint observer")
    registry = json.loads(inventory)
    provenance = {"sourceSha256": sources, "artifactSha256": artifacts(registry, operation, sources),
                  "modelSha256": model, "proofExportSha256": proofs,
                  "relatedEvidenceSha256": {"sdk-registry.json": digest(inventory)}}
    native = {**provenance, "modelSha256": native_model, "proofExportSha256": proof_pin}
    expected = [{**role, "provenance": provenance} for role in source_roles]
    expected.extend({**role, "provenance": native} for role in decoded_roles)
    records = data["roleRecords"] + native_roles
    assumptions = PROFILE["kernel_axiom_assumptions"](records)
    assumptions.append({"kind": "model", "identity": native_model, "status": "assumed",
                        "description": "Trust the Lean JSON reader and correspondence of decoded instructions and operations to Midnight.",
                        "usedBy": [role["proofDeclaration"] for role in decoded_roles]})
    assumptions.extend(premises)
    return PROFILE["build"](
        operation=operation, profile={"name": "midnight-ledger-10-zkir-4.0.0-rc.2", "sha256": registry["targetSha256"]},
        role_records=records, expected_roles=expected, provenance=provenance, assumptions=assumptions,
        gates=[{"name": name, "status": "missing" if repair else "checked",
                "evidence": evidence, "repairAction": repair} for name, evidence, repair in gates])


def replay(work, output, *, source_snapshot, prefix, model, native_model, export, option, profile):
    source_roles, _ = proof_roles(prefix)
    sources = json.loads((work / (export + "sources.json")).read_bytes())
    require(source_snapshot() == sources, "SDK entrypoint sources changed before replay")
    data = SCALAR["source_audit"](work, source_roles, (prefix + "policy"), model, export)
    SCALAR["source_audit"](work, source_roles, (prefix + "policy"), model, export, swapped=True)
    native = SCALAR["replay_native"](work, native_model, "scripts/proofs/AuditSDKPair.lean",
                                     export, option)
    inventory = SDK["report"](work / "lean-registry.json", work / "first", work / "ctor")
    require(inventory == (work / "sdk-registry.json").read_bytes(), "inventory changed during replay")
    report = profile(data, inventory, *native)
    require(report["roles"][0]["provenance"]["sourceSha256"] == sources, "SDK entrypoint sources changed during replay")
    output.mkdir()
    for extension, render in (("json", "render_json"), ("md", "render_markdown")):
        (output / ("proof-profile." + extension)).write_text(PROFILE[render](report), encoding="utf-8")
