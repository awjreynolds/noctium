#!/usr/bin/env python3
"""Audit the source and decoded operation of TypedWitness.PairCallArguments.claim."""
import json
from pathlib import Path
import runpy
import sys

SCALAR = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar.py")))
SDK, PROFILE = SCALAR["SDK"], SCALAR["PROFILE"]
require, digest = SDK["require"], SDK["digest"]
OP = "TypedWitness.PairCallArguments.claim"
PREFIX = "Noctium.SDKPairArgumentsVerification."
POLICY = PREFIX + "policy"
EXPORT = "pair-arguments-"
MODEL = "14ef3e7a24110d662ff2bb6084ff1a8c8ea518084d3f5ae2201d4c2af9bb5fa4"
PROOFS = "5d0ab07f0732b5a2f430aebc2962296833079259199ea3e85c5f331dfc972840"
NATIVE_MODEL = "02cac7d2b1cdbed8bbce38509150a83aa150ef22e1286f0d1bdc342c22fb8d14"
NATIVE_PROOFS = "df9339c66821c5d775694fc64f2cb41b152e1d5bd6d04a77f76bcf91b4c6ba91"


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


ROLES, NATIVE_ROLES = proof_roles(PREFIX)


def source_snapshot():
    # The two entrypoints share the pair circuit, types and instruction semantics.
    files = ["tests/WitnessSource.lean"]
    for module in ("SDKPairWitness", "SDKPairArguments"):
        files.extend(f"proofs/{module}{suffix}.lean" for suffix in ("Policy", "Verification", "Relation", "Impact"))
    files.extend(("proofs/SDKPairArgumentsBridge.lean", "proofs/SDKPairArgumentsOperation.lean"))
    return {name: digest((SDK["ROOT"] / name).read_bytes()) for name in files}


def operation_artifacts(registry, operation, sources):
    source = next(row for row in registry["sources"] if row["source"] == "WitnessSource")
    require(sources["tests/WitnessSource.lean"] == source["sourceSha256"], "changed SDK source")
    # A circuit match alone also selects PairWitness, which lacks the committed ABI.
    claim = next(row for row in source["operations"] if row["operation"] == operation)
    require(claim["kind"] == "entrypoint" and claim["declaration"] + ".claim" == operation and
            claim["index"] == 0, "wrong SDK entrypoint")
    names = (claim["binding"], claim["plan"], claim["zkir"],
             operation + ".witness.json", operation + ".witness.control.json")
    return {"noctium.json": source["manifestSha256"], **{name: source["files"][name] for name in names}}


def profile(data, inventory, native_roles, proof_pin):
    require(digest(inventory) == SDK["registry_pin"], "wrong SDK inventory")
    require(data["operation"] == OP and data["policy"] == POLICY and data["trustedModelSha256"] == MODEL and
            data["functionalProof"] == PREFIX + "functional" and data["privacyProof"] == PREFIX + "privacy" and
            data["proofExportSha256"] == PROOFS and data["externalModelPinChecked"] is True and
            data["sourceFunctionalChecked"] is True and data["sourcePrivacyChecked"] is True and
            data["specificationReviewVerified"] is False and data["sourceAuthorizationCorrespondenceProved"] is False and
            data["compiledContractVerified"] is False, "wrong PairCallArguments source subject or proof")
    require(proof_pin == NATIVE_PROOFS, "wrong PairCallArguments native proof export")
    spec = data["specification"]
    require(spec["postcondition"]["rootDeclaration"] == PREFIX + "postcondition" and
            spec["privacyScope"] == "successful-only-under-pinned-precondition" and
            spec["releasePolicy"] == "none", "wrong PairCallArguments observer")
    registry = json.loads(inventory)
    sources = source_snapshot()
    provenance = {"sourceSha256": sources, "artifactSha256": operation_artifacts(registry, OP, sources),
                  "modelSha256": MODEL, "proofExportSha256": PROOFS,
                  "relatedEvidenceSha256": {"sdk-registry.json": digest(inventory)}}
    native = {**provenance, "modelSha256": NATIVE_MODEL, "proofExportSha256": proof_pin}
    expected = [{**role, "provenance": provenance} for role in ROLES]
    expected.extend({**role, "provenance": native} for role in NATIVE_ROLES)
    records = data["roleRecords"] + native_roles
    assumptions = PROFILE["kernel_axiom_assumptions"](records)
    assumptions.append({"kind": "model", "identity": NATIVE_MODEL, "status": "assumed",
                        "description": "Trust the Lean JSON reader and correspondence of decoded instructions and operations to Midnight.",
                        "usedBy": [role["proofDeclaration"] for role in NATIVE_ROLES]})
    assumptions.append({"kind": "premise", "identity": PREFIX + "HeaderMatches", "status": "assumed",
                        "description": "Soundness requires the caller to bind the header values to the selected source arguments in order.",
                        "usedBy": [PREFIX + "soundness"]})
    gates = [
        ("source-functional", "The reply amount must match expected and the flag must be true. The call selects the request amount then flag, returns expected as UInt8 and writes expected to total.", None),
        ("source-privacy", "Successful calls agree on source outputs and final ledger for the same public input, context and initial ledger. The observer excludes call arguments and commitments.", None),
        ("fixture-identity", "The registry identifies PairCallArguments.claim by declaration, entrypoint and artifact hashes.", None),
        ("policy-review", "Development model pin only.", "Review the admitted inputs, postcondition and observer independently."),
        ("decoded-operation", "Both directions for the matched call and Impact plan with a typed request and reply, aligned argument header, UInt8 return and a single prior cell.", None),
        ("processor", "The model checks decoded values and order.", "Check synthesis, encoding, commitment computation and caller linkage."),
        ("host", "Excludes provider traffic, failures, journals, timing and proofs.", "Check the pair provider and recovery behavior on both hosts."),
        ("deployment", "No settlement evidence.", "Authenticate the deployed operation and receipt."),
    ]
    return PROFILE["build"](
        operation=OP, profile={"name": "midnight-ledger-9-zkir-3.2.1", "sha256": registry["targetSha256"]},
        role_records=records, expected_roles=expected, provenance=provenance, assumptions=assumptions,
        gates=[{"name": name, "status": "missing" if repair else "checked",
                "evidence": evidence, "repairAction": repair} for name, evidence, repair in gates])


def main(work, output):
    sources = json.loads((work / (EXPORT + "sources.json")).read_bytes())
    require(source_snapshot() == sources, "PairCallArguments sources changed before replay")
    data = SCALAR["source_audit"](work, ROLES, POLICY, MODEL, EXPORT)
    SCALAR["source_audit"](work, ROLES, POLICY, MODEL, EXPORT, swapped=True)
    native = SCALAR["replay_native"](work, NATIVE_MODEL, "scripts/proofs/AuditSDKPair.lean",
                                     EXPORT, "--pair-arguments")
    inventory = SDK["report"](work / "lean-registry.json", work / "first", work / "ctor")
    require(inventory == (work / "sdk-registry.json").read_bytes(), "inventory changed during replay")
    report = profile(data, inventory, *native)
    require(report["roles"][0]["provenance"]["sourceSha256"] == sources, "PairCallArguments sources changed during replay")
    output.mkdir()
    for extension, render in (("json", "render_json"), ("md", "render_markdown")):
        (output / ("proof-profile." + extension)).write_text(PROFILE[render](report), encoding="utf-8")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--snapshot":
        with Path(sys.argv[2]).open("x", encoding="utf-8") as out:
            json.dump(source_snapshot(), out, sort_keys=True)
    else:
        main(*map(Path, sys.argv[1:]))
