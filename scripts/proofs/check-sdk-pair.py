#!/usr/bin/env python3
"""Bind the PairWitness source and decoded roles to the checked SDK inventory."""
import json
from pathlib import Path
import runpy
import sys

SCALAR = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar.py")))
SDK, PROFILE = SCALAR["SDK"], SCALAR["PROFILE"]
require, digest = SDK["require"], SDK["digest"]
MODEL = "b1e90261b536ef91a6938ab161c4ab99bf700291c807cb9a75a040de4412ada4"
PROOFS = "494b1e254d3e168a732360ff947d8bcbe5e8be9c05deb02ddf648d14d4e275a6"
OP = "TypedWitness.PairWitness.claim"
PREFIX = "Noctium.SDKPairWitnessVerification."
POLICY = PREFIX + "policy"
ROLES = [{"role": role, "proofDeclaration": PREFIX + role, "policyDeclaration": POLICY,
          "obligationDeclaration": "Noctium.Verification." + role.title() + "Obligation"}
         for role in ("functional", "privacy")]


NATIVE_MODEL = "ae1c7a5d850e125a44b2612c2394b7f93719edee928b8d47a88cb2b89463f180"
NATIVE_PROOFS = "b4c0a08e926efcdfaeec551980b3e222390c1bb57e759101779c403bb29ab364"
NATIVE_ROLES = [{"role": "native-" + role, "proofDeclaration": PREFIX + role,
                 "obligationDeclaration": PREFIX + role.title(), "policyDeclaration": PREFIX + role.title(),
                 "proposition": PREFIX + role.title()} for role in ("soundness", "completeness")]


def source_snapshot():
    return {name: digest((SDK["ROOT"] / name).read_bytes()) for name in (
        "contracts/WitnessSource.lean", "proofs/SDKPairWitnessPolicy.lean",
        "proofs/SDKPairWitnessVerification.lean", "proofs/SDKPairWitnessRelation.lean",
        "proofs/SDKPairWitnessImpact.lean", "proofs/SDKPairWitnessBridge.lean",
        "proofs/SDKPairWitnessOperation.lean")}


def profile(data, inventory, native_roles, proof_pin):
    require(proof_pin == NATIVE_PROOFS, "wrong PairWitness native proof export")
    require(digest(inventory) == SDK["registry_pin"], "wrong SDK inventory")
    registry = json.loads(inventory)
    source = next(row for row in registry["sources"] if row["source"] == "WitnessSource")
    claim = next(row for row in source["operations"] if row["operation"] == OP)
    require(data["proofExportSha256"] == PROOFS and data["operation"] == OP and data["policy"] == POLICY and
            data["trustedModelSha256"] == MODEL and data["externalModelPinChecked"] is True and
            data["sourceFunctionalChecked"] is True and data["sourcePrivacyChecked"] is True and
            data["compiledContractVerified"] is False, "wrong source role or subject")
    spec = data["specification"]
    require(spec["privacyScope"] == "successful-only-under-pinned-precondition" and
            spec["releasePolicy"] == "none", "wrong source observer")
    artifacts = {name: source["files"][name] for name in (
        claim["binding"], claim["plan"], claim["zkir"], OP + ".witness.json", OP + ".witness.control.json")}
    artifacts["noctium.json"] = source["manifestSha256"]
    sources = source_snapshot()
    require(sources["contracts/WitnessSource.lean"] == source["sourceSha256"], "changed SDK source")
    provenance = {"sourceSha256": sources, "modelSha256": MODEL,
                  "proofExportSha256": data["proofExportSha256"], "artifactSha256": artifacts,
                  "relatedEvidenceSha256": {"sdk-registry.json": digest(inventory)}}
    native = {**provenance, "modelSha256": NATIVE_MODEL, "proofExportSha256": proof_pin}
    expected = [{**role, "provenance": provenance} for role in ROLES]
    expected.extend({**role, "provenance": native} for role in NATIVE_ROLES)
    records = data["roleRecords"] + native_roles
    assumptions = PROFILE["kernel_axiom_assumptions"](records)
    assumptions.append({"kind": "model", "identity": NATIVE_MODEL, "status": "assumed",
                        "description": "Trust the Lean JSON reader and correspondence of decoded instructions and operations to Midnight.",
                        "usedBy": [role["proofDeclaration"] for role in NATIVE_ROLES]})
    gates = [
        ("source-functional", "A matching amount and true reply flag suffice and are necessary. The output is (expected, true) and total becomes expected.", None),
        ("source-privacy", "Successful source outputs and final ledger agree given equal public inputs, context and initial state.", None),
        ("fixture-identity", "The inventory pins PairWitness.claim separately from PairCallArguments.claim.", None),
        ("policy-review", "Development model pin only.", "Review the specification, admissible inputs and observer independently."),
        ("decoded-operation", "Both directions for typed private pairs, any field value as plan operand and a single prior UInt8 cell in the matched call and Impact plan.", None),
        ("processor", "Decoded Lean semantics only.", "Check the processor, synthesis and encoding against the model."),
        ("host", "Excludes failures, provider requests and replies, journals and timing.", "Check host behavior and recovery for the pair provider."),
        ("deployment", "No settlement evidence.", "Authenticate the deployed operation and receipt."),
    ]
    return PROFILE["build"](
        operation=OP, profile={"name": "midnight-ledger-10-zkir-4.0.0-rc.2", "sha256": registry["targetSha256"]},
        role_records=records, expected_roles=expected,
        provenance=provenance, assumptions=assumptions,
        gates=[{"name": name, "status": "missing" if repair else "checked",
                "evidence": evidence, "repairAction": repair} for name, evidence, repair in gates])


def main(work, output):
    data = SCALAR["source_audit"](work, ROLES, POLICY, MODEL, "pair-")
    SCALAR["source_audit"](work, ROLES, POLICY, MODEL, "pair-", swapped=True)
    inventory = SDK["report"](work / "lean-registry.json", work / "first", work / "ctor")
    require(inventory == (work / "sdk-registry.json").read_bytes(), "inventory changed during replay")
    native = SCALAR["replay_native"](work, NATIVE_MODEL, "scripts/proofs/AuditSDKPair.lean", "pair-")
    report = profile(data, inventory, *native)
    require(source_snapshot() == json.loads((work / "pair-sources.json").read_bytes()),
            "PairWitness sources changed during replay")
    output.mkdir()
    for extension, render in (("json", "render_json"), ("md", "render_markdown")):
        (output / ("proof-profile." + extension)).write_text(PROFILE[render](report), encoding="utf-8")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--snapshot":
        with Path(sys.argv[2]).open("x", encoding="utf-8") as out:
            json.dump(source_snapshot(), out, sort_keys=True)
    else:
        main(*map(Path, sys.argv[1:]))
