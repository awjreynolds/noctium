#!/usr/bin/env python3
"""Replay ScalarWitness source roles and bind the result to the checked SDK inventory."""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SDK = runpy.run_path(str(HERE / "check-sdk-operation-registry.py"))
PROFILE = runpy.run_path(str(HERE / "proof-profile-v1.py"))
require = SDK["require"]
digest = SDK["digest"]
MODEL = "c75beb4af6d144cc0a140ec421d7d860d136da087212febfbac892899d048193"
NATIVE_MODEL = "7c5bebde736b8bd3f83eff5f8f54d3384c5b352162a127ebedbc9db046969978"
OP = "TypedWitness.ScalarWitness.claim"
PREFIX = "Noctium.SDKScalarVerification."
POLICY = PREFIX + "policy"
ROLES = [{"role": role, "proofDeclaration": PREFIX + role, "policyDeclaration": POLICY,
          "obligationDeclaration": "Noctium.Verification." + role.title() + "Obligation"}
         for role in ("functional", "privacy")]


NATIVE_ROLES = [{"role": "native-" + role, "proofDeclaration": PREFIX + role,
                 "obligationDeclaration": PREFIX + role.title(), "policyDeclaration": PREFIX + role.title(),
                 "proposition": PREFIX + role.title()} for role in ("soundness", "completeness")]


def source_snapshot():
    return {name: digest((ROOT / name).read_bytes()) for name in (
        "contracts/WitnessSource.lean", "proofs/SDKScalarPolicy.lean", "proofs/SDKScalarSource.lean",
        "proofs/SDKScalarVerification.lean", "proofs/SDKScalarBridge.lean", "proofs/SDKScalarOperation.lean",
        "proofs/SDKScalarRelation.lean", "proofs/SDKScalarImpact.lean", "proofs/SDKScalarObserver.lean")}


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def replay_native(work, expected_model, script, prefix="", *options):
    model, proof = work / f"{prefix}native-model.ndjson", work / f"{prefix}native-proofs.ndjson"
    require(file_digest(model) == expected_model, "wrong native statement model")
    proof_pin = file_digest(proof)
    result = subprocess.run(["lake", "env", "lean", "--run", script,
                             model, proof, *options], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=600)
    require(file_digest(model) == expected_model and file_digest(proof) == proof_pin,
            "native exports changed during replay")
    return json.loads(result.stdout), proof_pin


def native_audit(work):
    return replay_native(work, NATIVE_MODEL, "scripts/proofs/AuditSDKScalar.lean")


def source_audit(work, roles, policy, model, prefix, swapped=False):
    functional, privacy = roles[::-1] if swapped else roles
    result = subprocess.run([
        sys.executable, "-B", str(HERE / "audit-source-proof.py"),
        "--model-export", str(work / f"{prefix}model.ndjson"), "--trusted-model-sha256", model,
        "--proof-export", str(work / f"{prefix}proofs.ndjson"), "--policy", policy,
        "--functional-proof", functional["proofDeclaration"],
        "--privacy-proof", privacy["proofDeclaration"],
    ], cwd=ROOT, stdout=subprocess.PIPE, check=False)
    data = json.loads(result.stdout)
    if swapped:
        require(result.returncode == 1 and "wrong_obligation" in data.get("error", ""),
                "swapped SDK source proof roles did not fail at obligation checking")
    else:
        require(result.returncode == 0, f"SDK source kernel replay failed: {data.get('error')}")
    return data


def audit(work, swapped=False):
    return source_audit(work, ROLES, POLICY, MODEL, "", swapped)


def profile(data, inventory, native_roles, proof_pin):
    require(digest(inventory) == SDK["registry_pin"], "wrong SDK inventory")
    registry = json.loads(inventory)
    source = next(row for row in registry["sources"] if row["source"] == "WitnessSource")
    claim = next(row for row in source["operations"] if row["operation"] == OP)
    require(data["operation"] == OP and data["policy"] == POLICY and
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
        ("source-functional", "Three cache reads equal one. Both lookups, result and total equal expected. Valid replies suffice.", None),
        ("source-privacy", "Successful source outputs and final ledger agree for identical public inputs, state and context. No declared release.", None),
        ("fixture-identity", "The Lean inventory pins the generated ABI and operation files.", None),
        ("policy-review", "Development model pin only.", "Independently review the specification, admitted inputs and observer."),
        ("decoded-operation", "Both directions for the checked Lean relation and Impact plan, UInt8 request, any field value as plan operand and one prior UInt8 cell.", None),
        ("processor", "No proof of Rust or upstream synthesis agreement.", "Check the processor, encoding and actual deployed verifier against this model."),
        ("host", "Excludes callback traffic, failures, timing, proof metadata and private storage.", "Qualify both hosts and their recovery observers under #98 and #2673."),
        ("deployment", "No finalized operation identity in this report.", "Authenticate the installed key and receipt under #101."),
    ]
    return PROFILE["build"](
        operation=OP, profile={"name": "midnight-ledger-10-zkir-4.0.0-rc.2", "sha256": registry["targetSha256"]},
        role_records=records, expected_roles=expected, provenance=provenance, assumptions=assumptions,
        gates=[{"name": name, "status": "missing" if repair else "checked",
                "evidence": evidence, "repairAction": repair} for name, evidence, repair in gates])


def main(work, output):
    data = audit(work)
    native = native_audit(work)
    audit(work, swapped=True)
    inventory = SDK["report"](work / "lean-registry.json", work / "first", work / "ctor")
    require(inventory == (work / "sdk-registry.json").read_bytes(), "inventory changed during replay")
    report = profile(data, inventory, *native)
    require(report["roles"][0]["provenance"]["sourceSha256"] == json.loads((work / "sources.json").read_bytes()),
            "ScalarWitness sources changed during replay")
    output.mkdir()
    for extension, render in (("json", "render_json"), ("md", "render_markdown")):
        (output / ("proof-profile." + extension)).write_text(PROFILE[render](report), encoding="utf-8")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--snapshot":
        with Path(sys.argv[2]).open("x", encoding="utf-8") as out:
            json.dump(source_snapshot(), out, sort_keys=True)
    else:
        main(*map(Path, sys.argv[1:]))
