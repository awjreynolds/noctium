#!/usr/bin/env python3
"""Verify the retained ScalarWitness development evidence against one replay.

The six-operation profile, SDK boundary export and K7 comparison have separate
trust anchors. This check joins their exact identities. It neither reruns a
kernel nor authenticates the compiler, host, installed verifier or ledger.
"""
import argparse
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COVERAGE = runpy.run_path(str(HERE / "sdk-operation-coverage.py"))
BOUNDARY = runpy.run_path(str(HERE / "check-sdk-boundaries.py"))
SDK = COVERAGE["SDK"]
ART = SDK["ART"]
OP = COVERAGE["OP"]
require, digest = SDK["require"], SDK["digest"]
checked = COVERAGE["VERIFY"]["checked"]
PREVIOUS_RECORD = ROOT / "docs/development/sdk-scalar-edition-v1.json"
PREVIOUS_RECORD_PIN = "9a23a916626263cc6a7f0921bd38973571ecc6be3544560c6b67fca3cb5b1438"
READ_GUARD_RECORD = ROOT / "docs/development/sdk-scalar-edition-read-guard.json"
READ_GUARD_RECORD_PIN = "7decac2df27397caf4eecb4467fcd36faccc2d25d1fea5c8c91eed560dc00a60"
UNIQUE_CONFIG_RECORD = ROOT / "docs/development/sdk-scalar-edition-unique-config.json"
UNIQUE_CONFIG_RECORD_PIN = "acbb571789612325ad8ba6dfa3814f6b42153b90af2207fa58b213603f077a19"
CELL_REPLY_RECORD = ROOT / "docs/development/sdk-scalar-edition-cell-reply.json"
CELL_REPLY_RECORD_PIN = "9ac3e2e35a436def46fefa79f0509f029218f4bce5b72db057a65367d7c4e9ed"
TRANSACTION_HOST_RECORD = ROOT / "docs/development/sdk-scalar-edition-transaction-host.json"
TRANSACTION_HOST_RECORD_PIN = "b7ce0517b0415cf90df0e139d95de0c90733b67fec8463dcdc12ae2a43cde4f3"
CALL_HOST_RECORD = ROOT / "docs/development/sdk-scalar-edition-call-host.json"
CALL_HOST_RECORD_PIN = "b41bcb5b6e06bdc71b474ed97f87a35defc72e7d38cb4c65bd2f1ed77fdc650c"
# Runtime receipts and fixed-commit rebuilds retain their original edition.
RECORD = CALL_HOST_RECORD
RECORD_PIN = CALL_HOST_RECORD_PIN
# Current compiler replay measures the generator even if its scalar output is unchanged.
PROVIDER_RECORD = ROOT / "docs/development/sdk-scalar-edition-qualified-providers.json"
PROVIDER_RECORD_PIN = "16b718d52fe98b0b173d6b8af2601dcaafceaaea0d92e3cafdc489303231cb28"
ABI_RECORD = ROOT / "docs/development/sdk-scalar-edition-abi.json"
ABI_RECORD_PIN = "6f67cfc55e00035a0e209cb18c36d13bfde4e8865266d16d30feb6183f451db2"
SOURCE_REPLAY_RECORD = ROOT / "docs/development/sdk-scalar-edition-elaboration.json"
SOURCE_REPLAY_RECORD_PIN = "76819b1224ee3699cae13e570c01061b096ef542f05da3f33c11f8984d5097f5"
CELL_FINALITY_RECORD = ROOT / "docs/development/sdk-scalar-edition-finality.json"
CELL_FINALITY_RECORD_PIN = "94a044072b49404076c94929bdf4556a9cf8ee45a4b4a23bf76ee546bc0d6649"
FINALITY_RECORD = ROOT / "docs/development/sdk-scalar-edition-map.json"
FINALITY_RECORD_PIN = "ed758c3cad12baf1ad97327f685621c9a5ed01582950ac0cae141d780a36e599"
# Keep the named-result replay pinned when the live edition advances.
NAMED_RESULT_RECORD = ROOT / "docs/development/sdk-scalar-edition-named-result.json"
NAMED_RESULT_RECORD_PIN = "d6dd03e7abccca92dccaee94fbc97c6628e0705c7c491222abefab4dc9a46b39"
CURRENT_RECORD = ROOT / "docs/development/sdk-scalar-edition-worker-reply.json"
CURRENT_RECORD_PIN = "979cdbcfac89cda620d0d0fadd678ecbe9b18d5a9a8b61809f84ae14a0d18ac2"
COMPARISON_PIN = "082d69a9fb80a63b2f6646c2e8520c8668a100196cef91f2ac2d665c468c3c23"

# These inputs supplement the four-role snapshot. Keep the driver and its
# production encoders separate from the proposition and proof export pins.
SUPPLEMENT = (
    "proofs/SDKScalarABI.lean", "proofs/SDKScalarStatement.lean",
    "proofs/SDKScalarControl.lean", "proofs/SDKScalarReconstruction.lean",
    "scripts/proofs/SDKScalarABI.lean", "scripts/proofs/SDKScalarStatement.lean",
    "scripts/proofs/SDKBoundaryEvidence.lean", "scripts/proofs/AuditObserverExport.lean",
    "Noctium/TypeScriptBinding.lean", "Noctium/Witness/Semantics.lean",
    "Noctium/Verification/ImpactDecimal.lean", "Noctium/Verification/ImpactStatementScalar.lean",
    "Noctium/Verification/ImpactCallStatement.lean", "sdk/typescript/src/binding.ts",
    "sdk/typescript/src/transaction-host.ts",
    "runtime/tests/witness_checker.rs", "runtime/src/lib.rs",
    "runtime/Cargo.lock", "lean-toolchain",
)


def artifact_identity(directory, row):
    """Remeasure production bytes, including files outside the ledger pair."""
    require(not directory.is_symlink() and directory.is_dir(), "invalid artifact directory")
    binding = OP + ".witness.json"
    control = OP + ".witness.control.json"
    pins = row["artifactSha256"]
    require(set(pins) == {"noctium.json", row["binding"], row["plan"], row["zkir"], binding, control},
            "wrong ScalarWitness artifact inventory")
    raw = {}
    for name, pin in pins.items():
        _, raw[name] = ART["safe_artifact"](directory, name, "ScalarWitness")
        require(digest(raw[name]) == pin, f"changed ScalarWitness artifact {name}")
    bound = ART["bind_operation"](directory, SDK["target"], SDK["target_pin"], row["declaration"], "claim")
    require(bound["manifest"]["sha256"] == pins["noctium.json"] and
            bound["operation"]["circuit"] == row["circuit"] and
            {a["file"]: a["sha256"] for a in bound["artifacts"]} ==
            {name: pins[name] for name in (row["plan"], row["zkir"])}, "crossed operation bytes")
    manifest = ART["strict_json"](raw["noctium.json"], "manifest")
    entry = ART["select_operation"](manifest, row["declaration"], "claim")
    files = SDK["inventory"](manifest["artifacts"], "file", "artifact")
    ts = files[row["binding"]]
    require(entry["nativeCircuitQualified"] is False and ts["role"] == "typescriptBinding" and
            type(ts["abiVersion"]) is int and ts["abiVersion"] == 1 and ts["sha256"] == pins[row["binding"]] and
            files[binding]["role"] == files[control]["role"] == "witness",
            "wrong ScalarWitness ABI or qualification")
    witness = ART["strict_json"](raw[binding], binding)
    require(ART["strict_json"](raw[control], control)["binding"].encode() == raw[binding] and
            SDK["encoded"](witness["nativeRelation"]) == SDK["encoded"](ART["strict_json"](raw[row["zkir"]], row["zkir"])),
            "different embedded witness binding or native relation")
    return {"sha256": pins, "typescriptAbiVersion": ts["abiVersion"],
            "nativeCircuitQualified": entry["nativeCircuitQualified"]}


def boundary_identity(path):
    report = checked(path, BOUNDARY["REPORT"])
    roots = json.loads(report)["evidence"]
    selected = {}
    for channel, namespace, count in (("sdk.scalar-abi", "SDKScalarABI", 9),
                                      ("sdk.scalar-statement", "SDKScalarStatement", 5)):
        names = [item["declaration"] for item in roots if item["channel"] == channel]
        require(len(names) == len(set(names)) == count and
                all(name.startswith("Noctium." + namespace + ".") for name in names),
                f"incomplete {channel} proof group")
        selected[channel] = names
    return {"reportSha256": digest(report), "modelSha256": BOUNDARY["MODEL"],
            "proofExportSha256": BOUNDARY["PROOFS"], "totalRoots": len(roots), "selectedRoots": selected}


def measure(directory, artifacts, boundaries, fixture):
    coverage = COVERAGE["review"](directory)
    row = SDK["inventory"](coverage["operations"], "operation", "SDK operation")[OP]
    profile = coverage["reports"][OP]
    roles = profile["evidence"]["roles"]
    abi, = (item for item in row["roles"] if item["role"] == "abi-witness")
    elaboration, = (item for item in row["roles"] if item["role"] == "elaboration")
    deployed_identity, = (item for item in row["roles"] if item["role"] == "deployed-identity")
    comparison = checked(fixture, COMPARISON_PIN)
    sample = json.loads(comparison)
    require(sample["operation"] == OP and sample["k"] == 7 and
            sample["callSha256"] == row["artifactSha256"][row["zkir"]] and
            sample["impactSha256"] == row["artifactSha256"][row["plan"]],
            "different ScalarWitness processor inputs")
    observations = {"sha256": digest(comparison), "k": sample["k"], "caseCount": len(sample["cases"]),
                    "statementWidth": len(sample["proofStatement"]), "changes": len(sample["changes"]),
                    "refusals": sum(change[3] is False for change in sample["changes"])}
    sources = dict(roles[0]["provenance"]["sourceSha256"])
    sources.update({name: digest(ART["safe_artifact"](ROOT, name, "source")[1]) for name in SUPPLEMENT})
    return {
        "schema": "noctium-sdk-scalar-edition", "schemaVersion": 1, "releaseApproved": False,
        "operation": OP, "entrypointIndex": row["index"], "circuit": row["circuit"],
        "target": coverage["target"], "registrySha256": coverage["registrySha256"],
        "profileSha256": profile["sha256"], "sourceSha256": sources,
        "artifacts": artifact_identity(artifacts, row),
        "proofs": {r["role"]: {k: r["provenance"][k] for k in
                               ("modelSha256", "proofExportSha256", "roleIdentitySha256")} for r in roles},
        "boundary": boundary_identity(boundaries), "processorComparison": observations,
        "abiWitness": abi,
        "elaboration": elaboration,
        "deployedIdentity": deployed_identity,
        "assurance": {r["role"]: r["status"] for r in row["roles"]},
        "openGates": [gate["name"] for gate in profile["evidence"]["gates"] if gate["status"] == "missing"],
        "scope": "Development comparison of projected SDK values, ordered witness slots and synthetic K7 statements.",
    }


def verify(directory, artifacts, boundaries, fixture):
    expected = checked(CURRENT_RECORD, CURRENT_RECORD_PIN)
    actual = measure(directory, artifacts, boundaries, fixture)
    encoded = (json.dumps(actual, sort_keys=True, indent=2) + "\n").encode()
    require(encoded == expected, "ScalarWitness edition changed, review the measured inputs")
    return encoded


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("directory", "artifacts", "boundaries", "fixture"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    try:
        sys.stdout.buffer.write(verify(**vars(args)))
    except (OSError, ValueError, KeyError, TypeError, IndexError) as error:
        print(f"ScalarWitness edition refused: {error}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
