#!/usr/bin/env python3
"""Verify the retained ScalarWitness development evidence against one replay.

The six-operation profile, SDK boundary export and processor comparison have
separate trust anchors. This check joins their exact identities. An edition names
the commit, compiler and target of the checkout that measured it. A later replay
may have another commit, but every other value must be the same. No native run is
part of an edition, because every run already names the edition it used. The check
neither reruns a kernel nor authenticates the compiler, host, installed verifier or
ledger. With --write it measures the same inputs and writes them as a new edition.
Commit all source changes first. Review the new file, then name it in
CURRENT_RECORD with the printed digest.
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
DEPLOYED = COVERAGE["SCALAR_FINALIZED"]
NAMED = COVERAGE["CONFORMANCE"]["NAMED"]
CURRENT_RECORD = ROOT / "docs/development/sdk-scalar-edition-bigbang-19.json"
RECORDS = runpy.run_path(str(ROOT / "scripts/record_pins.py"))
CURRENT_RECORD_PIN = RECORDS["load"]("sdk-edition", (CURRENT_RECORD.relative_to(ROOT).as_posix(),))[
    CURRENT_RECORD.relative_to(ROOT).as_posix()]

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
    "runtime/src/amounts.rs",
    "runtime/src/call_inputs.rs",
    "runtime/src/environment.rs",
    "runtime/src/expression.rs",
    "runtime/src/expression/evaluate.rs",
    "runtime/src/impact_widths.rs",
    "runtime/src/ledger_schema.rs",
    "runtime/src/ledger_schema/collections.rs",
    "runtime/src/ledger_schema/key_codec.rs",
    "runtime/src/ledger_schema/operations.rs",
    "runtime/src/ledger_schema/paths.rs",
    "runtime/src/ledger_schema/record_values.rs",
    "runtime/src/ledger_schema/records.rs",
    "runtime/src/ledger_schema/trees.rs",
    "runtime/src/ledger_schema/writes.rs",
    "runtime/src/native_state.rs",
    "runtime/src/native_state/create.rs",
    "runtime/src/native_state/read.rs",
    "runtime/src/opaque_bytes_codec_tests.rs",
    "runtime/src/packed_return_view_tests.rs",
    "runtime/src/plan.rs",
    "runtime/src/plan/constructor.rs",
    "runtime/src/plan/continuation.rs",
    "runtime/src/plan/diagnostics.rs",
    "runtime/src/preparation.rs",
    "runtime/src/preparation/cursor.rs",
    "runtime/src/preparation/cursor/advance.rs",
    "runtime/src/preparation/cursor/context.rs",
    "runtime/src/preparation/cursor/counters.rs",
    "runtime/src/preparation/cursor/driver.rs",
    "runtime/src/preparation/cursor/finish.rs",
    "runtime/src/preparation/cursor/inactive.rs",
    "runtime/src/preparation/cursor/lists.rs",
    "runtime/src/preparation/cursor/maps.rs",
    "runtime/src/preparation/cursor/merkle.rs",
    "runtime/src/preparation/cursor/reads.rs",
    "runtime/src/preparation/cursor/records.rs",
    "runtime/src/preparation/cursor/records.txt",
    "runtime/src/preparation/cursor/stack.rs",
    "runtime/src/preparation/cursor/tokens.rs",
    "runtime/src/preparation/ops.rs",
    "runtime/src/preparation/probe.rs",
    "runtime/src/preparation/reads.rs",
    "runtime/src/primitives.rs",
    "runtime/src/private_config.rs",
    "runtime/src/private_config_tests.rs",
    "runtime/src/return_views.rs",
    "runtime/src/shared_binding_tests.rs",
    "runtime/src/shielded_claim_tests.rs",
    "runtime/src/stored_number_width_tests.rs",
    "runtime/src/value.rs",
    "runtime/src/value/encoding.rs",
    "runtime/src/value/unsigned.rs",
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


def bundle_identity(rows, coverage):
    """Name the bundle that every run of this edition must use."""
    build = DEPLOYED["identity"](rows, coverage["target"], coverage["registrySha256"])
    return {"manifestSha256": build["bundleManifestSha256"], "verifierKeySha256": build["verifierKeySha256"],
            "parametersSha256": build["parametersSha256"]}


def comparison_identity(path, row, verifier):
    """Join a proved statement to its circuit, its plan and the verifier key of the bundle."""
    _, raw = ART["safe_artifact"](path.parent, path.name, "processor comparison")
    sample = ART["strict_json"](raw, "processor comparison")
    require(sample["operation"] == OP and
            sample["callSha256"] == row["artifactSha256"][row["zkir"]] and
            sample["impactSha256"] == row["artifactSha256"][row["plan"]],
            "different ScalarWitness processor inputs")
    require(type(sample["k"]) is int and sample["k"] > 0 and sample["verifierKeySha256"] == verifier,
            "different ScalarWitness verifier key")
    return {"sha256": digest(raw), "k": sample["k"], "caseCount": len(sample["cases"]),
            "statementWidth": len(sample["proofStatement"]), "changes": len(sample["changes"]),
            "refusals": sum(change[3] is False for change in sample["changes"])}


def measure(directory, artifacts, boundaries, fixture):
    coverage = COVERAGE["review"](directory)
    rows = SDK["inventory"](coverage["operations"], "operation", "SDK operation")
    row = rows[OP]
    profile = coverage["reports"][OP]
    roles = profile["evidence"]["roles"]
    abi, = (item for item in row["roles"] if item["role"] == "abi-witness")
    elaboration, = (item for item in row["roles"] if item["role"] == "elaboration")
    bundle = bundle_identity(rows, coverage)
    observations = comparison_identity(fixture, row, bundle["verifierKeySha256"])
    sources = dict(roles[0]["provenance"]["sourceSha256"])
    sources.update({name: digest(ART["safe_artifact"](ROOT, name, "source")[1]) for name in SUPPLEMENT})
    return {
        "schema": "noctium-sdk-scalar-edition", "schemaVersion": 2, "releaseApproved": False,
        "operation": OP, "entrypointIndex": row["index"], "circuit": row["circuit"],
        "target": coverage["target"], "registrySha256": coverage["registrySha256"],
        "profileSha256": profile["sha256"], "sourceSha256": sources,
        "artifacts": artifact_identity(artifacts, row),
        "proofs": {r["role"]: {k: r["provenance"][k] for k in
                               ("modelSha256", "proofExportSha256", "roleIdentitySha256")} for r in roles},
        "boundary": boundary_identity(boundaries), "processorComparison": observations,
        "abiWitness": abi,
        "elaboration": elaboration,
        "bundle": bundle,
        "assurance": {r["role"]: r["status"] for r in row["roles"] if r["role"] != "deployed-identity"},
        "openGates": [gate["name"] for gate in profile["evidence"]["gates"] if gate["status"] == "missing"],
        "scope": "Development comparison of projected SDK values, ordered witness slots and synthetic "
                 f"K{observations['k']} statements.",
    }


def compare_earlier(edition, earlier):
    """Require the same key from an earlier edition of this circuit and target, if it is one."""
    circuit = OP + ".zkir"
    if (earlier["target"] != edition["target"]
            or earlier["artifacts"]["sha256"][circuit] != edition["artifacts"]["sha256"][circuit]):
        return False
    before, after = ({**item["bundle"], "k": item["processorComparison"]["k"]} for item in (earlier, edition))
    require(all(before[key] == after[key] for key in ("verifierKeySha256", "k", "parametersSha256")),
            "different key for the circuit of the earlier ScalarWitness edition")
    return True


def encode(edition):
    return (json.dumps(edition, sort_keys=True, indent=2) + "\n").encode()


def write(destination, *inputs):
    """Write the measured edition to a new file, return its digest and whether an earlier one was compared."""
    run = NAMED["committed_identity"](SDK["ROOT"])
    edition = {**measure(*inputs), **run}
    require(NAMED["committed_identity"](SDK["ROOT"]) == run, "the checkout changed during the measurement")
    compared = compare_earlier(edition, json.loads(checked(CURRENT_RECORD, CURRENT_RECORD_PIN)))
    encoded = encode(edition)
    with destination.open("xb") as stream:
        stream.write(encoded)
    return {"record": str(destination), "sha256": digest(encoded), "comparedWithEarlier": compared}


def verify(directory, artifacts, boundaries, fixture):
    expected = checked(CURRENT_RECORD, CURRENT_RECORD_PIN)
    record = json.loads(expected)
    run = NAMED["run_identity"](CURRENT_RECORD, record, SDK["ROOT"])
    NAMED["same_compiler"](CURRENT_RECORD, record, NAMED["identity"](SDK["ROOT"])["compilerDigest"])
    encoded = encode({**measure(directory, artifacts, boundaries, fixture), **run})
    require(encoded == expected, "ScalarWitness edition changed, review the measured inputs")
    return encoded


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("directory", "artifacts", "boundaries", "fixture"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--write", type=Path, metavar="NEW_RECORD",
                        help="write the measured edition here instead of comparing it")
    args = parser.parse_args()
    inputs = (args.directory, args.artifacts, args.boundaries, args.fixture)
    try:
        if args.write:
            print(json.dumps(write(args.write, *inputs)))
        else:
            sys.stdout.buffer.write(verify(*inputs))
    except (OSError, ValueError, KeyError, TypeError, IndexError) as error:
        print(f"ScalarWitness edition refused: {error}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
