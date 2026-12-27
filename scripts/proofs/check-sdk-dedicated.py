#!/usr/bin/env python3
"""Replay dedicated SDK obligations for caller claim inspection and initialization."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess

ENTRY = runpy.run_path(str(Path(__file__).with_name("sdk-entrypoint-profile.py")))
SDK, PROFILE = ENTRY["SDK"], ENTRY["PROFILE"]
require, digest = SDK["require"], SDK["digest"]
file_digest = ENTRY["SCALAR"]["file_digest"]
CALLER = "TypedWitness.PairCaller.forward"
INITIALIZER = "ConstructorPreflight.constructor"


def caller_sources():
    # Composition imports the complete callee proof, including its shared pair semantics.
    pair = runpy.run_path(str(Path(__file__).with_name("check-sdk-pair-arguments.py")))
    files = ["proofs/SDKPairComposition.lean"]
    files.extend(f"proofs/SDKPairCaller{suffix}.lean"
                 for suffix in ("Policy", "Verification", "Relation", "Impact", "Bridge", "Operation"))
    return {**pair["source_snapshot"](), **{name: file_digest(SDK["ROOT"] / name) for name in files}}


def initializer_sources():
    files = ["tests/ConstructorPreflight.lean", "proofs/SDKConstructorInspectPolicy.lean",
             "proofs/SDKConstructorInspectVerification.lean"]
    files.extend(f"proofs/SDKInitializer{suffix}.lean"
                 for suffix in ("Policy", "Verification", "Relation", "Bridge", "Operation"))
    return {name: file_digest(SDK["ROOT"] / name) for name in files}


def checker(prefix, export, snapshot, model, proofs, native_model, native_proofs):
    # Each source theorem names its own proposition, unlike a generic AuditPolicy.
    roles = []
    for role in ("functional", "privacy", "native-soundness", "native-completeness"):
        declaration = role.removeprefix("native-")
        anchor = prefix + declaration.title()
        roles.append({"role": role, "proofDeclaration": prefix + declaration,
                      "policyDeclaration": anchor, "obligationDeclaration": anchor, "proposition": anchor})
    return {"PREFIX": prefix, "EXPORT": export, "source_snapshot": snapshot,
            "MODEL": model, "PROOFS": proofs, "NATIVE_MODEL": native_model, "NATIVE_PROOFS": native_proofs,
            "ROLES": roles[:2], "NATIVE_ROLES": roles[2:]}


CHECKERS = {
    CALLER: checker(
        "Noctium.SDKPairCallerVerification.", "caller-", caller_sources,
        "cf21c6968b1e359a83d9befe5c73055a197bd84a7f2c129b2271ba68b10cfb10",
        "051bb939ce5c2e46bce83c32b52f4c4d42b26284707b98c52133becdfab39de1",
        "b58119bbac7e458f353f4908df610e687aeb2efd5e4531dba90b6f3b9d680e1a",
        "51dd4473a105c776cbbb2ab4adcd463fbba7d813ef2670ebc9b0367a89612b7d"),
    INITIALIZER: checker(
        "Noctium.SDKInitializerVerification.", "initializer-", initializer_sources,
        "4af2f65368a25aac16ad1649393e537b9c1df91aed88ad02db1956da59a15d73",
        "8d0d791dde56329e34ef669d863b54a72d291e604c0800cf67cca4988b169dca",
        "1e4e957051244993a806c8f2927aa606254fcf7a83942c14a14816110e6a158e",
        "00852306ca99d580fe2fe30e549efee27f9be7b3cf03a6d4adbe9d66d8574a46"),
}


def artifacts(registry, operation, sources):
    name = "WitnessSource" if operation == CALLER else "ConstructorPreflight"
    source = next(row for row in registry["sources"] if row["source"] == name)
    require(sources[f"tests/{name}.lean"] == source["sourceSha256"], "changed SDK source")
    operations = {row["operation"]: row for row in source["operations"]}
    selected = operations[operation]
    if operation == CALLER:
        require(selected["kind"] == "entrypoint" and selected["declaration"] == "TypedWitness.PairCaller"
                and selected["circuit"] == "TypedWitness.pairClaimInputs"
                and type(selected["index"]) is int and selected["index"] == 0, "wrong caller entrypoint")
        files = (selected["binding"], selected["plan"], selected["zkir"])
    else:
        # The registry pins the schema. Only inspect's plan and binding embed the initializer.
        require(selected["kind"] == "constructor" and selected["declaration"] == name
                and selected["schemaSha256"], "wrong embedded constructor")
        inspect = operations["ConstructorPreflight.inspect"]
        files = (inspect["binding"], inspect["plan"])
    return {"noctium.json": source["manifestSha256"], **{path: source["files"][path] for path in files}}


def replay_layer(work, spec, native):
    export = spec["EXPORT"]
    prefix = export + ("native-" if native else "")
    model, proofs = work / (prefix + "model.ndjson"), work / (prefix + "proofs.ndjson")
    layer = "NATIVE_" if native else ""
    pins = (spec[layer + "MODEL"], spec[layer + "PROOFS"])
    require((file_digest(model), file_digest(proofs)) == pins, f"wrong {prefix}exports")
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/proofs/AuditSDKDedicated.lean", model, proofs,
         "--" + export.rstrip("-"), "--native" if native else "--source"],
        cwd=SDK["ROOT"], check=True, timeout=600, stdout=subprocess.PIPE)
    require((file_digest(model), file_digest(proofs)) == pins, f"{prefix}exports changed during replay")
    return json.loads(result.stdout)


def gates(operation):
    if operation == CALLER:
        functional = "Claim inspection checks the route, selector and digest. The reference evaluator rejects foreign dispatch."
        privacy = "At fixed context and route, successful observations agree exactly when the disclosed digests agree. No hiding or collision resistance claim."
        identity = "The registry pins PairCaller.forward and its binding, Impact plan and circuit."
        decoded = "Both directions for the matched caller trace and typed inputs at a canonical address under HashAgrees. Excludes callee execution."
        processor = "Check synthesis, hash implementation, commitment verification and dispatch."
        host = "Check foreign call routing, callee execution and recovery on both hosts."
    else:
        functional = "A UInt16 seed initializes the sealed amount and clears spent. Overflow fails. One permitted inspect succeeds and a repeat fails."
        privacy = "Complete source outcomes agree exactly when releases agree. Success discloses the full seed. Overflow releases a common rejection."
        identity = "The registry pins the constructor schema and the inspect plan and binding. There is no separate constructor circuit."
        decoded = "Both directions for the embedded initializer on parsed seedValue input and ordered amount and spent slots."
        processor = "Check deployment encoding and initialization against the selected ledger."
        host = "Check raw input parsing, initialization and recovery on both hosts."
    return [
        ("source-functional", functional, None), ("source-privacy", privacy, None),
        ("fixture-identity", identity, None),
        ("policy-review", "Development model pin only.", "Review the admitted inputs, postcondition and observer independently."),
        ("decoded-operation", decoded, None),
        ("processor", "The model checks decoded values and order.", processor),
        ("host", "The model excludes host execution and recovery.", host),
        ("deployment", "No settlement evidence.", "Authenticate the deployed operation and receipt."),
    ]


def replay(work, output, operation):
    spec = CHECKERS[operation]
    sources = json.loads((work / (spec["EXPORT"] + "sources.json")).read_bytes())
    require(spec["source_snapshot"]() == sources, "SDK sources changed before replay")
    inventory = SDK["report"](work / "lean-registry.json", work / "first", work / "ctor")
    require(digest(inventory) == SDK["registry_pin"] and inventory == (work / "sdk-registry.json").read_bytes(),
            "wrong SDK inventory")
    registry = json.loads(inventory)
    provenance = {"sourceSha256": sources, "artifactSha256": artifacts(registry, operation, sources),
                  "modelSha256": spec["MODEL"], "proofExportSha256": spec["PROOFS"],
                  "relatedEvidenceSha256": {"sdk-registry.json": digest(inventory)}}
    native = {**provenance, "modelSha256": spec["NATIVE_MODEL"], "proofExportSha256": spec["NATIVE_PROOFS"]}
    expected = [{**role, "provenance": provenance} for role in spec["ROLES"]]
    expected.extend({**role, "provenance": native} for role in spec["NATIVE_ROLES"])
    records = replay_layer(work, spec, False) + replay_layer(work, spec, True)
    require(spec["source_snapshot"]() == sources, "SDK sources changed during replay")
    used_by = [role["proofDeclaration"] for role in spec["NATIVE_ROLES"]]
    assumptions = PROFILE["kernel_axiom_assumptions"](records)
    assumptions.append({"kind": "model", "identity": spec["NATIVE_MODEL"], "status": "assumed",
                        "description": "Trust the Lean JSON reader and correspondence of the decoded model to Midnight.",
                        "usedBy": used_by})
    if operation == CALLER:
        assumptions.append({"kind": "premise", "identity": spec["PREFIX"] + "HashAgrees", "status": "assumed",
                            "description": "The source transient hash succeeds and equals the native hash of the ordered private fields.",
                            "usedBy": used_by})
    report = PROFILE["build"](
        operation=operation, profile={"name": "midnight-ledger-10-zkir-4.0.0-rc.2", "sha256": registry["targetSha256"]},
        role_records=records, expected_roles=expected, provenance=provenance, assumptions=assumptions,
        gates=[{"name": name, "status": "missing" if repair else "checked",
                "evidence": evidence, "repairAction": repair} for name, evidence, repair in gates(operation)])
    output.mkdir()
    for extension, render in (("json", "render_json"), ("md", "render_markdown")):
        (output / ("proof-profile." + extension)).write_text(PROFILE[render](report), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--caller", dest="operation", action="store_const", const=CALLER)
    choice.add_argument("--initializer", dest="operation", action="store_const", const=INITIALIZER)
    parser.add_argument("--snapshot", type=Path)
    parser.add_argument("paths", type=Path, nargs="*")
    args = parser.parse_args()
    if args.snapshot and not args.paths:
        sources = CHECKERS[args.operation]["source_snapshot"]()
        with args.snapshot.open("x", encoding="utf-8") as out:
            json.dump(sources, out, sort_keys=True)
    elif not args.snapshot and len(args.paths) == 2:
        replay(args.paths[0].resolve(), args.paths[1], args.operation)
    else:
        parser.error("expected --snapshot FILE or WORK OUTPUT")


if __name__ == "__main__":
    main()
