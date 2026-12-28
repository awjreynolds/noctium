#!/usr/bin/env python3
"""Audit the source and decoded operation of TypedWitness.PairCallArguments.claim."""
import json
from pathlib import Path
import runpy
import sys

ENTRY = runpy.run_path(str(Path(__file__).with_name("sdk-entrypoint-profile.py")))
SDK, require, digest = ENTRY["SDK"], ENTRY["require"], ENTRY["digest"]
OP = "TypedWitness.PairCallArguments.claim"
PREFIX = "Noctium.SDKPairArgumentsVerification."
POLICY = PREFIX + "policy"
EXPORT = "pair-arguments-"
MODEL = "8bc45b2274094168c90565be38c350961dde03f2456012f9f6017558ca94287b"
PROOFS = "37d382aa886e58d36e56e2f7a050bcb959ae8470e5c59fe96f650c6d2eeb3036"
NATIVE_MODEL = "24c63d0ad4558dd9ffb9ad287beb853e8e67cbc2846326e5f29c9e698801ad0a"
NATIVE_PROOFS = "b467cdf9588d7a7d0fdf836e7585d2d92474ff51cfd0aea30cf4a1846e918e05"
ROLES, NATIVE_ROLES = ENTRY["proof_roles"](PREFIX)


def source_snapshot():
    # The two entrypoints share the pair circuit, types and instruction semantics.
    files = ["contracts/WitnessSource.lean"]
    for module in ("SDKPairWitness", "SDKPairArguments"):
        files.extend(f"proofs/{module}{suffix}.lean" for suffix in ("Policy", "Verification", "Relation", "Impact"))
    files.extend(("proofs/SDKPairArgumentsBridge.lean", "proofs/SDKPairArgumentsOperation.lean"))
    return {name: digest((SDK["ROOT"] / name).read_bytes()) for name in files}


def operation_artifacts(registry, operation, sources):
    source = next(row for row in registry["sources"] if row["source"] == "WitnessSource")
    require(sources["contracts/WitnessSource.lean"] == source["sourceSha256"], "changed SDK source")
    # A circuit match alone also selects PairWitness, which lacks the committed ABI.
    claim = next(row for row in source["operations"] if row["operation"] == operation)
    require(claim["kind"] == "entrypoint" and claim["declaration"] + ".claim" == operation and
            claim["index"] == 0, "wrong SDK entrypoint")
    names = (claim["binding"], claim["plan"], claim["zkir"],
             operation + ".witness.json", operation + ".witness.control.json")
    return {"noctium.json": source["manifestSha256"], **{name: source["files"][name] for name in names}}


def profile(data, inventory, native_roles, proof_pin):
    premises = [{"kind": "premise", "identity": PREFIX + "HeaderMatches", "status": "assumed",
                        "description": "Soundness requires the caller to bind the header values to the selected source arguments in order.",
                        "usedBy": [PREFIX + "soundness"]}]
    gates = [
        ("source-functional", "The reply amount must match expected and the flag must be true. The call selects the request amount then flag, returns expected as UInt8 and writes expected to total.", None),
        ("source-privacy", "Successful calls agree on source outputs and final ledger for the same public input, context and initial ledger. The observer excludes call arguments and commitments.", None),
        ("fixture-identity", "The registry identifies PairCallArguments.claim by declaration, entrypoint and artifact hashes.", None),
        ("policy-review", "Development model pin only.", "Review the admitted inputs, postcondition and observer independently."),
        ("decoded-operation", "Both directions for the matched call and Impact plan with a typed request and reply, aligned argument header, UInt8 return, any field value as plan operand and a single prior UInt8 cell.", None),
        ("processor", "The model checks decoded values and order.", "Check synthesis, encoding, commitment computation and caller linkage."),
        ("host", "Excludes provider traffic, failures, journals, timing and proofs.", "Check the pair provider and recovery behavior on both hosts."),
        ("deployment", "No settlement evidence.", "Authenticate the deployed operation and receipt."),
    ]
    return ENTRY["profile"](
        data, inventory, native_roles, proof_pin, operation=OP, prefix=PREFIX, model=MODEL,
        proofs=PROOFS, native_model=NATIVE_MODEL, native_proofs=NATIVE_PROOFS,
        scope="successful-only-under-pinned-precondition", sources=source_snapshot(),
        artifacts=operation_artifacts, gates=gates, premises=premises)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--snapshot":
        with Path(sys.argv[2]).open("x", encoding="utf-8") as out:
            json.dump(source_snapshot(), out, sort_keys=True)
    else:
        ENTRY["replay"](*map(Path, sys.argv[1:]), source_snapshot=source_snapshot, prefix=PREFIX,
                        model=MODEL, native_model=NATIVE_MODEL, export=EXPORT, option="--pair-arguments",
                        profile=profile)
