#!/usr/bin/env python3
"""Audit the source and decoded operation of ConstructorPreflight.inspect."""
import json
from pathlib import Path
import runpy
import sys

ENTRY = runpy.run_path(str(Path(__file__).with_name("sdk-entrypoint-profile.py")))
SDK, require, digest = ENTRY["SDK"], ENTRY["require"], ENTRY["digest"]
OP = "ConstructorPreflight.inspect"
PREFIX = "Noctium.SDKConstructorInspectVerification."
POLICY = PREFIX + "policy"
EXPORT = "constructor-inspect-"
MODEL = "f0dbca3adbbb511d2fa96d28e19c43e80fe2df5c79ba1beb8aa8f89a68c303f3"
PROOFS = "a9a60ee42998b5c92122d67f752eebefcbe2e7b931d55a50f6aea5fb64469059"
NATIVE_MODEL = "f87921bbc3148ffbfe1e405cd01bea5e3173f88ddb206317e77cb17513da5c4c"
NATIVE_PROOFS = "dffbc79cae538063a694c41f8de567458b20c757f26fb7f3ca5a2de171139dea"
ROLES, NATIVE_ROLES = ENTRY["proof_roles"](PREFIX)


def source_snapshot():
    files = ["tests/ConstructorPreflight.lean"]
    files.extend(f"proofs/SDKConstructorInspect{suffix}.lean"
                 for suffix in ("Policy", "Verification", "Relation", "Impact", "Bridge", "Operation"))
    return {name: digest((SDK["ROOT"] / name).read_bytes()) for name in files}


def operation_artifacts(registry, operation, sources):
    source = next(row for row in registry["sources"] if row["source"] == "ConstructorPreflight")
    require(sources["tests/ConstructorPreflight.lean"] == source["sourceSha256"], "changed SDK source")
    claim = next(row for row in source["operations"] if row["operation"] == operation)
    require(claim["kind"] == "entrypoint" and claim["declaration"] + ".inspect" == operation and
            claim["index"] == 0, "wrong SDK entrypoint")
    names = (claim["binding"], claim["plan"], claim["zkir"])
    return {"noctium.json": source["manifestSha256"], **{name: source["files"][name] for name in names}}


def profile(data, inventory, native_roles, proof_pin):
    premises = []
    gates = [
        ("source-functional", "Exactly an allowed, unspent call returns initialAmount and sets spent without changing the amount.", None),
        ("source-privacy", "Equal public input, context and prior ledger give equal outcomes including errors. The entrypoint has no private inputs.", None),
        ("fixture-identity", "The registry identifies ConstructorPreflight.inspect by declaration, entrypoint and artifact hashes.", None),
        ("policy-review", "Development model pin only.", "Review the admitted inputs, postcondition and observer independently."),
        ("decoded-operation", "Both directions for the decoded inspect circuit and Impact plan over a UInt16 amount and Boolean spent flag.", None),
        ("processor", "The model checks decoded values and order.", "Check synthesis, state encoding and return commitment computation."),
        ("host", "The model excludes host execution and recovery.", "Check initialization and inspection on both hosts."),
        ("deployment", "No settlement evidence.", "Authenticate the deployed operation and receipt."),
    ]
    return ENTRY["profile"](
        data, inventory, native_roles, proof_pin, operation=OP, prefix=PREFIX, model=MODEL,
        proofs=PROOFS, native_model=NATIVE_MODEL, native_proofs=NATIVE_PROOFS,
        scope="all-outcomes-under-pinned-precondition", sources=source_snapshot(),
        artifacts=operation_artifacts, gates=gates, premises=premises)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--snapshot":
        with Path(sys.argv[2]).open("x", encoding="utf-8") as out:
            json.dump(source_snapshot(), out, sort_keys=True)
    else:
        ENTRY["replay"](*map(Path, sys.argv[1:]), source_snapshot=source_snapshot, prefix=PREFIX,
                        model=MODEL, native_model=NATIVE_MODEL, export=EXPORT, option="--inspect",
                        profile=profile)
