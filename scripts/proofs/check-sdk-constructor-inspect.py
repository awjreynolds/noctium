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
MODEL = "2f148270621ccfbb2c0c738d710f160a38dfe20ca3b459a8255fd1c10d490a2a"
PROOFS = "4847b3cbfc0e42c95c9b20d2b4658881f5a914966e48434bcdb7f79a422d52b2"
NATIVE_MODEL = "994330f1716dbf8786e37aa15f55cf2fa552a02bd0914a59d2579c8757fbaac0"
NATIVE_PROOFS = "2d98ff278aceede4feffc1db7f5546df66b7cf4cb1e8e1fcb941925f9a9bd30e"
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
