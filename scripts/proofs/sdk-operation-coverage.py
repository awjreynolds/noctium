#!/usr/bin/env python3
"""Review every operation in the pinned SDK fixture inventory offline."""
import argparse
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
SCALAR = runpy.run_path(str(HERE / "check-sdk-scalar.py"))
SDK = SCALAR["SDK"]
VERIFY = runpy.run_path(str(HERE / "verify-proof-profile.py"))
FOUNDATION = runpy.run_path(str(HERE / "check-foundation-source-profile.py"))
require = SDK["require"]
OP = SCALAR["OP"]

# Constructors have an embedded initialization schema, no standalone call circuit.
CONSTRUCTOR_REPAIRS = {
    "source-policy": "Register and replay an initialization policy for all admitted inputs.",
    "elaboration": "Prove preservation of constructor arguments, initial writes and refusals.",
    "native-soundness": "Relate accepted native initialization to the source initial state.",
    "native-completeness": "Show native initialization supports every admitted source initialization.",
    "privacy": "Define the initialization observer and prove its privacy obligation.",
    "abi-witness": "Prove constructor parameter and initial state encoding conformance.",
    "artifact-bytes": "Bind the embedded initializer to the exact deployment bytes.",
    "deployed-identity": "Authenticate the deployed initial state and finalized deployment receipt.",
}


def artifacts(source, op):
    files = source["files"]
    selected = {"noctium.json": source["manifestSha256"]}
    if op["kind"] == "constructor":
        # Each entrypoint embeds the initializer in its plan and the input codec in its binding.
        entries = [entry for entry in source["operations"]
                   if entry["kind"] == "entrypoint" and entry["declaration"] == op["declaration"]]
        require(bool(entries), f"{op['operation']} has no embedding plan")
        for entry in entries:
            for key in ("plan", "binding"):
                path = entry[key]
                selected[path] = files[path]
    else:
        selected.update({op[key]: files[op[key]] for key in ("binding", "plan", "zkir")})
        for suffix in (".witness.json", ".witness.control.json"):
            path = op["operation"] + suffix
            if path in files:
                selected[path] = files[path]
    return selected


def join_scalar(record, row):
    """Never infer proof coverage from a circuit shared by two declarations."""
    require(record["operation"] == row["operation"] == OP and row["kind"] == "entrypoint",
            "wrong SDK proof subject")
    expected = SCALAR["ROLES"] + SCALAR["NATIVE_ROLES"]
    require(len(record["roles"]) == len(expected), f"{OP} incomplete proof inventory")
    proofs = {}
    for spec, role in zip(expected, record["roles"], strict=True):
        provenance = role["provenance"]
        require(all(role.get(k) == v for k, v in spec.items()) and
                provenance["operation"] == OP and provenance["profile"] == record["profile"] and
                provenance["sourceSha256"].get(row["source"]) == row["sourceSha256"] and
                provenance["relatedEvidenceSha256"]["sdk-registry.json"] == SDK["registry_pin"] and
                provenance["artifactSha256"] == row["artifactSha256"],
                f"{OP} crossed {spec['role']} evidence")
        name = "source-policy" if role["role"] == "functional" else role["role"]
        proofs[name] = role["proofDeclaration"]
    return proofs


def review(directory):
    raw = VERIFY["checked"](directory / "sdk-registry.json", SDK["registry_pin"])
    registry = json.loads(raw)
    scalar = VERIFY["verify"](OP, directory)
    # Reuse only the reviewed role vocabulary and repairs. The Foundation
    # operation set, observer and discharges do not apply to SDK fixtures.
    vocabulary, _, target = FOUNDATION["profile_data"]()
    require(scalar["profile"] == {k: target[k] for k in ("name", "sha256")} and
            target["sha256"] == registry["targetSha256"] == SDK["target_pin"],
            "SDK target mismatch")
    rows = []
    for source in registry["sources"]:
        path = f"tests/{source['source']}.lean"
        VERIFY["checked"](SDK["ROOT"] / path, source["sourceSha256"])
        for op in source["operations"]:
            row = {**op, "source": path, "sourceSha256": source["sourceSha256"],
                   "artifactSha256": artifacts(source, op), "roles": []}
            proofs = join_scalar(scalar, row) if op["operation"] == OP else {}
            for spec in vocabulary["assuranceRoles"]:
                name = spec["name"]
                role = {"role": name}
                if name in proofs:
                    role.update(status="development-proof", proofDeclaration=proofs[name])
                elif name == "artifact-bytes" and op["kind"] == "entrypoint":
                    role.update(status="fixture-identity")
                else:
                    repair = CONSTRUCTOR_REPAIRS[name] if op["kind"] == "constructor" else spec["repairAction"]
                    role.update(status="missing", repairAction=repair)
                row["roles"].append(role)
            rows.append(row)
    index = SDK["inventory"](rows, "operation", "SDK coverage")
    require(OP in index, "missing ScalarWitness operation")
    return {"schema": "noctium-sdk-coverage", "schemaVersion": 1, "releaseApproved": False,
            "target": target, "registrySha256": SDK["registry_pin"],
            "roleVocabularySha256": FOUNDATION["PROFILE_SHA256"],
            "recordSha256": VERIFY["PINS"][OP][0], "evidence": scalar, "operations": rows}


def gaps(result):
    for row in result["operations"]:
        for item in row["roles"]:
            if item["status"] == "missing":
                yield row["operation"], item["role"], item["repairAction"]
    for gate in result["evidence"]["gates"]:
        if gate["status"] == "missing":
            yield result["evidence"]["operation"], "gate/" + gate["name"], gate["repairAction"]


def markdown(result):
    lines = ["# SDK fixture coverage v1", "",
             "Development evidence only. Fixture hashes establish identity. See the proof scope and open gates below.",
             "", f"Target `{result['target']['name']}` SHA-256 `{result['target']['sha256']}`.",
             f"Registry SHA-256 `{result['registrySha256']}`.",
             f"Role vocabulary SHA-256 `{result['roleVocabularySha256']}`.", ""]
    for row in result["operations"]:
        lines.extend([f"## {row['operation']}", "",
                      f"`{row['source']}` SHA-256 `{row['sourceSha256']}`.",
                      f"Lean declaration `{row['declaration']}`."])
        if row["kind"] == "constructor":
            lines.append(f"Embedded constructor schema SHA-256 `{row['schemaSha256']}`.")
        else:
            lines.append(f"Entrypoint {row['index']} uses `{row['circuit']}`.")
        lines.append("")
        for path, digest in row["artifactSha256"].items():
            lines.append(f"- `{path}` SHA-256 `{digest}`")
        lines.append("")
        for role in row["roles"]:
            detail = role.get("proofDeclaration") or role.get("repairAction", "")
            lines.append(f"- `{role['role']}` {role['status']}. {detail}".rstrip())
        lines.append("")
    lines.extend([f"Proof record SHA-256 `{result['recordSha256']}`.", "",
                  VERIFY["RENDER"]["render_markdown"](result["evidence"])])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path, help="SDK registry and both ScalarWitness report files")
    parser.add_argument("--policy", required=True, choices=("sdk-development-v1", "sdk-strict-v1"))
    parser.add_argument("--format", choices=("json", "markdown"), default="json")
    args = parser.parse_args()
    try:
        result = review(args.directory)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    render = markdown if args.format == "markdown" else VERIFY["RENDER"]["render_json"]
    sys.stdout.write(render(result))
    if args.policy == "sdk-strict-v1":
        missing = list(gaps(result))
        for operation, name, repair in missing:
            print(f"{args.policy} {result['target']['name']} {operation} {name}: {repair}", file=sys.stderr)
        return int(bool(missing))
    return 0


if __name__ == "__main__":
    sys.exit(main())
