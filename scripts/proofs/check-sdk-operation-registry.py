#!/usr/bin/env python3
"""Check the complete SDK fixture inventory against Lean declarations and artifact pins."""
import argparse
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ART = runpy.run_path(str(HERE / "check-source-operation-artifacts.py"))
inventory = ART["named_inventory"]
digest = ART["sha256"]
require = ART["require"]
target = ROOT / "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
target_pin = "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093"
registry_pin = "64472b8eb1e7057c31c8f7712746ce6c48f6ee9f80c0057737160e8b0414b6ac"


def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def group(source, declarations, directory):
    manifest_bytes = ART["safe_artifact"](directory, "noctium.json", "manifest")[1]
    manifest = ART["strict_json"](manifest_bytes, "noctium.json")
    contracts = inventory(manifest["contracts"], "name", "contract")
    selected = inventory(declarations, "contract", "declaration")
    require(contracts.keys() == selected.keys(), f"{source}: contract inventory mismatch")
    files = inventory(manifest["artifacts"], "file", "artifact")
    bindings = {name for name, row in files.items() if row["role"] == "typescriptBinding"}
    require(all(row["role"] != "rustBinding" and (name in bindings) == name.startswith("bindings/")
                for name, row in files.items()), f"{source}: unexpected binding role or path")
    hashes = {name: digest(ART["safe_artifact"](directory, name, row["role"])[1])
              for name, row in files.items()}
    # Replays consume this directory, including callers that glob its TypeScript files.
    binding_root = directory / "bindings"
    typescript = binding_root / "typescript"
    require(not binding_root.is_symlink() and binding_root.is_dir()
            and {entry.name for entry in binding_root.iterdir()} == {"typescript"}
            and not typescript.is_symlink() and typescript.is_dir(),
            f"{source}: unexpected binding directory")
    require({entry.relative_to(directory).as_posix() for entry in typescript.iterdir()} == bindings,
            f"{source}: binding file inventory differs from manifest")
    # Check all declared operations before binding any individual artifact.
    indices = {}
    for name, declaration in selected.items():
        contract = contracts[name]
        require(name == declaration["declaration"], f"{name}: wrong Lean declaration")
        require(("constructor" in contract) is declaration["constructor"], f"{name}: constructor mismatch")
        entries = inventory(contract["entrypoints"], "name", "entrypoint")
        expected = inventory(declaration["entrypoints"], "name", "Lean entrypoint")
        require(list(entries) == list(expected), f"{name}: entrypoint inventory mismatch")
        indices[name] = entries, expected
    operations = []
    for name, declaration in selected.items():
        contract = contracts[name]
        if declaration["constructor"]:
            require(isinstance(contract["constructor"], dict), f"{name}: missing constructor")
            operations.append({"operation": name + ".constructor", "declaration": name,
                               "kind": "constructor", "schemaSha256": digest(encoded(contract["constructor"]))})
        entries, expected = indices[name]
        for index, (entry, row) in enumerate(expected.items()):
            op = f"{name}.{entry}"
            require(entries[entry]["circuit"] == row["circuit"], f"{op}: circuit mismatch")
            bound = ART["bind_operation"](directory, target, target_pin, name, entry)
            require(bound["manifest"]["sha256"] == digest(manifest_bytes), f"{op}: manifest changed")
            plan_name = bound["operation"]["planFile"]
            plan = ART["strict_json"](ART["safe_artifact"](directory, plan_name, "plan")[1], plan_name)
            require(("constructor" in plan) is declaration["constructor"] and
                    encoded(plan.get("constructor")) == encoded(contract.get("constructor")),
                    f"{op}: constructor differs in Impact")
            path = f"bindings/typescript/{op}.ts"
            require(path in bindings, f"{op}: missing TypeScript binding")
            bindings.remove(path)
            abi = files[path]["abiVersion"]
            require(type(abi) is int and abi == 1 and hashes[path] == files[path]["sha256"],
                    f"{op}: binding ABI or bytes mismatch")
            operations.append({"operation": op, "declaration": name, "kind": "entrypoint",
                               "index": index, "circuit": row["circuit"], "binding": path,
                               "plan": plan_name, "zkir": bound["operation"]["circuitFile"]})
    require(not bindings, f"{source}: unclaimed TypeScript bindings")
    inventory(operations, "operation", "operation")
    return {"source": source, "sourceSha256": digest((ROOT / "tests" / (source + ".lean")).read_bytes()),
            "manifestSha256": digest(manifest_bytes), "files": hashes, "operations": operations}


def report(lean_registry, witness, constructor):
    registry = ART["strict_json"](lean_registry.read_bytes(), "lean-registry")
    roots = {"WitnessSource": witness, "ConstructorPreflight": constructor}
    require(registry.keys() == roots.keys(), "SDK source inventory mismatch")
    return encoded({"schemaVersion": 1, "scope": "sdk-fixture-identity", "targetSha256": target_pin,
                    "sources": [group(name, registry[name], path) for name, path in roots.items()]})


def summary(data):
    """Render only the same pinned canonical bytes sent to the replay."""
    registry = json.loads(data)
    lines = [f"SDK fixture identity v{registry['schemaVersion']} (no release approval)",
             f"Registry SHA-256 {digest(data)}", f"Target SHA-256 {registry['targetSha256']}"]
    for source in registry["sources"]:
        lines.extend(["", f"{source['source']}.lean SHA-256 {source['sourceSha256']}",
                      f"Manifest SHA-256 {source['manifestSha256']}"])
        for op in source["operations"]:
            if op["kind"] == "constructor":
                lines.append(f"  {op['operation']} schema SHA-256 {op['schemaSha256']}")
                continue
            lines.append(f"  {op['operation']} [{op['index']}] uses {op['circuit']}")
            for key in ("binding", "plan", "zkir"):
                name = op[key]
                lines.append(f"    {name} SHA-256 {source['files'][name]}")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("registry", type=Path)
    parser.add_argument("witness", type=Path)
    parser.add_argument("constructor", type=Path)
    parser.add_argument("--summary", type=Path, help="write the checked operation list alongside JSON")
    args = parser.parse_args()
    try:
        data = report(args.registry, args.witness, args.constructor)
        require(digest(data) == registry_pin, "SDK fixture identity changed. Review all declarations and bytes.")
        if args.summary:
            with args.summary.open("x", encoding="utf-8") as output:
                output.write(summary(data))
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))
    print(data.decode(), end="")


if __name__ == "__main__":
    main()
