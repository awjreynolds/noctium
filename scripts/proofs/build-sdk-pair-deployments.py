#!/usr/bin/env python3
"""Build authenticated local SDK pair deployment bundles from the reviewed emission."""
import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SDK = runpy.run_path(str(HERE / "check-sdk-operation-registry.py"))
ART = SDK["ART"]
require, digest = SDK["require"], SDK["digest"]

OPERATIONS = {
    "TypedWitness.PairWitness.claim": ("pair-witness", 7),
    "TypedWitness.PairCallArguments.claim": ("pair-arguments", 7),
    "TypedWitness.PairCaller.forward": ("pair-caller", 8),
}
SRS = {
    7: "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
    8: "909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933",
}
LEDGER = "6b7cd98fb0b10d884db5b357877c7c26bf17f28a726918321a619913e90f7679"
ABI = "551b849cf4c3d05efd9efc498369fa301b14d9d12bf16e0649f1c19fff7eaa0e"
TOOL = "57f2421c17b36c61de021e0a786ab8b5ab48891aec4220a22989fbbb61b7984b"


def checked(path, pin):
    _, raw = ART["safe_artifact"](path.parent, path.name, "bundle_input")
    require(digest(raw) == pin, f"unexpected SHA-256 for {path.name}")
    return raw


def selection(registry_path, artifacts):
    registry = ART["strict_json"](checked(registry_path, SDK["registry_pin"]), registry_path.name)
    require(registry["targetSha256"] == SDK["target_pin"], "wrong registry target")
    source = SDK["inventory"](registry["sources"], "source", "SDK source")["WitnessSource"]
    rows = SDK["inventory"](source["operations"], "operation", "operation")
    require(artifacts.is_dir() and not artifacts.is_symlink(), "invalid witness artifact root")
    metadata = checked(artifacts / "noctium.json", source["manifestSha256"])
    shared = [
        ("source", "tests/WitnessSource.lean",
         checked(ROOT / "tests/WitnessSource.lean", source["sourceSha256"])),
        ("metadata", "noctium.json", metadata),
        ("profile", "target.json", checked(SDK["target"], SDK["target_pin"])),
        ("abi", "noctium_runtime.h", checked(ROOT / "runtime/include/noctium_runtime.h", ABI)),
        ("ledgerParameters", "ledger.params", checked(ROOT / "tests/deployment57-public/ledger.params", LEDGER)),
    ]
    selected = {}
    for operation in OPERATIONS:
        row = rows[operation]
        files = [("circuit", row["zkir"]), ("plan", row["plan"])]
        if operation.endswith(".claim"):
            files.extend([("witnessBinding", operation + ".witness.json"),
                          ("witnessControl", operation + ".witness.control.json")])
        selected[operation] = []
        for role, name in [*files, ("typescriptBinding", row["binding"])]:
            raw = ART["safe_artifact"](artifacts, name, role)[1]
            require(digest(raw) == source["files"][name], f"registry artifact mismatch for {name}")
            if role != "typescriptBinding":
                selected[operation].append((role, name, raw))
    return shared, selected


def run(command, env=None):
    result = subprocess.run(command, env=env, stdin=subprocess.DEVNULL, capture_output=True)
    if result.returncode:
        raise ValueError(f"{command[0]} exited {result.returncode}: "
                         f"{(result.stdout + result.stderr)[-3000:].decode(errors='replace')}")
    return result


def stage_files(destination, parts):
    entries = []
    for role, name, raw in parts:
        path = destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        entries.append({"role": role, "name": name, "input": str(path)})
    return entries


def build(args):
    require(re.fullmatch("[0-9a-f]{40}", args.compiler_revision) is not None,
            "expected a 40-character compiler source revision")
    shared, selected = selection(args.registry, args.artifacts)
    toolchain = checked(args.zkir.parent.parent / "build-manifest.json", TOOL)
    tool = ART["strict_json"](toolchain, "native-zkir manifest")
    checked(args.zkir, tool["binarySha256"])
    require(run([args.zkir, "--version"]).stdout.decode().strip() == tool["version"],
            "unexpected local ZKIR CLI version")
    shared.append(("toolchain", "native-zkir.json", toolchain))
    destination = args.output.absolute()
    destination.mkdir()
    try:
        with tempfile.TemporaryDirectory(prefix=".pair-build-", dir=destination) as scratch_name:
            scratch = Path(scratch_name)
            params = scratch / "params"
            params.mkdir()
            for k, pin in SRS.items():
                name = f"bls_midnight_2p{k}"
                (params / name).write_bytes(checked(args.parameters / name, pin))
            env = {**os.environ, "MIDNIGHT_PP": str(params)}
            common = stage_files(scratch / "common", shared)
            config = {}
            for operation, (directory, k) in OPERATIONS.items():
                work = scratch / directory
                entries = stage_files(work, selected[operation])
                circuit = work / (operation + ".zkir")
                relation = circuit.read_bytes()
                sizing = work / "sizing.zkir"
                sizing.write_bytes(relation)
                size = run([args.zkir, "mock-compile", sizing]).stderr.decode()
                require(re.findall(r"\(k=(\d+), rows=\d+\)", size) == [str(k)],
                        f"unexpected circuit size for {operation}")
                prover, verifier = work / "entrypoint.prover", work / "entrypoint.verifier"
                run([args.zkir, "compile", circuit, prover, verifier], env)
                require(circuit.read_bytes() == relation, f"keygen changed {operation} circuit")
                for role, path in (("proverKey", prover), ("verifierKey", verifier)):
                    entries.append({"role": role, "name": path.name, "input": str(path)})
                recipe = work / "recipe.json"
                recipe.write_bytes(SDK["encoded"]({"schemaVersion": 1, "compilerRevision": args.compiler_revision,
                                                   "files": [*common, *entries]}))
                bundle = scratch / "bundles" / directory
                bundle.parent.mkdir(exist_ok=True)
                assembled = run([args.bundle_cli, "assemble", recipe, bundle])
                pin = ART["strict_json"](assembled.stdout, "bundle output")["manifestSha256"]
                run([args.bundle_cli, "verify", bundle, pin])
                checked(bundle / "manifest.json", pin)
                config[operation] = {"bundle": str(destination / directory), "manifestSha256": pin}
            for directory, _ in OPERATIONS.values():
                (scratch / "bundles" / directory).rename(destination / directory)
            with (destination / "deployments.json").open("xb") as output:
                output.write(SDK["encoded"](config))
    except Exception:
        if not any(destination.iterdir()):
            destination.rmdir()
        raise
    return destination / "deployments.json"


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("registry", "artifacts", "parameters", "zkir", "bundle-cli", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--compiler-revision", required=True)
    args = parser.parse_args()
    try:
        print(build(args))
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
