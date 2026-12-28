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
    "TypedWitness.PairWitness.claim": "pair-witness",
    "TypedWitness.PairCallArguments.claim": "pair-arguments",
    "TypedWitness.PairCaller.forward": "pair-caller",
}
PARAMETERS = runpy.run_path(str(ROOT / "scripts/proving_parameters.py"))
K, key_degree = PARAMETERS["SMALLEST"], PARAMETERS["key_degree"]
SRS = {K: PARAMETERS["SRS"][K]}
ABI = "fcdb4f776599f34d122f1ad9a4bb4aa43e95a3362100600c38d4a538bbad4662"
committed_compiler = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["committed_compiler"]
VERIFIED_TOOL = runpy.run_path(str(ROOT / "scripts/zkir/native_tool.py"))["verified_tool"]


def checked(path, pin):
    _, raw = ART["safe_artifact"](path.parent, path.name, "bundle_input")
    if digest(raw) != pin:
        runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"](path.name, pin, digest(raw), sources=("tests/PairPrivateCaller.lean", "contracts/WitnessSource.lean", "Noctium"))
    require(digest(raw) == pin, f"unexpected SHA-256 for {path.name}")
    return raw


def reviewed_tool(zkir):
    directory = zkir.parent.parent
    require(VERIFIED_TOOL(directory) == zkir, "the key tool must be bin/zkir of its build directory")
    raw = (directory / "build-manifest.json").read_bytes()
    return raw, ART["strict_json"](raw, "native-zkir manifest")


def selection(registry_path, artifacts):
    registry = ART["strict_json"](checked(registry_path, SDK["registry_pin"]), registry_path.name)
    require(registry["targetSha256"] == SDK["target_pin"], "wrong registry target")
    source = SDK["inventory"](registry["sources"], "source", "SDK source")["WitnessSource"]
    rows = SDK["inventory"](source["operations"], "operation", "operation")
    require(artifacts.is_dir() and not artifacts.is_symlink(), "invalid witness artifact root")
    metadata = checked(artifacts / "noctium.json", source["manifestSha256"])
    shared = [
        ("source", "contracts/WitnessSource.lean",
         checked(ROOT / "contracts/WitnessSource.lean", source["sourceSha256"])),
        ("metadata", "noctium.json", metadata),
        ("profile", "target.json", checked(SDK["target"], SDK["target_pin"])),
        ("abi", "noctium_native.h", checked(ROOT / "runtime/include/noctium_native.h", ABI)),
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
    shared, selected = selection(args.registry, args.artifacts)
    toolchain, tool = reviewed_tool(args.zkir)
    require(run([args.zkir, "--version"]).stdout.decode().strip() == tool["version"],
            "unexpected local ZKIR CLI version")
    shared.append(("toolchain", "native-zkir.json", toolchain))
    compiler = committed_compiler(ROOT, "contracts/WitnessSource.lean", SDK["target"].relative_to(ROOT))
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
            for operation, directory in OPERATIONS.items():
                work = scratch / directory
                entries = stage_files(work, selected[operation])
                circuit = work / (operation + ".zkir")
                relation = circuit.read_bytes()
                sizing = work / "sizing.zkir"
                sizing.write_bytes(relation)
                size = run([args.zkir, "mock-compile", sizing]).stderr.decode()
                require([key_degree(int(k)) for k in re.findall(r"\(k=(\d+), rows=\d+\)", size)] == [K],
                        f"unexpected circuit size for {operation}")
                recipe = work / "recipe.json"
                recipe.write_bytes(SDK["encoded"]({"schemaVersion": 2, "compilerDigest": compiler.digest,
                                                   "files": [*common, *entries]}))
                bundle = scratch / "bundles" / directory
                bundle.parent.mkdir(exist_ok=True)
                assembled = run([args.bundle_cli, "assemble", recipe, bundle], env)
                pin = ART["strict_json"](assembled.stdout, "bundle output")["manifestSha256"]
                run([args.bundle_cli, "verify", bundle, pin], env)
                checked(bundle / "manifest.json", pin)
                config[operation] = {"bundle": str(destination / directory), "manifestSha256": pin}
            for directory in OPERATIONS.values():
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
    args = parser.parse_args()
    try:
        print(build(args))
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
