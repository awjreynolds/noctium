#!/usr/bin/env python3
"""Build the authenticated development bundle for the private Pair caller."""
import argparse
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAIR = runpy.run_path(str(HERE / "build-sdk-pair-deployments.py"))
SDK, ART = PAIR["SDK"], PAIR["ART"]
checked, require = PAIR["checked"], PAIR["require"]
run, stage_files = PAIR["run"], PAIR["stage_files"]

OPERATION = "TypedWitness.PairPrivateCaller.forward"
DIRECTORY = "pair-private-caller"
K = PAIR["K"]
SOURCES = {
    "tests/PairPrivateCaller.lean": "1a346aabe50c53202430380777806c698326bbf0adf2b360c08f3012c11cae3f",
    "contracts/WitnessSource.lean": "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad",
}
ARTIFACTS = (
    ("metadata", "noctium.json",
     "951c6b0ecbe0decad1768fc50c8a8e8b3eb65ce0290366cb98231c5a09d0325b"),
    ("circuit", OPERATION + ".zkir",
     "ee5daa4e9c4baed62161a8cf747038b31a7b100e261491495b5a47cdf8854826"),
    ("plan", OPERATION + ".impact.json",
     "19d9d76a384ae2d84846289ad7f61b31ba774776b1905de220340565ec21985f"),
    ("witnessBinding", OPERATION + ".witness.json",
     "14126d68b55c5ce73e1baf49d1086294f780907910fc4cadca65cddad75ec535"),
    ("witnessControl", OPERATION + ".witness.control.json",
     "3fcae71455f5db1a1318a46c37af2e9c11beb13d5c668782ac6cc297573a3f95"),
)


def selection(artifacts, root=ROOT):
    require(artifacts.is_dir() and not artifacts.is_symlink(), "invalid private caller artifact root")
    parts = [("source", name, checked(root / name, pin)) for name, pin in SOURCES.items()]
    parts.extend((role, name, checked(artifacts / name, pin)) for role, name, pin in ARTIFACTS)
    parts.extend([
        ("profile", "target.json", checked(root / SDK["target"].relative_to(ROOT), SDK["target_pin"])),
        ("abi", "noctium_native.h", checked(root / "runtime/include/noctium_native.h", PAIR["ABI"])),
    ])
    return parts


def build(args):
    parts = selection(args.artifacts)
    toolchain, tool = PAIR["reviewed_tool"](args.zkir)
    require(run([args.zkir, "--version"]).stdout.decode().strip() == tool["version"],
            "unexpected local ZKIR CLI version")
    parts.append(("toolchain", "native-zkir.json", toolchain))

    parameter = f"bls_midnight_2p{K}"
    parameter_bytes = checked(args.parameters / parameter, PAIR["SRS"][K])
    compiler = PAIR["committed_compiler"](ROOT, *SOURCES, SDK["target"].relative_to(ROOT))
    destination = args.output.absolute()
    with tempfile.TemporaryDirectory(prefix=".private-pair-caller-", dir=destination.parent) as scratch_name:
        scratch = Path(scratch_name)
        work = scratch / "work"
        params = scratch / "params"
        params.mkdir()
        (params / parameter).write_bytes(parameter_bytes)
        entries = stage_files(work, parts)
        circuit = work / (OPERATION + ".zkir")
        relation = circuit.read_bytes()
        sizing = work / "sizing.zkir"
        sizing.write_bytes(relation)
        size = run([args.zkir, "mock-compile", sizing]).stderr.decode()
        require([PAIR["key_degree"](int(k)) for k in re.findall(r"\(k=(\d+), rows=\d+\)", size)] == [K],
                f"unexpected circuit size for {OPERATION}")
        recipe = work / "recipe.json"
        recipe.write_bytes(SDK["encoded"]({"schemaVersion": 2, "compilerDigest": compiler.digest,
                                           "files": entries}))

        published = scratch / "published"
        published.mkdir()
        bundle = published / DIRECTORY
        env = {**os.environ, "MIDNIGHT_PP": str(params)}
        assembled = run([args.bundle_cli, "assemble", recipe, bundle], env)
        pin = ART["strict_json"](assembled.stdout, "bundle output")["manifestSha256"]
        run([args.bundle_cli, "verify", bundle, pin], env)
        checked(bundle / "manifest.json", pin)
        config = {OPERATION: {"bundle": str(destination / DIRECTORY), "manifestSha256": pin}}
        (published / "deployments.json").write_bytes(SDK["encoded"](config))
        destination.mkdir()
        try:
            published.rename(destination)
        except OSError:
            destination.rmdir()
            raise
    return destination / "deployments.json"


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("artifacts", "parameters", "zkir", "bundle-cli", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    try:
        print(build(args))
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
