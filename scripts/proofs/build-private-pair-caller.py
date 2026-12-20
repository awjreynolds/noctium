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
K = 8
SOURCES = {
    "tests/PairPrivateCaller.lean": "6856d66d61595ae3060944393972b507b744f306edc08cffe0a6c4604a587d04",
    "tests/WitnessSource.lean": "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8",
}
ARTIFACTS = (
    ("metadata", "noctium.json",
     "091d52dfd3741eb0e43073d2c4514bd82fbc7cdbeda09665805e559e161f9eb5"),
    ("circuit", OPERATION + ".zkir",
     "32edd62b6348f21d67dcb074b589ef8567bce24aba510f8526f7162dd3675184"),
    ("plan", OPERATION + ".impact.json",
     "d67d485a16840a84a413c715baa16fe085e889cbf7dc8e1f6cdbf6749a55de3f"),
    ("witnessBinding", OPERATION + ".witness.json",
     "4e6e1cbc58f554b03a2ea133f8c2441eab8d4cc60081fccbc07b0b3a20f8c1ea"),
    ("witnessControl", OPERATION + ".witness.control.json",
     "0a70034cb02fc07bc729c879d494480c7139e516fe9c825c5349a0771540a4b2"),
)


def selection(artifacts, root=ROOT):
    require(artifacts.is_dir() and not artifacts.is_symlink(), "invalid private caller artifact root")
    parts = [("source", name, checked(root / name, pin)) for name, pin in SOURCES.items()]
    parts.extend((role, name, checked(artifacts / name, pin)) for role, name, pin in ARTIFACTS)
    parts.extend([
        ("profile", "target.json", checked(root / SDK["target"].relative_to(ROOT), SDK["target_pin"])),
        ("abi", "noctium_runtime.h", checked(root / "runtime/include/noctium_runtime.h", PAIR["ABI"])),
        ("ledgerParameters", "ledger.params",
         checked(root / "tests/deployment57-public/ledger.params", PAIR["LEDGER"])),
    ])
    return parts


def build(args):
    require(re.fullmatch("[0-9a-f]{40}", args.compiler_revision) is not None,
            "expected a 40-character compiler source revision")
    parts = selection(args.artifacts)
    toolchain = checked(args.zkir.parent.parent / "build-manifest.json", PAIR["TOOL"])
    tool = ART["strict_json"](toolchain, "native-zkir manifest")
    checked(args.zkir, tool["binarySha256"])
    require(run([args.zkir, "--version"]).stdout.decode().strip() == tool["version"],
            "unexpected local ZKIR CLI version")
    parts.append(("toolchain", "native-zkir.json", toolchain))

    parameter = f"bls_midnight_2p{K}"
    parameter_bytes = checked(args.parameters / parameter, PAIR["SRS"][K])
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
        require(re.findall(r"\(k=(\d+), rows=\d+\)", size) == [str(K)],
                f"unexpected circuit size for {OPERATION}")
        prover, verifier = work / "entrypoint.prover", work / "entrypoint.verifier"
        run([args.zkir, "compile", circuit, prover, verifier], {**os.environ, "MIDNIGHT_PP": str(params)})
        require(circuit.read_bytes() == relation, f"keygen changed {OPERATION} circuit")
        for role, path in (("proverKey", prover), ("verifierKey", verifier)):
            entries.append({"role": role, "name": path.name, "input": str(path)})
        recipe = work / "recipe.json"
        recipe.write_bytes(SDK["encoded"]({"schemaVersion": 1, "compilerRevision": args.compiler_revision,
                                           "files": entries}))

        published = scratch / "published"
        published.mkdir()
        bundle = published / DIRECTORY
        assembled = run([args.bundle_cli, "assemble", recipe, bundle])
        pin = ART["strict_json"](assembled.stdout, "bundle output")["manifestSha256"]
        run([args.bundle_cli, "verify", bundle, pin])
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
    parser.add_argument("--compiler-revision", required=True)
    args = parser.parse_args()
    try:
        print(build(args))
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
