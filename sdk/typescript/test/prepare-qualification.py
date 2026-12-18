#!/usr/bin/env python3
"""Reconstruct the reviewed ScalarWitness fixture using local public inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import stat
import subprocess
import sys
import tempfile

PARAMETER_LIMIT = 16 * 1024 * 1024
OPERATION = "TypedWitness.ScalarWitness.claim"
TARGET = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
HISTORICAL_REVISION = "6cde142bf6fabe69c5f7921464ce251b24404f0e"
MANIFEST_SHA = "700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc"
DESCRIPTOR_SHA = "a32ed6eddda9926fcfde806d11f5e80b0f374c323c87a39fa81be2205659d6bd"
CIRCUIT_SHA = "2633a900cefbc639c58b1fea4b8b003c145f637854543239ac832c243a45a0f7"


def checked(data, digest, label):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"changed {label}")
    return data


def parameter(path, digest):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > PARAMETER_LIMIT:
            raise ValueError(f"invalid public parameter {path.name}")
        return checked(stream.read(PARAMETER_LIMIT + 1), digest, path.name)


def stage(root, work, tools):
    proofs = root / "scripts/proofs"
    funding = runpy.run_path(str(proofs / "replay-eligibility-escrow-funded.py"))
    finality = runpy.run_path(str(proofs / "check-sdk-scalar-finality.py"))
    output = work / "output"
    fixture = output / "fixture"
    web = fixture / "web"
    web.mkdir(parents=True)
    staged_parameters = output / "parameters"
    pins = {
        "bls_midnight_2p7": finality["SRS"],
        "bls_midnight_2p13": funding["SRS"][13],
        **funding["DUST"],
    }
    for name, pin in pins.items():
        destination = staged_parameters / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(parameter(tools.parameters / name, pin))
    (web / "srs").write_bytes((staged_parameters / "bls_midnight_2p7").read_bytes())

    def run(*command, env=None):
        return subprocess.run(command, cwd=root, env=env, check=True, stdout=subprocess.PIPE).stdout

    compiled = work / "emission"
    target = root / TARGET
    source = root / "tests/WitnessSource.lean"
    run(tools.compiler, "compile", str(source.relative_to(root)), "--target", TARGET,
        "--emit", "ledger", "--emit", "witness", "--emit", "control", "--output", compiled)
    circuit = compiled / f"{OPERATION}.zkir"
    checked(circuit.read_bytes(), CIRCUIT_SHA, "compiled ScalarWitness circuit")
    prover, verifier = work / "entrypoint.prover", work / "entrypoint.verifier"
    run(tools.zkir, "compile", circuit, prover, verifier,
        env=dict(os.environ, MIDNIGHT_PP=str(staged_parameters), MIDNIGHT_PARAM_SOURCE="file:///unavailable/"))
    header = work / "noctium_runtime.h"
    # The reviewed manifest preserves the original public ABI and provenance bytes.
    header.write_bytes(run("git", "show", f"{HISTORICAL_REVISION}:runtime/include/noctium_runtime.h"))

    parts = [
        ("source", "tests/WitnessSource.lean", source),
        ("circuit", circuit.name, circuit),
        ("plan", f"{OPERATION}.impact.json", compiled / f"{OPERATION}.impact.json"),
        ("metadata", "noctium.json", compiled / "noctium.json"),
        ("abi", header.name, header),
        ("profile", "target.json", target),
        ("ledgerParameters", "ledger.params", root / "tests/deployment57-public/ledger.params"),
        ("proverKey", prover.name, prover),
        ("verifierKey", verifier.name, verifier),
        ("toolchain", "native-zkir.json", root / "tests/fixtures/checkpoint-artifact/native-zkir.json"),
        ("witnessBinding", f"{OPERATION}.witness.json", compiled / f"{OPERATION}.witness.json"),
        ("witnessControl", f"{OPERATION}.witness.control.json", compiled / f"{OPERATION}.witness.control.json"),
    ]
    recipe = work / "recipe.json"
    recipe.write_text(json.dumps({
        "schemaVersion": 1,
        "compilerRevision": HISTORICAL_REVISION,
        "files": [dict(role=role, name=name, input=str(path)) for role, name, path in parts],
    }))
    bundle = fixture / "bundle"
    run(tools.bundler, "assemble", recipe, bundle)
    run(tools.bundler, "verify", bundle, MANIFEST_SHA)
    checked((bundle / "manifest.json").read_bytes(), MANIFEST_SHA, "historical bundle manifest")

    descriptor = {
        "abiVersion": 1,
        "policy": {
            "networkId": "undeployed", "genesis": finality["GENESIS"], "specVersion": 2001100,
            "transactionVersion": 4, "profile": "midnight-ledger-9-zkir-3.2.1",
            "maxDust": "10000000000000000000000",
        },
        "capabilities": {"chain": "localnet", "funding": "development", "signing": "approval", "journal": "browser"},
    }
    descriptor_bytes = checked(json.dumps(descriptor).encode(), DESCRIPTOR_SHA, "browser descriptor")
    (web / "client.json").write_bytes(descriptor_bytes)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("compiler", "zkir", "bundler", "parameters"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    try:
        for name in ("compiler", "zkir", "bundler", "parameters"):
            setattr(args, name, getattr(args, name).resolve(strict=True))
        root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
        destination = args.destination.absolute()
        if destination.exists() or destination.is_symlink():
            raise ValueError("destination must be new")
        with tempfile.TemporaryDirectory(prefix="sdk-public-inputs.", dir=destination.parent) as directory:
            output = stage(root, Path(directory), args)
            output.rename(destination)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"SDK qualification inputs refused: {error}", file=sys.stderr)
        return 2
    print(json.dumps({"bundleManifestSha256": MANIFEST_SHA, "clientDescriptorSha256": DESCRIPTOR_SHA,
                      "releaseApproved": False}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
