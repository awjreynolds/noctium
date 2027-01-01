#!/usr/bin/env python3
"""Reconstruct a reviewed proof fixture using local public inputs.

The default is the ScalarWitness fixture for the Node and browser SDK. With
--private-claim it is the PrivateClaim fixture for the Swift and Android proof
tests, with synthetic claim inputs from scripts/zkir/claim-config.mjs. That tool
needs the packages of scripts/zkir.
"""
import argparse
from collections import namedtuple
from functools import partial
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
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
TARGET = f"profiles/{PROFILE}-target.json"
TOOLCHAIN = "tests/fixtures/checkpoint-artifact/native-zkir.json"
IDENTITY = Path(__file__).resolve().parents[3] / "scripts/compiler_identity.py"
committed_compiler = runpy.run_path(str(IDENTITY))["committed_compiler"]
GENESIS = "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf"
CIRCUIT_SRS = "bls_midnight_2p9"
PARAMETERS = {
    CIRCUIT_SRS: "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    "bls_midnight_2p12": "ef08eb3fcf62df8f72c515cffa027e681808b530cb016eea104115545ef6d5c8",
    "dust/11/spend.bzkir": "450bb0cc949a3f992872ef4056533f5d33a9a3e1404eabe2aaf4f3183651b475",
    "dust/11/spend.prover": "f72bc408f850462f3dbdf83ad6c20c6bc227c30fd1a8fcdd3a7739b941e0a764",
    "dust/11/spend.verifier": "291c12d0f4bef7361a1b6d8516af2dc251819f31f469a4985d923d850fcbcb41",
}
DESCRIPTOR_SHA = "71127628dcd07a0b50a5fb20cccdcde7364a6262bcc90110fd94aa7ce75b3850"
Operation = namedtuple("Operation", "name source circuit_sha manifest_sha witness plan_sha control_sha")
SCALAR = Operation(
    "TypedWitness.ScalarWitness.claim", "contracts/WitnessSource.lean",
    "338e14c842cdbbb50fbde5d702f94077bb45c5227a6de839d055ea16cbf56720",
    "a5bff46aeeb92bd2be3098cc30d84c5aac9edd8c2809a1cfac8b39f7058f4563", True,
    "f271beb300c2cf3ca8272fb0c2534d398ac7724b7693b527b6d378406adfb692",
    "2dab9941de1bbae92ea7043cf2e265ac6292f99bc45d140fe08c3ae56c2144f3")
CLAIM = Operation(
    "PrivateClaim.claim", "examples/PrivateClaim.lean",
    "5eff684bae68dafcd4cee2037e1368c39e84e1f7af3d40188d4bb14226b59eb2",
    runpy.run_path(str(IDENTITY.with_name("record_pins.py")))["pins_of"]("claim-fixtures")["fixture"], False,
    "10687203246deb3a9ecbcdd0260094edd0b717c62d4061da08f5611d606b6a65", None)


def checked(data, digest, label, reason):
    """Return the data when it has the pinned digest, else refuse and name both digests."""
    found = hashlib.sha256(data).hexdigest()
    if found != digest:
        raise ValueError(f"changed {label}: pinned {digest}, found {found}. {reason}")
    return data


def parameter(path, digest):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > PARAMETER_LIMIT:
            raise ValueError(f"invalid public parameter {path.name}")
        return checked(stream.read(PARAMETER_LIMIT + 1), digest, path.name,
                       "This is not the published file that PARAMETERS names.")


def run(root, *command, env=None):
    return subprocess.run(command, cwd=root, env=env, check=True, stdout=subprocess.PIPE).stdout


def stage_parameters(source, destination):
    for name, pin in PARAMETERS.items():
        path = destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(parameter(source / name, pin))


def assemble(root, work, tools, operation, parameters, bundle):
    """Compile one operation, make its keys and write its checked public bundle."""
    compiler = committed_compiler(root, operation.source, TARGET, TOOLCHAIN)
    compiled = work / "emission"
    emitted = ["ledger", *(("witness", "control") if operation.witness else ())]
    run(root, tools.compiler, "compile", operation.source, "--target", TARGET,
        *(word for kind in emitted for word in ("--emit", kind)), "--output", compiled)
    circuit = compiled / f"{operation.name}.zkir"
    checked(circuit.read_bytes(), operation.circuit_sha, f"compiled {operation.name} circuit",
            f"{operation.source}, the compiler or the target gives another circuit than the "
            f"pinned one. The compiler digest is {compiler.digest}.")
    prover, verifier = work / "entrypoint.prover", work / "entrypoint.verifier"
    parameters_env = dict(os.environ, MIDNIGHT_PP=str(parameters), MIDNIGHT_PARAM_SOURCE="file:///unavailable/")
    run(root, tools.zkir, "compile", circuit, prover, verifier, env=parameters_env)
    parts = [
        ("source", operation.source, root / operation.source),
        ("circuit", circuit.name, circuit),
        ("plan", f"{operation.name}.impact.json", compiled / f"{operation.name}.impact.json"),
        ("metadata", "noctium.json", compiled / "noctium.json"),
        ("abi", "noctium_native.h", compiler.header),
        ("profile", "target.json", root / TARGET),
        ("toolchain", "native-zkir.json", root / TOOLCHAIN),
    ]
    if operation.witness:
        parts += [(role, f"{operation.name}.{suffix}", compiled / f"{operation.name}.{suffix}")
                  for role, suffix in (("witnessBinding", "witness.json"), ("witnessControl", "witness.control.json"))]
    pinned = {"plan": operation.plan_sha, "witnessControl": operation.control_sha}
    for role, _, path in parts:
        if role in pinned:
            checked(path.read_bytes(), pinned[role], f"compiled {operation.name} {role}",
                    f"The circuit has its pinned digest, but the compiler gives another {role} than "
                    f"the pinned one. The compiler digest is {compiler.digest}.")
    recipe = work / "recipe.json"
    recipe.write_text(json.dumps({
        "schemaVersion": 2,
        "compilerDigest": compiler.digest,
        "files": [dict(role=role, name=name, input=str(path)) for role, name, path in parts],
    }))
    run(root, tools.bundler, "assemble", recipe, bundle, env=parameters_env)
    manifest = (bundle / "manifest.json").read_bytes()
    digest = operation.manifest_sha or hashlib.sha256(manifest).hexdigest()
    checked(manifest, digest, "bundle manifest",
            f"The circuit has its pinned digest, so another part changed: {bundle_parts(manifest)}.")
    run(root, tools.bundler, "verify", bundle, digest, env=parameters_env)
    for key in (prover, verifier):
        if (bundle / "keys" / key.name).read_bytes() != key.read_bytes():
            raise ValueError(f"the bundler and the ZKIR tool made another {key.name}")
    return digest


def bundle_parts(manifest):
    """List the digest of each part that a bundle manifest names."""
    entries = json.loads(manifest)["entries"]
    return ", ".join(f"{entry['role']} {entry['sha256']}" for entry in entries)


def stage_scalar(root, work, tools, operation=None):
    output = work / "output"
    web = output / "fixture/web"
    web.mkdir(parents=True)
    parameters = output / "parameters"
    stage_parameters(tools.parameters, parameters)
    (web / "srs").write_bytes((parameters / CIRCUIT_SRS).read_bytes())
    digest = assemble(root, work, tools, operation or SCALAR, parameters, output / "fixture/bundle")
    descriptor = {
        "abiVersion": 1,
        "policy": {
            "networkId": "undeployed", "genesis": GENESIS, "specVersion": 3000000,
            "transactionVersion": 4, "profile": PROFILE,
            "maxDust": "10000000000000000000000",
        },
        "capabilities": {"chain": "localnet", "funding": "development", "signing": "approval", "journal": "browser"},
    }
    (web / "client.json").write_bytes(checked(
        json.dumps(descriptor).encode(), DESCRIPTOR_SHA, "browser descriptor",
        "The descriptor comes from the genesis, the profile and the policy in this script."))
    return output, {"bundleManifestSha256": digest, "clientDescriptorSha256": DESCRIPTOR_SHA}


def stage_claim(root, work, tools):
    output = work / "output"
    output.mkdir()
    parameters = work / "parameters"
    stage_parameters(tools.parameters, parameters)
    digest = assemble(root, work, tools, CLAIM, parameters, output / "bundle")
    (output / "srs").write_bytes((parameters / CIRCUIT_SRS).read_bytes())
    (output / "target.json").write_text(json.dumps({
        "abiVersion": 1, "profile": PROFILE, "trustedManifestSha256": CLAIM.manifest_sha,
        "proofParametersSha256": PARAMETERS[CIRCUIT_SRS], "k": 9, "ttl": 2000000000,
    }))
    run(root, "node", "scripts/zkir/claim-config.mjs", output / "synthetic-claim.json")
    return output, {"bundleManifestSha256": digest}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("compiler", "zkir", "bundler", "parameters"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--private-claim", action="store_true")
    parser.add_argument("--measure-manifest", action="store_true",
                        help="print the manifest digest of this ScalarWitness build, compare no pin")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    if args.private_claim and args.measure_manifest:
        parser.error("only the ScalarWitness fixture has a measured manifest")
    stage = stage_claim if args.private_claim else stage_scalar
    if args.measure_manifest:
        stage = partial(stage_scalar, operation=SCALAR._replace(manifest_sha=None))
    try:
        for name in ("compiler", "zkir", "bundler", "parameters"):
            setattr(args, name, getattr(args, name).resolve(strict=True))
        root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
        if args.compiler != (root / ".lake/build/bin/noctium").resolve():
            raise ValueError("--compiler must be .lake/build/bin/noctium of this checkout")
        destination = args.destination.absolute()
        if destination.exists() or destination.is_symlink():
            raise ValueError("destination must be new")
        with tempfile.TemporaryDirectory(prefix="sdk-public-inputs.", dir=destination.parent) as directory:
            output, identities = stage(root, Path(directory), args)
            output.rename(destination)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"SDK qualification inputs refused: {error}", file=sys.stderr)
        return 2
    print(json.dumps({**identities, "releaseApproved": False}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
