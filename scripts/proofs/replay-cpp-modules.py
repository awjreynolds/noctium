#!/usr/bin/env python3
"""Run and recover ModuleLedger and TypedMultiEntryWitness through the C++ client on a local node.

  replay-cpp-modules.py --parameters DIRECTORY

Build the compiler with `lake build noctium` first. DIRECTORY holds the public proof parameters.
For each contract, one process deploys it and loses the reply to its first call. A second process
recovers that call and makes the others.
"""
import argparse
from collections import namedtuple
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HOST = runpy.run_path(str(Path(__file__).with_name("replay-cpp-scalar-recovery.py")))
PREPARE = HOST["FIXTURE"]["PREPARE"]
BOUNDED, write = HOST["BOUNDED"], HOST["write"]
Contract = namedtuple("Contract", "source witness initial run recover")
CONTRACTS = {
    "ModuleLedger": Contract(
        "tests/modules/Native.lean", False, "0", "modules-run", "modules-recover"),
    "NoctiumExamples.TypedMultiEntryWitness": Contract(
        "tests/TypedMultiEntryWitness.lean", True, "6", "typed-modules-run", "typed-modules-recover"),
}


def emit(contract, directory):
    kinds = ["ledger", *(("witness", "control") if contract.witness else ())]
    subprocess.run([".lake/build/bin/noctium", "compile", contract.source,
                    "--target", PREPARE["TARGET"],
                    *(word for kind in kinds for word in ("--emit", kind)), "--output", directory],
                   cwd=ROOT, check=True, stdout=subprocess.DEVNULL)


def recipe(contract, circuit, compiler):
    emitted, name = circuit.parent, circuit.stem
    files = [("source", contract.source, ROOT / contract.source), ("circuit", circuit.name, circuit),
             ("plan", f"{name}.impact.json", emitted / f"{name}.impact.json"),
             ("metadata", "noctium.json", emitted / "noctium.json"),
             ("abi", "noctium_native.h", compiler.header),
             ("profile", "target.json", ROOT / PREPARE["TARGET"]),
             ("toolchain", "native-zkir.json", ROOT / PREPARE["TOOLCHAIN"])]
    if contract.witness:
        files += [(role, f"{name}.{suffix}", emitted / f"{name}.{suffix}") for role, suffix in
                  (("witnessBinding", "witness.json"), ("witnessControl", "witness.control.json"))]
    return {"schemaVersion": 2, "compilerDigest": compiler.digest,
            "files": [dict(role=role, name=name, input=str(path)) for role, name, path in files]}


def assemble(contract, work, bundler, parameters):
    """Compile one contract and assemble a bundle for each of its operations."""
    compiler = PREPARE["committed_compiler"](
        ROOT, contract.source, PREPARE["TARGET"], PREPARE["TOOLCHAIN"])
    emitted = work / "emitted"
    emit(contract, emitted)
    environment = dict(os.environ, MIDNIGHT_PP=str(parameters),
                       MIDNIGHT_PARAM_SOURCE="file:///unavailable/")
    bundles = {}
    for circuit in sorted(emitted.glob("*.zkir")):
        bundle = work / f"{circuit.stem}.bundle"
        description = write(work / f"{circuit.stem}.recipe.json", recipe(contract, circuit, compiler))
        result = subprocess.run([bundler, "assemble", description, bundle], env=environment,
                                check=True, stdout=subprocess.PIPE)
        bundles[bundle] = json.loads(result.stdout)
    return bundles


def common_k(bundles):
    """Return the one k of all circuits, because the C++ host uses one parameter file."""
    sizes = {row["k"] for row in bundles.values()}
    if len(sizes) != 1:
        raise RuntimeError(f"expected circuits of one size, found k {sorted(sizes)}")
    return sizes.pop()


def prepare(name, work, bundler, parameters):
    """Write the descriptors of one contract. Return its host arguments and its public summary."""
    contract = CONTRACTS[name]
    bundles = assemble(contract, work, bundler, parameters)
    k = common_k(bundles)
    journal = work / "journal"
    journal.mkdir(mode=0o700)
    target = write(work / "target.json", dict(abiVersion=1, profile=PREPARE["PROFILE"], ttl=1,
        journalDirectory=str(journal), operations=[dict(bundleDirectory=str(bundle),
            trustedManifestSha256=row["manifestSha256"]) for bundle, row in bundles.items()]))
    metadata = json.loads((work / "emitted/noctium.json").read_text())
    fields = [field["name"] for field in metadata["contracts"][0]["state"]]
    state = write(work / "state.json", {"state": dict.fromkeys(fields, contract.initial)})
    srs = parameters / f"bls_midnight_2p{k}"
    arguments = [target, state, srs, HOST["DIGEST"](srs), str(k), journal / "handoff.json"]
    return arguments, {row["entry"]: {key: row[key] for key in ("k", "rows", "manifestSha256")}
                       for row in bundles.values()}


def descriptors(work, parameters, url):
    """Write the client and local node descriptors for the journal of this directory."""
    client = dict(abiVersion=1, policy=dict(networkId="undeployed", genesis=BOUNDED["GENESIS"],
        specVersion=BOUNDED["CHAIN"]["SPEC_VERSION"], transactionVersion=4, profile=PREPARE["PROFILE"],
        maxDust="10000000000000000000000"), capabilities=dict(chain="localnet",
        funding="development", signing="approval", journal="store"))
    localnet = dict(client, endpoint=url, timeoutMillis=30000, maxResponseBytes=67108864,
        maxReplayBlocks="100000", journalDirectory=str(work / "journal"),
        parameterCache=str(parameters), parameterSource="https://srs.midnight.network/",
        dustSrsSha256=HOST["ESCROW"]["SRS"][12], publicDevelopmentGenesis=True)
    return [write(work / "client.json", client), write(work / "localnet.json", localnet)]


def execute(name, work, host, arguments, parameters, url):
    """Run both processes of one contract. Return what the recovering process reports."""
    settings = descriptors(work, parameters, url)
    for mode in (CONTRACTS[name].run, CONTRACTS[name].recover):
        result = subprocess.run([host, mode, *settings, *arguments],
                                cwd=work, timeout=900, check=True, stdout=subprocess.PIPE)
    return json.loads(result.stdout.splitlines()[-1])


def build(work, target_dir):
    """Build the bundle tool, the runtime library and the C++ host."""
    cargo = ["cargo", "+1.100.0"]
    options = ["--locked", "--offline", "--manifest-path", "runtime/Cargo.toml"]
    environment = dict(os.environ, CARGO_TARGET_DIR=str(target_dir))
    for command in (["build", *options, "--bin", "noctium-bundle"],
                    ["rustc", *options, "--lib", "--features", "localnet", "--crate-type", "cdylib"]):
        subprocess.run([*cargo, *command], cwd=ROOT, env=environment, check=True)
    host = work / "host"
    HOST["link"]("runtime/tests/native_client_cpp_smoke.cpp", host,
                 HOST["stage_library"](work, target_dir / "debug" / HOST["LIBRARY"]))
    return target_dir / "debug/noctium-bundle", host


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--parameters", type=Path, required=True)
    parameters = parser.parse_args().parameters.resolve(strict=True)
    os.umask(0o077)
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="cpp-modules.", dir=scratch) as directory:
        work = Path(directory).resolve()
        bundler, host = build(work, BOUNDED["USE_CHECKOUT_TARGET"](ROOT))
        prepared = {}
        for name in CONTRACTS:
            (work / name).mkdir()
            prepared[name], circuits = prepare(name, work / name, bundler, parameters)
            print(json.dumps({"contract": name, "circuits": circuits}), flush=True)
        with BOUNDED["disposable_node"]("noctium-cpp-modules-") as url:
            for name, arguments in prepared.items():
                report = execute(name, work / name, host, arguments, parameters, url)
                print(json.dumps({"contract": name, **report}), flush=True)


if __name__ == "__main__":
    main()
