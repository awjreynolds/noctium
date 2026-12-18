#!/usr/bin/env python3
"""Run the C++ K7 scalar witness against an isolated development node."""
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BOUNDED = runpy.run_path(str(Path(__file__).with_name("replay-bounded-scalars-finality.py")))
ESCROW = runpy.run_path(str(Path(__file__).with_name("replay-eligibility-escrow-funded.py")))
CACHE = BOUNDED["CACHE"]
DIGEST = ESCROW["digest"]


def write(path, value):
    path.write_text(json.dumps(value, separators=(",", ":")))
    return path


def prepare(work, *, bundle=None, parameter_cache=None, target_dir=None):
    """Build before ledger startup. Return the host invocation for one disposable node."""
    reference = json.loads((ROOT / "docs/development/k7-host-recovery-receipt.json").read_text())
    bundle = bundle or Path(os.environ.get("NOCTIUM_TYPED_WITNESS_BUNDLE",
                                          CACHE / "build/experiments/1657-k7/web/bundle")).resolve()
    manifest = reference["bundleManifestSha256"]
    params = parameter_cache or CACHE / "build/verified-params/ledger-9-zkir-321"
    srs, alternate = (params / f"bls_midnight_2p{k}" for k in (7, 8))
    if DIGEST(bundle / "manifest.json") != manifest or DIGEST(srs) != reference["proofParametersSha256"]:
        raise RuntimeError("expected the shared K7 bundle and parameters")
    if parameter_cache is None:
        ESCROW["prepare_parameters"](work)
        parameter_cache = work / "params"
    target = write(work / "target.json", dict(abiVersion=1, profile=reference["rust"]["profile"],
        bundleDirectory=str(bundle), trustedManifestSha256=manifest,
        proofParametersSha256=DIGEST(srs), k=7, ttl=1))
    state = write(work / "state.json", {"state": {"total": "0"}})
    client = dict(abiVersion=1, policy=dict(networkId="undeployed", genesis=BOUNDED["GENESIS"],
        specVersion=2001100, transactionVersion=4, profile=reference["rust"]["profile"],
        maxDust="10000000000000000000000"), capabilities=dict(chain="localnet",
        funding="development", signing="approval", journal="store"))
    descriptor = write(work / "client.json", client)
    journal = work / "journal"
    journal.mkdir(mode=0o700)
    public = work / "public.json"
    lib = target_dir or Path(os.environ.get("CARGO_TARGET_DIR", CACHE / "runtime/target")).resolve()
    env = dict(os.environ, CARGO_TARGET_DIR=str(lib))
    subprocess.run(["cargo", "+1.100.0", "rustc", "--locked", "--offline", "--manifest-path",
                    "runtime/Cargo.toml", "--lib", "--no-default-features", "--features",
                    "localnet,zkir-321", "--crate-type", "cdylib"], cwd=ROOT, env=env, check=True)
    host = work / "host"
    subprocess.run(["clang++", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                    "runtime/tests/witness_cpp_smoke.cpp", "-L", lib / "debug",
                    "-lnoctium_runtime", f"-Wl,-rpath,{lib / 'debug'}", "-o", host], cwd=ROOT, check=True)
    def execute(url):
        config = write(work / "localnet.json", dict(client, endpoint=url, timeoutMillis=30000,
            maxResponseBytes=67108864, maxReplayBlocks="100000", journalDirectory=str(journal),
            parameterCache=str(parameter_cache), parameterSource="https://srs.midnight.network/",
            dustSrsSha256="d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803",
            publicDevelopmentGenesis=True))
        subprocess.run([host, "native", target, state, srs, bundle / "witness/entrypoint.control.json",
                        descriptor, config, public, alternate, DIGEST(alternate)],
                       cwd=work, timeout=480, check=True, capture_output=True)
        report = json.loads(public.read_text())
        for event, key in (("Deploy", "deployment"), ("Call", "call")):
            row = report[key]
            block = BOUNDED["rpc"]("chain_getBlockHash", [int(row["height"])])
            if row["event"] != event or block != "0x" + row["blockHash"]:
                raise RuntimeError("C++ receipt does not match chain")
        if (report["recoveredTransactionId"] != report["call"]["transactionId"]
                or report["sameTransactionBytes"] is not True or report["recoveredAfterLostAck"] is not True
                or report["sourcePrivateValueMatched"] is not True or report["providerCallCount"] != 5):
            raise RuntimeError("incomplete scalar recovery evidence")
        return dict(report, manifestSha256=manifest, parametersSha256=DIGEST(srs),
                    circuitSha256=DIGEST(bundle / "circuit/entrypoint.zkir"),
                    entrypoint=reference["rust"]["entrypoint"], k=7)

    return execute


def replay(work):
    execute = prepare(work)
    with BOUNDED["disposable_node"]("noctium-scalar-cpp-") as url:
        return execute(url)


def terminate(signum, _frame):
    raise SystemExit(128 + signum)


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, terminate)
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="scalar-cpp.") as directory:
        print(json.dumps(replay(Path(directory)), indent=2, sort_keys=True))
