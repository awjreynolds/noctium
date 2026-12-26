"""Build and run the C++ scalar witness host for the conformance replay and the native audit."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
BOUNDED = runpy.run_path(str(Path(__file__).with_name("replay-bounded-scalars-finality.py")))
ESCROW = runpy.run_path(str(Path(__file__).with_name("replay-eligibility-escrow-funded.py")))
CACHE = BOUNDED["CACHE"]
FIXTURE = runpy.run_path(str(Path(__file__).with_name("stage_scalar_fixture.py")))
IDENTITY = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))
PROFILE, MANIFEST, SRS = FIXTURE["PREPARE"]["PROFILE"], FIXTURE["MANIFEST"], FIXTURE["PARAMETERS"]
BUNDLE = CACHE / "build/experiments/scalar-witness/fixture/bundle"
DIGEST = ESCROW["digest"]
LIBRARY = "libnoctium_runtime." + ("dylib" if sys.platform == "darwin" else "so")


def write(path, value):
    path.write_text(json.dumps(value, separators=(",", ":")))
    return path


def stage_library(work, library):
    """Copy the runtime for the C++ programs. They load this copy, so a report can digest it.

    On macOS Cargo gives the library an absolute install name in its own build directory.
    A program linked to that library loads the file there and ignores its rpath. The linker
    stub names the copy instead, and the copy keeps the bytes that Cargo wrote.
    """
    staged = work / "runtime" / library.name
    staged.parent.mkdir()
    shutil.copyfile(library, staged)
    if sys.platform == "darwin":
        stub = staged.with_suffix(".tbd")
        subprocess.run(["xcrun", "tapi", "stubify", "--filetype=tbd-v4", staged, "-o", stub],
                       check=True, capture_output=True)
        text, count = re.subn("^install-name:.*$", f'install-name: "@rpath/{staged.name}"',
                              stub.read_text(), flags=re.MULTILINE)
        if count != 1:
            raise RuntimeError("expected one install name in the runtime library")
        stub.write_text(text)
    return staged


def link(source, output, staged, *options):
    """Compile one C++ program that loads the staged library."""
    stub = staged.with_suffix(".tbd")
    library = [stub] if stub.exists() else ["-L", staged.parent, "-lnoctium_runtime"]
    subprocess.run(["clang++", "-std=c++17", "-Wall", "-Wextra", "-Werror", *options, source, *library,
                    f"-Wl,-rpath,{staged.parent}", "-o", output], cwd=ROOT, check=True)


def prepare(work, *, bundle, parameter_cache, target_dir):
    """Build before ledger startup. Return the host invocation for one disposable node."""
    srs, alternate = (parameter_cache / f"bls_midnight_2p{k}" for k in (9, 10))
    if DIGEST(bundle / "manifest.json") != MANIFEST or DIGEST(srs) != SRS:
        raise RuntimeError("expected the shared scalar bundle and parameters")
    compiler = IDENTITY["bundled_compiler"](ROOT, {"scalar": bundle})
    target = write(work / "target.json", dict(abiVersion=1, profile=PROFILE,
        bundleDirectory=str(bundle), trustedManifestSha256=MANIFEST,
        proofParametersSha256=DIGEST(srs), k=9, ttl=1))
    state = write(work / "state.json", {"state": {"total": "0"}})
    client = dict(abiVersion=1, policy=dict(networkId="undeployed", genesis=BOUNDED["GENESIS"],
        specVersion=BOUNDED["CHAIN"]["SPEC_VERSION"], transactionVersion=4, profile=PROFILE,
        maxDust="10000000000000000000000"), capabilities=dict(chain="localnet",
        funding="development", signing="approval", journal="store"))
    descriptor = write(work / "client.json", client)
    journal = work / "journal"
    journal.mkdir(mode=0o700)
    public = work / "public.json"
    lib = target_dir.resolve()
    subprocess.run(["cargo", "+1.100.0", "rustc", "--locked", "--offline", "--manifest-path",
                    "runtime/Cargo.toml", "--lib", "--features",
                    "localnet", "--crate-type", "cdylib"], cwd=ROOT,
                   env=dict(os.environ, CARGO_TARGET_DIR=str(lib)), check=True)
    host = work / "host"
    link("runtime/tests/witness_cpp_smoke.cpp", host, stage_library(work, lib / "debug" / LIBRARY))

    def execute(url):
        config = write(work / "localnet.json", dict(client, endpoint=url, timeoutMillis=30000,
            maxResponseBytes=67108864, maxReplayBlocks="100000", journalDirectory=str(journal),
            parameterCache=str(parameter_cache), parameterSource="https://srs.midnight.network/",
            dustSrsSha256=ESCROW["SRS"][12],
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
        return dict(report, compilerDigest=compiler, manifestSha256=MANIFEST, parametersSha256=DIGEST(srs),
                    circuitSha256=DIGEST(bundle / "circuit/entrypoint.zkir"),
                    entrypoint=FIXTURE["PREPARE"]["SCALAR"].name, k=9)

    return execute


def terminate(signum, _frame):
    raise SystemExit(128 + signum)
