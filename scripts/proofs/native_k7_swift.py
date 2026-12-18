"""Build the macOS ARM64 Swift package and recover one acknowledged development call.

The combined K7 audit checks the bundle payloads and funding parameters, starts the
disposable node and verifies both receipts against that node before teardown.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
FINALITY = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-finality.py")))
MANIFEST = "700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc"
PROFILE = "midnight-ledger-9-zkir-3.2.1"
SELECTOR = "NoctiumTests.WitnessSessionTests/testDevelopmentTransactionRecoversTypedPrivateCommit"
CASE = "Test Case '-[" + SELECTOR.replace("/", " ") + "]'"
MARKER = "NOCTIUM_SWIFT_RECEIPTS "
CALLBACKS = ["cache", "cache", "lookup", "cache", "lookup"]


def require(condition):
    if not condition:
        raise ValueError("invalid Swift K7 replay")


def receipts(output):
    """Never forward XCTest diagnostics, private journal data or raw callback payloads."""
    lines = output.decode().splitlines()
    cases = [line for line in lines if line.startswith("Test Case ")]
    require(len(cases) == 2 and cases[0] == CASE + " started." and cases[1].startswith(CASE + " passed "))
    [raw] = [line[len(MARKER):] for line in lines if line.startswith(MARKER)]
    report = json.loads(raw, object_pairs_hook=FINALITY["unique"])
    flags = {"staleReplyRejected", "sameTransactionBytes", "privateAcknowledged", "sourcePrivateValueMatched"}
    require(type(report) is dict and set(report) ==
            flags | {"callbacks", "recoveredTransactionId", "deployment", "call"})
    require(all(report[key] is True for key in flags) and report["callbacks"] == CALLBACKS)
    pair = {key: report[key] for key in ("deployment", "call")}
    for row in pair.values():
        require(type(row) is dict and set(row) == FINALITY["FIELDS"] | {"intentId", "contractStateBytes"})
        require(type(row["contractStateBytes"]) is int and row["contractStateBytes"] == 1482)
        require(type(row["intentId"]) is str and re.fullmatch("[a-f0-9]{64}", row["intentId"]))
    require(report["recoveredTransactionId"] == pair["call"]["transactionId"] and
            pair["deployment"]["intentId"] != pair["call"]["intentId"])
    FINALITY["validate"]({key: {k: row[k] for k in FINALITY["FIELDS"]} for key, row in pair.items()})
    return pair


def build(work):
    require(sys.platform == "darwin" and platform.machine() == "arm64")
    package, scratch = work / "package", work / "build"
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("NOCTIUM_SWIFT_", "DYLD_")) and k != "CARGO_BUILD_BUILD_DIR"}
    env.update(CARGO_TARGET_DIR=str(work / "cargo"), CARGO_NET_OFFLINE="true", RUSTUP_AUTO_INSTALL="0",
               CLANG_MODULE_CACHE_PATH=str(work / "clang"), SWIFTPM_MODULECACHE_OVERRIDE=str(work / "clang"),
               XDG_CACHE_HOME=str(work / "cache"))
    options = ["--disable-sandbox", "--disable-automatic-resolution", "--skip-update", "--manifest-cache", "local",
               "--package-path", package, "--scratch-path", scratch, "--cache-path", work / "swift-cache"]
    subprocess.run(["bash", "sdk/swift/package.sh", "--localnet", package, "aarch64-apple-darwin"],
                   cwd=ROOT, env=env, check=True, capture_output=True, timeout=1200)
    subprocess.run(["swift", "build", *options, "--build-tests"], cwd=ROOT, env=env,
                   check=True, capture_output=True, timeout=600)
    listed = subprocess.run(["swift", "test", *options, "list", "--skip-build", "--disable-swift-testing"],
                            cwd=ROOT, env=env, check=True, capture_output=True, timeout=120)
    require(listed.stdout.decode().splitlines().count(SELECTOR) == 1)
    archive = package / "CNoctium.xcframework/macos-arm64/libnoctium_runtime.a"
    [suite] = (scratch / "debug").glob("*.xctest")
    binary = suite / "Contents/MacOS" / suite.stem
    files = {"swiftRuntime": archive, "swiftTests": binary}
    require(all(path.is_file() and path.resolve().is_relative_to(work) for path in files.values()))
    return files


def prepare(work, bundle, params):
    require(hashlib.sha256((bundle / "manifest.json").read_bytes()).hexdigest() == MANIFEST)
    srs = (params / "bls_midnight_2p7").read_bytes()
    require(hashlib.sha256(srs).hexdigest() == FINALITY["SRS"])
    files = build(work)
    fixture = work / "fixture"
    fixture.mkdir(mode=0o700)
    (fixture / "srs").write_bytes(srs)
    target = dict(abiVersion=1, profile=PROFILE, trustedManifestSha256=MANIFEST,
                  proofParametersSha256=FINALITY["SRS"], k=7, ttl=1, bundleDirectory=str(bundle))
    client = dict(abiVersion=1, policy=dict(networkId="undeployed", genesis=FINALITY["GENESIS"],
                  specVersion=2001100, transactionVersion=4, profile=PROFILE, maxDust="10000000000000000000000"),
                  capabilities=dict(chain="localnet", funding="development", signing="approval", journal="store"))
    (fixture / "target.json").write_text(json.dumps(target))
    (fixture / "client.json").write_text(json.dumps(client))

    def run(endpoint):
        require(endpoint == FINALITY["ENDPOINT"])
        config = dict(client, endpoint=endpoint, timeoutMillis=30000, maxResponseBytes=67108864,
                      maxReplayBlocks="100000", parameterCache=str(params), publicDevelopmentGenesis=True,
                      parameterSource="https://srs.midnight.network/",
                      dustSrsSha256="d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803")
        with (fixture / "localnet.json").open("x") as stream:
            json.dump(config, stream)
        env = {k: os.environ[k] for k in ("PATH", "DEVELOPER_DIR", "HOME", "TMPDIR") if k in os.environ}
        env["NOCTIUM_SWIFT_LOCALNET_FIXTURE"] = str(fixture)
        suite = files["swiftTests"].parents[2]
        result = subprocess.run(["xcrun", "xctest", "-XCTest", SELECTOR, suite], cwd=work, env=env,
                                check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
        return receipts(result.stdout)

    return run, files
