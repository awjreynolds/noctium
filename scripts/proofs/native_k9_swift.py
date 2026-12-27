"""Run the original K9 proof selector in an isolated, unfunded macOS Swift package."""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CHAIN_PARAMETERS = ROOT / "runtime/tests/fixtures/ledger-parameters/development.params"
SELECTOR = "NoctiumTests.WitnessSessionTests/testK9PrivateClaimProofOnly"
CASE = "Test Case '-[" + SELECTOR.replace("/", " ") + "]'"
MARKER = "NOCTIUM_SWIFT_PRIVATE_CLAIM_PROOF_ONLY "


def require(ok, reason):
    if not ok:
        raise ValueError(f"Swift PrivateClaim check failed: {reason}")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def build(work, cargo):
    require(sys.platform == "darwin", "platform")
    require(platform.machine() == "arm64", "architecture")
    package = work / "package"
    scratch = work / "build"
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("NOCTIUM_SWIFT_", "DYLD_")) and k != "CARGO_BUILD_BUILD_DIR"}
    env.update(CARGO_TARGET_DIR=str(cargo), CARGO_NET_OFFLINE="true", RUSTUP_AUTO_INSTALL="0",
               CLANG_MODULE_CACHE_PATH=str(work / "clang"), SWIFTPM_MODULECACHE_OVERRIDE=str(work / "clang"),
               XDG_CACHE_HOME=str(work / "cache"))
    options = ["--disable-sandbox", "--disable-automatic-resolution", "--manifest-cache", "local",
               "--package-path", package, "--scratch-path", scratch, "--cache-path", work / "swift-cache"]
    subprocess.run(["bash", "sdk/swift/package.sh", package, "aarch64-apple-darwin"],
                   cwd=ROOT, env=env, check=True, capture_output=True, timeout=1200)
    subprocess.run(["swift", "build", *options, "--build-tests"], cwd=ROOT, env=env,
                   check=True, capture_output=True, timeout=600)
    listed = subprocess.run(["swift", "test", *options, "list", "--skip-build", "--disable-swift-testing"],
                            cwd=ROOT, env=env, check=True, capture_output=True, timeout=120)
    selectors = listed.stdout.decode().splitlines()
    require(selectors.count(SELECTOR) == 1, "proof selector")
    require(not any("testOriginalPrivateClaimLocalnet" in s for s in selectors), "localnet selector")
    archive = package / "CNoctium.xcframework/macos-arm64/libnoctium_runtime.a"
    [suite] = (scratch / "debug").glob("*.xctest")
    binary = suite / "Contents/MacOS" / suite.stem
    files = {"swiftRuntime": archive, "swiftTests": binary}
    require(all(path.is_file() and path.resolve().is_relative_to(work) for path in files.values()), "build outputs")
    return files


def decode(result, *, altered):
    lines = result.stdout.decode().splitlines()
    tests = [line for line in lines if line.startswith("Test Case ")]
    rows = [line[len(MARKER):] for line in lines if line.startswith(MARKER)]
    require(len(tests) == 2, "case count")
    require(tests[0] == CASE + " started.", "case start")
    if altered:
        require(result.returncode == 1, "negative exit")
        require(tests[1].startswith(CASE + " failed "), "negative case")
        require(not rows, "unexpected proof")
        require(result.stdout.count(b"nativeStatus(1)") == 1, "negative status")
        return None
    require(result.returncode == 0, "proof exit")
    require(tests[1].startswith(CASE + " passed "), "proof case")
    require(len(rows) == 1, "proof count")

    def unique(pairs):
        row = dict(pairs)
        require(len(row) == len(pairs), "duplicate field")
        return row

    report = json.loads(rows[0], object_pairs_hook=unique)
    require(type(report) is dict, "report object")
    require(not report.keys() & {"binaries", "alteredVerifierRefused", "alteredPlanRefused"}, "reserved fields")
    return report


def replay(work, fixture, cargo):
    files = build(work, cargo)
    pins = {key: digest(path) for key, path in files.items()}
    suite = files["swiftTests"].parents[2]

    def run(root, *, altered):
        env = {k: os.environ[k] for k in ("PATH", "DEVELOPER_DIR", "HOME", "TMPDIR") if k in os.environ}
        env["NOCTIUM_CLAIM_BUNDLE_ROLE"] = "deployment"
        env["NOCTIUM_SWIFT_PRIVATE_CLAIM_PROOF_FIXTURE"] = str(root)
        env["NOCTIUM_SWIFT_CHAIN_PARAMETERS"] = str(CHAIN_PARAMETERS)
        result = subprocess.run(["xcrun", "xctest", "-XCTest", SELECTOR, suite], cwd=work, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=360)
        return decode(result, altered=altered)

    report = run(fixture, altered=False)
    for name in ("keys/entrypoint.verifier", "plan/entrypoint.impact.json"):
        with tempfile.TemporaryDirectory(dir=work) as directory:
            copy = Path(directory) / "fixture"
            shutil.copytree(fixture, copy)
            payload = copy / "bundle" / name
            data = bytearray(payload.read_bytes())
            data[-1] ^= 1
            payload.write_bytes(data)
            run(copy, altered=True)
    require(pins == {key: digest(path) for key, path in files.items()}, "binary pins")
    return dict(report, binaries=pins, alteredVerifierRefused=True, alteredPlanRefused=True)
