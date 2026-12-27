#!/usr/bin/env python3
"""Replay the audited K9 bundle through Swift, Android, C++ and Rust SDKs.

Use --raw to name the public PrivateClaim development audit directory. This
offline comparison signs and submits no ledger transactions. Each SDK proves a
claim against a fresh local deployment. Only Rust checks the retained address
and states. No independent proof verification or statement comparison occurs.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
AUDIT = runpy.run_path(str(ROOT / "tests/check-private-claim-current.py"))
IDENTITY = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))
RECORD = AUDIT["PINS"]["private-claim-current"]
SYNTHETIC = "b88e5f53c9f28e734661ea4aa91a3029aefb55d37e59e2e5279d8c503ca6de20"
LEDGER_PACKAGE = next(release for release in json.loads((ROOT / "midnight-releases.json").read_bytes())["releases"]
                      if release["name"] == "ledger")["npm"]["@midnightntwrk/ledger-v10"]
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
NEGATIVES = ("secret", "path", "direction", "root", "nullifier")
COUNTS = dict(operations=21, guaranteedOperations=21, fallibleOperations=0, activityGroups=21,
              privateInputCount=5, publicTranscriptInputCount=75, publicTranscriptOutputCount=6)
HOSTS = {"swift": "macOS arm64", "android": "AOSP Android 35 ARM64 emulator",
         "cpp": "macOS arm64", "rust": "macOS arm64"}
MODES = {"rust": ("rust",), "both": ("swift", "android"), "swift": ("swift",), "rust-cpp": ("cpp", "rust"),
         "all": tuple(HOSTS)}
BINARIES = {"swift": {"swiftRuntime", "swiftTests"}, "android": {"androidAar", "androidApk"},
            "cpp": {"cppRuntime", "cppTests"}, "rust": {"rustRuntime", "rustTests"}}
read = AUDIT["read"]
unique = AUDIT["unique"]


def require(ok, reason):
    if not ok:
        raise ValueError(f"PrivateClaim host check failed: {reason}")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def valid_sha(value):
    return type(value) is str and re.fullmatch(r"[0-9a-f]{64}", value) and value != "0" * 64


def audit(raw):
    record = read(AUDIT["CURRENT"], RECORD)
    AUDIT["check"](record, read(AUDIT["LEDGER"], AUDIT["LEDGER_PIN"]))
    AUDIT["check_raw"](raw, record)
    return record


def keep_ledger_package(packages):
    packages[""]["dependencies"].pop("@midnightntwrk/zkir-v4")
    packages.pop("node_modules/@midnightntwrk/zkir-v4")
    require(packages[""]["dependencies"] == {"@midnightntwrk/ledger-v10": LEDGER_PACKAGE["version"]}, "ledger dependencies")
    installed = packages["node_modules/@midnightntwrk/ledger-v10"]
    require(all(installed[name] == value for name, value in LEDGER_PACKAGE.items()), "ledger package")
    return packages


def generate(work, raw, fixture):
    # Install only the ledger-v10 package of scripts/zkir, offline.
    # Preserve the JS verifier's relative createRequire() and record paths so
    # it cannot prefer an unrelated checkout installation over the staged one.
    tool = work / "node/scripts/zkir"
    tool.mkdir(parents=True)
    tests = work / "node/tests"
    tests.mkdir()
    for name in ("private-claim-current-state.mjs", "private-claim-current.json"):
        shutil.copyfile(ROOT / "tests" / name, tests / name)
    pins = "scripts/record-pins/private-claim.json"
    (work / "node" / pins).parent.mkdir(parents=True)
    shutil.copyfile(ROOT / pins, work / "node" / pins)
    lock = read(ROOT / "scripts/zkir/package-lock.json")
    packages = keep_ledger_package(lock["packages"])
    (tool / "package.json").write_text(json.dumps(packages[""]))
    (tool / "package-lock.json").write_text(json.dumps(lock))
    shutil.copyfile(ROOT / "scripts/zkir/claim-config.mjs", tool / "claim-config.mjs")
    subprocess.run(["npm", "ci", "--offline", "--ignore-scripts", "--no-audit", "--no-fund"],
                   cwd=tool, capture_output=True, check=True, timeout=90)
    ledger = tool / "node_modules/@midnightntwrk/ledger-v10"
    require(ledger.resolve(strict=True) == ledger, "ledger path")
    require(read(ledger / "package.json")["version"] == LEDGER_PACKAGE["version"], "ledger version")
    subprocess.run(["node", "claim-config.mjs", fixture / "synthetic-claim.json"], cwd=tool,
                   capture_output=True, check=True, timeout=60)
    require(digest(fixture / "synthetic-claim.json") == SYNTHETIC, "synthetic digest")
    result = subprocess.run(["node", "private-claim-current-state.mjs", "--raw", raw],
                            cwd=tests, capture_output=True, check=True, timeout=90)
    require(result.stdout.strip() == b"PrivateClaim state replay passed. One public nullifier inserted, "
            b"11 altered inputs rejected.", "generation result")


def target_bytes(material):
    descriptor = dict(abiVersion=1, profile=PROFILE, trustedManifestSha256=material["manifestSha256"],
                      proofParametersSha256=material["srsSha256"], k=9, ttl=2000000000)
    return AUDIT["encode"](descriptor)


def fixture_pins(fixture, material):
    bundle = fixture / "bundle"
    manifest = read(bundle / "manifest.json", material["manifestSha256"])
    pins = {"bundle/manifest.json": material["manifestSha256"], "srs": material["srsSha256"],
            "synthetic-claim.json": SYNTHETIC, "target.json": hashlib.sha256(target_bytes(material)).hexdigest()}
    for entry in manifest["entries"]:
        pins["bundle/" + entry["path"]] = entry["sha256"]
    return pins


def verify_fixture(fixture, pins):
    files = list(fixture.rglob("*"))
    require(not any(p.is_symlink() for p in files), "fixture link")
    require({str(p.relative_to(fixture)): digest(p) for p in files if p.is_file()} == pins, "fixture files")


def prepare_fixture(work, raw, material):
    fixture = work / "fixture"
    source = raw / "material/native-bundle"
    bundle = fixture / "bundle"
    bundle.mkdir(parents=True)
    shutil.copyfile(source / "manifest.json", bundle / "manifest.json")
    manifest = read(bundle / "manifest.json", material["manifestSha256"])
    # Only reviewed public entries may become app assets.
    for entry in manifest["entries"]:
        target = bundle / entry["path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / entry["path"], target)
    shutil.copyfile(raw / "params/bls_midnight_2p9", fixture / "srs")
    (fixture / "target.json").write_bytes(target_bytes(material))
    generate(work, raw, fixture)
    pins = fixture_pins(fixture, material)
    verify_fixture(fixture, pins)
    return fixture, pins


def build_checker(cargo):
    result = subprocess.run([
        "cargo", "+1.100.0", "build", "--locked", "--offline", "--target", "aarch64-apple-darwin",
        "--manifest-path", "runtime/Cargo.toml",
        "--bin", "noctium-runtime", "--message-format=json"],
        env=dict(os.environ, CARGO_TARGET_DIR=str(cargo), MACOSX_DEPLOYMENT_TARGET="13.0"),
        cwd=ROOT, capture_output=True, timeout=1200, check=True)
    rows = (json.loads(line) for line in result.stdout.splitlines())
    [exe] = [Path(row["executable"]) for row in rows
             if row.get("executable") and row["target"]["name"] == "noctium-runtime"]
    require(exe.resolve(strict=True).is_relative_to(cargo), "checker path")
    return exe


def stage_states(work, raw, fixture, record):
    deployment = read(raw / "execution/deployment.json", record["deploymentSha256"])
    require(deployment["address"] == record["audit"]["address"], "deployment address")
    state = work / "state"
    (state / "zkir").mkdir(parents=True)
    (state / "native-contract.json").write_text(json.dumps(dict(address=deployment["address"])))
    for name, source in (("source-plan.json", "bundle/plan/entrypoint.impact.json"),
                         ("noctium.json", "bundle/schema/noctium.json"),
                         ("zkir/claim.zkir", "bundle/circuit/entrypoint.zkir"),
                         ("runtime-config.json", "synthetic-claim.json")):
        shutil.copyfile(fixture / source, state / name)
    shutil.copyfile(raw / "material/chain.params", state / "ledger.params")
    for role, filename, observation in zip(("deployment", "call"), ("initial-state.bin", "predicted-state.bin"),
                                           record["audit"]["observations"], strict=True):
        receipt = deployment[role]["receipt"]
        require(receipt["transactionId"] == observation["transactionId"], "receipt transaction")
        require(receipt["contractAddress"] == deployment["address"], "receipt address")
        require(receipt["event"] == observation["event"], "receipt event")
        data = bytes(receipt["contractState"])
        require(hashlib.sha256(data).hexdigest() == observation["contractStateSha256"], "state digest")
        (state / filename).write_bytes(data)
    return state


def replay_states(checker, state, material):
    pin = digest(checker)
    initial, final = state / "initial-state.bin", state / "predicted-state.bin"
    prior, consumed = digest(initial), digest(final)

    def invoke(path=None):
        args = [checker, state]
        if path is not None:
            args.extend(["--check-state", path, "--expect-rejection"])
        return subprocess.run(args, cwd=state, capture_output=True, timeout=90)

    # The ordinary checker must first reproduce both states with the same inputs.
    positive = invoke()
    require(positive.returncode == 0, "positive exit")
    result = json.loads(positive.stdout, object_pairs_hook=unique)
    expected = dict(runtime="native Rust", nodeInvoked=False, runtimeProfile=PROFILE, zkirRelease="4.0.0-rc.2",
                    ledgerRevision=material["ledgerRevision"], zkirRevision=material["nativeSourceRevision"],
                    scope="plan evaluation, native state/transcripts, budgeting, checker preimage, "
                          "official circuit checking; no proof or transaction submission",
                    initialStateMatches=True, predictedStateMatches=True, predictedStateSha256=consumed,
                    negativeChecks=[dict(name=name, rejected=True, reason="native circuit assertion or preimage check failed") for name in NEGATIVES],
                    validCheck=True, deploymentFilesChecked=False, replayRejected=True, replayReason="native state transcript rejected (spent nullifier or state mismatch)", stateUnchangedOnRejection=True, **COUNTS)
    require(prior != consumed, "identical states")
    require(type(result) is dict and result.keys() == expected.keys(), "positive fields")
    for key, value in expected.items():
        require(AUDIT["encode"](result[key]) == AUDIT["encode"](value), f"positive {key}")

    # --expect-rejection refuses an executable claim; an arbitrary failure is insufficient.
    before = invoke(initial)
    require(before.returncode == 1, "initial exit")
    require(not before.stdout, "initial stdout")
    require(before.stderr.strip() == b"noctium-runtime: execution accepted supplied state", "initial diagnostic")
    after = invoke(final)
    expected = dict(runtime="native Rust", nodeInvoked=False, rejected=True, reason="native state transcript rejected (spent nullifier or state mismatch)",
                    scope="execution and official circuit checking against supplied state",
                    stateSha256=consumed, stateUnchangedOnRejection=True)
    require(after.returncode == 0, "consumed exit")
    require(AUDIT["encode"](json.loads(after.stdout, object_pairs_hook=unique))
            == AUDIT["encode"](expected), "consumed report")
    trailing = state / "trailing.bin"
    trailing.write_bytes(final.read_bytes() + b"\0")
    malformed = invoke(trailing)
    require(malformed.returncode == 1, "malformed exit")
    require(not malformed.stdout, "malformed stdout")
    require(malformed.stderr.startswith(b"noctium-runtime: invalid supplied contract state"), "malformed diagnostic")
    require(b"bytes remaining" in malformed.stderr, "remaining bytes")
    require((pin, prior, consumed) == (digest(checker), digest(initial), digest(final)), "replay pins")
    return dict(checkerSha256=pin, initialStateSha256=prior, finalStateSha256=consumed,
                deployment="retained audited address", counts=COUNTS, negativeCases=list(NEGATIVES),
                initialAccepted=True, exactStateTransition=True, negativeControls=len(NEGATIVES),
                replayRejected=True, stateUnchangedOnRejection=True, trailingBytesRefused=True, nodeInvoked=False)


def bundle_compiler(fixture, record):
    """Return the compiler of the fixture's bundle. The reviewed specification must name it."""
    manifest = read(fixture / "bundle/manifest.json", record["material"]["manifestSha256"])
    compiler = IDENTITY["manifest_compiler"]({"native-bundle": manifest})
    IDENTITY["check_compiler"](record["specification"], compiler)
    return compiler


def host_report(host, report, material):
    fixed = dict(status="proved", proofVerified=True, operation="PrivateClaim.claim", profile=PROFILE, k=9,
                 manifestSha256=material["manifestSha256"], proofParametersSha256=material["srsSha256"],
                 wrongSecretRejected=True, alteredPlanRefused=True, alteredVerifierRefused=True,
                 funded=False, submitted=False, transactionSubmitted=False)
    require(type(report) is dict and report.keys() == fixed.keys() | {"binaries", "publicIntentSha256"}, "report fields")
    for key, value in fixed.items():
        require(type(report[key]) is type(value) and report[key] == value, f"report {key}")
    binaries, intent = report["binaries"], report["publicIntentSha256"]
    require(type(binaries) is dict, "binary object")
    require(binaries.keys() == BINARIES[host], "binary roles")
    require(all(valid_sha(v) for v in binaries.values()), "binary digest")
    require(len(set(binaries.values())) == len(binaries), "duplicate binaries")
    require(valid_sha(intent), "intent digest")
    return dict(fixed, platform=HOSTS[host], binaries=binaries, publicIntentSha256=intent,
                deployment="fresh local SDK deployment", verification="SDK self-verification")


def replay(work, raw, *, mode="both", swift_only=False, aar=None, aar_sha256=None,
           cpp_library=None, cpp_library_sha256=None):
    require(mode in MODES, "host mode")
    require(not swift_only or mode == "both", "Swift mode")
    selected = MODES["swift" if swift_only else mode]
    require((aar is None) == (aar_sha256 is None), "AAR arguments")
    if aar is not None:
        require("android" in selected, "AAR selection")
        require(valid_sha(aar_sha256), "AAR pin")
        require(digest(aar) == aar_sha256, "AAR bytes")
    if "cpp" in selected:
        require(cpp_library is not None, "missing library")
        require(cpp_library.is_file(), "library file")
        require(not cpp_library.is_symlink(), "library link")
        require(valid_sha(cpp_library_sha256), "library pin")
        require(digest(cpp_library) == cpp_library_sha256, "library bytes")
    else:
        require(cpp_library is None, "unused library")
        require(cpp_library_sha256 is None, "unused library pin")
    record = audit(raw)
    material = record["material"]
    fixture, pins = prepare_fixture(work, raw, material)
    compiler = bundle_compiler(fixture, record)
    state = stage_states(work, raw, fixture, record)
    cargo = work / "cargo"
    reports = {}
    for host in selected:
        stage = work / host
        stage.mkdir()
        runner = runpy.run_path(str(HERE / f"native_k9_{host}.py"))["replay"]
        kwargs = {"cargo": cargo} if host in ("swift", "rust") else {}
        if host == "android" and aar is not None:
            kwargs.update(aar=aar, aar_sha256=aar_sha256)
        if host == "cpp":
            kwargs.update(library=cpp_library, library_sha256=cpp_library_sha256)
        verify_fixture(fixture, pins)
        report = host_report(host, runner(stage, fixture, **kwargs), material)
        verify_fixture(fixture, pins)
        if host == "android":
            if aar is not None:
                require(report["binaries"]["androidAar"] == aar_sha256 == digest(aar), "AAR result")
            report["aarSource"] = "caller-supplied with SHA-256" if aar else "built from checkout"
        if host == "cpp":
            require(report["binaries"]["cppRuntime"] == cpp_library_sha256 == digest(cpp_library), "library result")
        reports[host] = report
    # Native proof sessions randomize their public intents. Compare their pinned inputs.
    require(len({report["publicIntentSha256"] for report in reports.values()}) == len(reports), "duplicate intents")
    result = replay_states(build_checker(cargo), state, material)
    require(audit(raw) == record, "changed audit")
    return dict(scope="offline PrivateClaim development proofs and retained state replay",
                operation="PrivateClaim.claim", profile=PROFILE, k=9, reviewedRecordSha256=RECORD,
                compilerDigest=compiler,
                auditedSourceCommit=record["audit"]["sourceAudit"]["sourceCommit"],
                deploymentSha256=record["deploymentSha256"], syntheticInputsSha256=SYNTHETIC,
                nativeManifestSha256=material["manifestSha256"], proverKeySha256=material["proverKeySha256"],
                verifierKeySha256=material["verifierKeySha256"], planSha256=material["planSha256"],
                circuitSha256=material["callCircuitSha256"], hosts=reports, stateReplay=result,
                alteredPayloadScope="bundle digest rejection before proving",
                statementEquivalenceChecked=False, independentProofRevalidation=False,
                newFinalityVerified=False, releaseApproved=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--raw", required=True, type=Path)
    hosts = parser.add_mutually_exclusive_group()
    hosts.add_argument("--mode", choices=MODES, default="both",
                       help="SDK selection (default: Swift and Android)")
    hosts.add_argument("--swift-only", action="store_true", help="alias for --mode swift")
    parser.add_argument("--android-aar", type=Path)
    parser.add_argument("--android-aar-sha256")
    parser.add_argument("--cpp-library", type=Path, help="required macOS arm64 dylib for rust-cpp and all")
    parser.add_argument("--cpp-library-sha256", help="required SHA-256 of the supplied C++ runtime dylib")
    args = parser.parse_args()
    os.umask(0o077)
    for key in ("CARGO_BUILD_BUILD_DIR", "DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH",
                "DYLD_INSERT_LIBRARIES", "LD_LIBRARY_PATH", "LD_PRELOAD", "NODE_OPTIONS", "NODE_PATH"):
        os.environ.pop(key, None)
    os.environ.update(CARGO_NET_OFFLINE="true", RUSTUP_AUTO_INSTALL="0")
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    try:
        with tempfile.TemporaryDirectory(prefix="private-claim-hosts.", dir=base) as directory:
            result = replay(Path(directory), args.raw.resolve(strict=True), mode=args.mode, swift_only=args.swift_only,
                            aar=args.android_aar.resolve(strict=True) if args.android_aar else None,
                            aar_sha256=args.android_aar_sha256,
                            cpp_library=args.cpp_library.absolute() if args.cpp_library else None,
                            cpp_library_sha256=args.cpp_library_sha256)
    except (OSError, ValueError, TypeError, IndexError, KeyError, RuntimeError, subprocess.SubprocessError):
        sys.exit("Offline PrivateClaim host replay failed")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
