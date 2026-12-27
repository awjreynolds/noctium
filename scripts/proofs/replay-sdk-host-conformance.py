#!/usr/bin/env python3
"""Run one SDK host on the shared K7 corpus and write its conformance report.

The host proves tests/fixtures/k7-rust-swift-corpus.json offline and refuses the
invalid cases. An independent Rust test then verifies and describes its public
intent. On a disposable development ledger the host loses its call submit reply,
recovers the same transaction, and a separate Rust auditor checks both receipts.

Source scripts/noctium-dev-env.sh and set NOCTIUM_REPLAY_PARAMETERS and
NOCTIUM_TYPED_WITNESS_BUNDLE first. Each run builds in its own Cargo target, because
another worktree can replace the outputs of a shared one between build and use.
--target names a directory that no other build writes to until the run ends, so
that several runs of the same source can share it. node and browser need --archive. browser also
needs --live, the summary that sdk/typescript/test/localnet.py writes to stderr
for the same archive, and CHROME. Compare reports with sdk_host_conformance.py.
"""

import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
import secrets
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
import types

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def load(path):
    return runpy.run_path(str(path))


FORMAT = load(HERE / "sdk_host_conformance.py")
AUDIT = load(HERE / "replay-native-k7-audit.py")
FINALITY, CPP, CHAIN = AUDIT["FINALITY"], AUDIT["CPP"], AUDIT["CHAIN"]
OPERATION, CALLBACKS, HOSTS = FORMAT["OPERATION"], FORMAT["CALLBACKS"], FORMAT["HOSTS"]
MANIFEST, SRS = OPERATION["manifestSha256"], OPERATION["parametersSha256"]
CORPUS = ROOT / FORMAT["CORPUS"]
CHAIN_PARAMETERS = ROOT / "runtime/tests/fixtures/ledger-parameters/development.params"
DIGEST = AUDIT["digest"]
RUST_TEST = "rust_host_runs_the_shared_corpus"
INTENT_TEST = "public_intent_describes_one_verified_statement"
SWIFT_PROOF = "NoctiumTests.WitnessSessionTests/testAuthenticatedWitnessProvesLocally"
SWIFT_CANCEL = (
    "NoctiumTests.WitnessHandoffTests/testAuthenticatedWitnessHandoffAndProofCancellation"
)
SWIFT_LOSS = "NoctiumTests.WitnessSessionTests/testDevelopmentTransactionRecoversLostSubmitReply"
SIMULATOR_TARGET = "aarch64-apple-ios-sim"
# The runtime reads the K7 proof parameters and the development funding files.
FUNDED = ("bls_midnight_2p9", "bls_midnight_2p12", *CPP["ESCROW"]["DUST"])
PARAMETERS = dict.fromkeys(HOSTS, FUNDED) | {
    "cpp": (*FUNDED, "bls_midnight_2p10"),  # It also offers the wrong parameters.
    "browser": ("bls_midnight_2p9",),
}


def require(condition, stage):
    if not condition:
        raise ValueError(f"SDK host conformance failed: {stage}")


def parse(raw):
    return json.loads(raw, object_pairs_hook=FINALITY["unique"])


def run(stage, command, **options):
    """Host output can contain private state. Name the failed stage only."""
    options = {
        "cwd": ROOT,
        "timeout": 1800,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.DEVNULL,
    } | options
    try:
        return subprocess.run([str(part) for part in command], check=True, **options).stdout
    except (OSError, subprocess.SubprocessError):
        raise ValueError(f"SDK host conformance failed: {stage}") from None


def marked(output, marker):
    [line] = [row for row in output.decode().splitlines() if row.startswith(marker)]
    return parse(line[len(marker) :])


def marked_json(output):
    [line] = [row for row in output.splitlines() if row.startswith(b"{")]
    return parse(line)


def desktop():
    name = {"Darwin": "macOS"}.get(platform.system(), platform.system())
    return f"{name} {platform.machine()}"


def rust_test(context, name, **env):
    output = run(
        name,
        [context.rust_tests, "--ignored", "--exact", name, "--nocapture", "--color", "never"],
        env=dict(
            os.environ,
            NOCTIUM_WITNESS_PUBLIC_BUNDLE=str(context.bundle),
            NOCTIUM_WITNESS_PUBLIC_PARAMETERS=str(context.srs),
            NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256=MANIFEST,
            NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256=SRS,
            **env,
        ),
    )
    require(output.splitlines().count(f"test {name} ... ok".encode()) == 1, name)
    return marked_json(output)


def refusals(report, checks, flags):
    """Require the host's own flag for each refusal and name the check that set it."""
    for flag in flags:
        require(report.get(flag) is True, flag)
    return {name: {"refused": True, "check": checks[name]} for name in FORMAT["REFUSALS"]}


def write_intent(context, value):
    data = bytes.fromhex(value["publicIntentHex"])
    require(value["publicIntentSha256"] == hashlib.sha256(data).hexdigest(), "public intent digest")
    path = context.work / "host.intent"
    path.write_bytes(data)
    return path


def measure(artifacts):
    """Digest each file. The browser names an auditor that ran before this command."""
    return {
        name: value if isinstance(value, str) else DIGEST(value)
        for name, value in artifacts.items()
    }


def proof_seconds(report, elapsed):
    """Check the proof time that a mobile test measured inside a run of this length."""
    seconds = report.get("proveLocallySeconds")
    require(type(seconds) in (int, float) and 0.001 <= seconds <= elapsed, "proof time")
    return round(seconds, 3)


def host(platform_name, offline, live, artifacts, submission):
    return types.SimpleNamespace(
        platform=platform_name,
        offline=offline,
        live=live,
        artifacts=artifacts,
        submission=submission,
    )


def descriptors(context, bundle=None):
    target = dict(
        abiVersion=1,
        profile=OPERATION["profile"],
        trustedManifestSha256=MANIFEST,
        proofParametersSha256=SRS,
        k=OPERATION["k"],
        ttl=2_000_000_000,
    )
    proof = dict(target, proofServiceCapability="host.prover", maxResponseBytes=1_048_576)
    return dict(target, bundleDirectory=str(bundle or context.bundle)), proof


def rust_host(context):
    test = AUDIT["build"](context.target, "test", "test", "typed_witness_localnet")

    def offline():
        output = context.work / "rust"
        output.mkdir()
        report = rust_test(
            context, RUST_TEST, NOCTIUM_HOST_OUTPUT=str(output), NOCTIUM_HOST_CORPUS=str(CORPUS)
        )
        name = "sdk_host_conformance::" + RUST_TEST
        flags = (
            "wrongArtifactRejected",
            "staleReplyRejected",
            "crossedReplyRejected",
            "cancelledRequestRejected",
        )
        return (
            output / "rust.intent",
            report["callbacks"],
            refusals(report, dict.fromkeys(FORMAT["REFUSALS"], name), flags),
        )

    def live(endpoint):
        journal = context.work / "rust-journal"
        journal.mkdir(mode=0o700)
        output = run(
            "Rust recovery",
            [test, "--ignored", "--exact", AUDIT["SELECTOR"], "--nocapture", "--color", "never"],
            env=dict(
                os.environ,
                NOCTIUM_TYPED_WITNESS_BUNDLE=str(context.bundle),
                NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256=MANIFEST,
                NOCTIUM_TYPED_WITNESS_NODE=endpoint,
                NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE=str(context.params),
                NOCTIUM_TYPED_WITNESS_JOURNAL=str(journal),
            ),
        )
        return AUDIT["host_pair"]("rust", AUDIT["rust_report"](output))

    return host(
        desktop(),
        offline,
        live,
        {"offline": context.rust_tests, "live": test},
        "typed_witness_localnet::" + AUDIT["SELECTOR"],
    )


def cpp_host(context):
    recovery = context.work / "cpp"
    recovery.mkdir()
    execute = CPP["prepare"](
        recovery, bundle=context.bundle, parameter_cache=context.params, target_dir=context.target
    )
    smoke, runtime = context.work / "public-smoke", recovery / "runtime" / context.library
    source = "runtime/tests/witness_public_cpp_smoke.cpp"
    CPP["link"](source, smoke, runtime, "-I", "runtime/include")

    def offline():
        lines = (*descriptors(context), parse(CORPUS.read_bytes()))
        text = "".join(json.dumps(line, separators=(",", ":")) + "\n" for line in lines)
        report = parse(
            run(
                "C++ proof",
                [
                    smoke,
                    context.bundle / "witness/entrypoint.control.json",
                    context.srs,
                    CHAIN_PARAMETERS,
                ],
                input=text.encode(),
            )
        )
        flags = (
            "wrongArtifactRejected",
            "staleReplyRejected",
            "crossedCallbackRejected",
            "cancelledRequestRejected",
        )
        return (
            write_intent(context, report["proof"]),
            report["callbacks"],
            refusals(report, dict.fromkeys(FORMAT["REFUSALS"], "witness_public_cpp_smoke"), flags),
        )

    def live(endpoint):
        report = execute(endpoint)
        require(
            type(report["callSubmitDispatches"]) is int and report["callSubmitDispatches"] == 1,
            "C++ submit count",
        )
        return AUDIT["host_pair"]("cpp", report)

    return host(
        desktop(),
        offline,
        live,
        {"offline": smoke, "live": recovery / "host", "runtime": runtime},
        "witness_cpp_smoke native",
    )


def web_package(context, member):
    """Unpack an archive built from this checkout and compile the shared application against it."""
    module = load(HERE / "replay-typescript-rust-k7.py")
    run(
        "native library",
        [
            "cargo",
            "+1.100.0",
            "rustc",
            "--locked",
            "--offline",
            "--manifest-path",
            "runtime/Cargo.toml",
            "--lib",
            "--features",
            "localnet",
            "--crate-type",
            "cdylib",
        ],
    )
    fixture, work = context.work / "web-fixture", context.work / "web"
    fixture.mkdir()
    work.mkdir()
    (fixture / "bundle").symlink_to(context.bundle)
    shutil.copyfile(context.srs, fixture / "srs")
    runtime = context.target / "debug" / context.library
    require(context.archive is not None, "node and browser need --archive")
    pins = module["setup"](
        work,
        types.SimpleNamespace(
            archive=context.archive,
            archive_sha256=DIGEST(context.archive),
            runtime=runtime,
            runtime_sha256=DIGEST(runtime),
            fixture=fixture,
        ),
    )
    package = load(ROOT / "sdk/typescript/test/check-replay-package.py")
    package["verify_sources"](work, pins)
    package["verify_native"](work, pins, member)
    return module, work, pins


def web_offline(context, module, work, name, command, **env):
    output = run(
        f"{name} proof", command, cwd=work if name == "node" else ROOT, env=dict(os.environ, **env)
    )
    module["check_host"](work, name, output)
    script = {"node": "sdk/node", "chrome": "sdk/web"}[name] + "/tests/proof-replay.mjs"
    # The script asserts every refusal before it prints this report.
    report = parse(output)
    return (
        work / f"{name}.intent",
        report["calls"],
        refusals(
            report,
            dict.fromkeys(FORMAT["REFUSALS"], script),
            ("passed", "staleReplyRejected", "pendingCancellation"),
        ),
    )


def node_host(context):
    module, work, _ = web_package(context, "node/noctium_node.node")
    test, package = ROOT / "sdk/typescript/test/proof", work / "node_modules/@noctium/sdk"
    shutil.copyfile(test / "recover.ts", work / "recover.ts")
    run(
        "recovery application build",
        [
            ROOT / "sdk/typescript/node_modules/.bin/tsc",
            "--strict",
            "--exactOptionalPropertyTypes",
            "--noUncheckedIndexedAccess",
            "--module",
            "NodeNext",
            "--target",
            "ES2022",
            "--lib",
            "ES2022,ESNext.Disposable",
            "--outDir",
            work / "web",
            work / "recover.ts",
        ],
    )
    shutil.copyfile(ROOT / "sdk/node/tests/localnet-replay.mjs", work / "native.mjs")
    shutil.copyfile(ROOT / "sdk/node/tests/replay-worker.mjs", work / "replay-worker.mjs")
    shutil.copyfile(test / "scalar-fixture.mjs", work / "scalar-fixture.mjs")
    policy = dict(
        networkId="undeployed",
        genesis=FINALITY["GENESIS"],
        specVersion=FINALITY["CHAIN"]["SPEC_VERSION"],
        transactionVersion=4,
        profile=OPERATION["profile"],
        maxDust="10000000000000000000000",
    )
    # The same public descriptor serves both TypeScript workers in localnet.py.
    capabilities = dict(
        chain="localnet", funding="development", signing="approval", journal="browser"
    )
    (work / "web/client.json").write_text(
        json.dumps(dict(abiVersion=1, policy=policy, capabilities=capabilities))
    )
    runtime, addon = work / "libnoctium_runtime.dylib", package / "node/noctium_node.node"

    def offline():
        return web_offline(
            context,
            module,
            work,
            "node",
            ["node", "sdk/node/tests/proof-replay.mjs", work / "web", module["CAPTURE"]],
            NOCTIUM_RUNTIME=str(runtime),
            NOCTIUM_REPLAY_FIXTURE=str(work),
        )

    def live(endpoint):
        report = parse(
            run(
                "Node recovery",
                ["node", work / "native.mjs"],
                cwd=work,
                env=dict(
                    os.environ,
                    NOCTIUM_REPLAY_ENDPOINT=endpoint,
                    NOCTIUM_REPLAY_RUNTIME=str(runtime),
                    NOCTIUM_REPLAY_ADDON=str(addon),
                    NOCTIUM_REPLAY_WORK=str(work),
                    NOCTIUM_REPLAY_FIXTURE=str(work),
                    NOCTIUM_REPLAY_PARAMETERS=str(context.params),
                    NOCTIUM_FRESH_APP=str(work / "web/app.js"),
                    NOCTIUM_ACK_MODE="lost",
                    NOCTIUM_REPLAY_APP=str(work / "web/recover.js"),
                ),
            )
        )
        evidence = load(ROOT / "sdk/typescript/test/replay_evidence.py")
        evidence["host_height"]({"manifestSha256": MANIFEST}, "node", report, True)
        require(
            report["providerCalls"] == CALLBACKS
            and report["fixture"]["addonSha256"] == DIGEST(addon)
            and report["fixture"]["runtimeSha256"] == DIGEST(runtime),
            "Node build",
        )
        return FINALITY["validate"](report["finality"])

    return host(
        f"{desktop()}, Node {run('Node version', ['node', '--version']).decode().strip()}",
        offline,
        live,
        {"archive": work / "sdk.tgz", "addon": addon, "runtime": runtime},
        "sdk/node/tests/localnet-replay.mjs lost acknowledgement",
    )


def browser_receipts(path, archive):
    """Read the receipts that localnet.py audited on its ledger, and its auditor's digest."""
    summary = parse(path.read_bytes())
    require(summary["buildSha256"]["archive"] == archive, "live run used another archive")
    pair = FINALITY["validate"](summary["publicReceipts"]["dropped"]["browser"])
    FINALITY["after_start"](pair, summary["startHeads"]["dropped"]["browser"])
    return pair, summary["buildSha256"]["receiptAuditor"]


def browser_host(context):
    require(context.live is not None, "browser needs --live")
    receipts, auditor = browser_receipts(context.live, DIGEST(context.archive))
    chrome = os.environ["CHROME"]
    module, work, _ = web_package(context, "web/noctium_witness_bg.wasm")

    def offline():
        return web_offline(
            context,
            module,
            work,
            "chrome",
            [
                sys.executable,
                "-B",
                "sdk/web/tests/proof-replay.py",
                work / "web",
                chrome,
                module["CAPTURE"],
            ],
        )

    version = run("Chrome version", [chrome, "--version"]).decode().strip()
    return host(
        f"{desktop()}, {version}",
        offline,
        lambda _endpoint: receipts,
        {
            "archive": work / "sdk.tgz",
            "wasm": work / "web/noctium_witness_bg.wasm",  # Chrome loads this copy.
            "auditor": auditor,
        },
        "sdk/web/tests/transaction-replay.mjs lost acknowledgement",
    )


def swift_offline(context, execute):
    """Run the proof and cancellation tests from the package built for the ledger run."""
    fixture = context.work / "swift-proof"
    fixture.mkdir()
    shutil.copyfile(context.srs, fixture / "srs")
    (fixture / "target.json").write_text(json.dumps(descriptors(context)[0]))
    started = time.monotonic()
    output = execute(
        (SWIFT_PROOF, SWIFT_CANCEL),
        {
            "NOCTIUM_SWIFT_PROOF_FIXTURE": str(fixture),
            "NOCTIUM_SWIFT_CROSS_HOST_CORPUS": str(CORPUS),
            "NOCTIUM_SWIFT_CHAIN_PARAMETERS": str(CHAIN_PARAMETERS),
        },
    )
    elapsed, text = time.monotonic() - started, output.decode()
    for selector in (SWIFT_PROOF, SWIFT_CANCEL):
        case = re.escape("Test Case '-[" + selector.replace("/", " ") + "]' passed ")
        require(len(re.findall("^" + case, text, re.MULTILINE)) == 1, "Swift test " + selector)
    report = marked(output, "NOCTIUM_SWIFT_STATEMENT ")
    proof_seconds(report, elapsed)
    checks = dict.fromkeys(FORMAT["REFUSALS"], SWIFT_PROOF) | {"cancellation": SWIFT_CANCEL}
    flags = ("wrongArtifactRejected", "staleReplyRejected", "crossedReplyRejected")
    return (
        write_intent(context, report["intent"]),
        report["callbacks"],
        refusals(report, checks, flags),
    )


def swift_live(report):
    return AUDIT["host_pair"]("swift", report, drop_package_submit=True)


def swift_macos_host(context):
    module, work = load(HERE / "native_k7_swift.py"), context.work / "swift"
    work.mkdir()
    (work / "cargo").symlink_to(context.target)
    recover, files = module["prepare_lost_submit"](work, context.bundle, context.params)
    suite = files["swiftLossTests"].parents[2]

    def execute(selectors, env):
        keep = {
            key: os.environ[key]
            for key in ("PATH", "DEVELOPER_DIR", "HOME", "TMPDIR")
            if key in os.environ
        }
        return run(
            "Swift tests",
            ["xcrun", "xctest", "-XCTest", ",".join(selectors), suite],
            cwd=work,
            env=keep | env,
            stderr=subprocess.STDOUT,
        )

    return host(
        desktop(),
        lambda: swift_offline(context, execute),
        lambda endpoint: swift_live(recover(endpoint)),
        files,
        SWIFT_LOSS,
    )


@contextlib.contextmanager
def simulator():
    """Create, boot and delete one device. Never touch a device that already exists."""
    runtimes = parse(run("simulator runtimes", ["xcrun", "simctl", "list", "-j", "runtimes"]))
    ios = [row for row in runtimes["runtimes"] if row["isAvailable"] and row["platform"] == "iOS"]
    require(ios, "no iOS simulator runtime is installed")
    runtime = max(ios, key=lambda row: [int(part) for part in row["version"].split(".")])
    phones = [
        row["identifier"]
        for row in runtime["supportedDeviceTypes"]
        if row["productFamily"] == "iPhone"
    ]
    device = (
        run(
            "simulator create",
            [
                "xcrun",
                "simctl",
                "create",
                "noctium-conformance-" + secrets.token_hex(4),
                phones[-1],
                runtime["identifier"],
            ],
        )
        .decode()
        .strip()
    )
    try:
        run("simulator boot", ["xcrun", "simctl", "bootstatus", device, "-b"], timeout=600)
        yield device, runtime["version"]
    finally:
        subprocess.run(["xcrun", "simctl", "shutdown", device], check=False, capture_output=True)
        run("simulator delete", ["xcrun", "simctl", "delete", device])


def swift_simulator_host(context):
    module, work = load(HERE / "native_k7_swift.py"), context.work / "simulator"
    work.mkdir()
    package, derived = work / "package", work / "derived"
    run(
        "simulator package",
        ["bash", "sdk/swift/package.sh", "--localnet", package, SIMULATOR_TARGET],
    )
    module["add_submit_loss"](package)
    device, version = context.cleanup.enter_context(simulator())
    build = [
        "xcodebuild",
        "-scheme",
        "Noctium",
        "-destination",
        f"id={device}",
        "-derivedDataPath",
        derived,
        "-parallel-testing-enabled",
        "NO",
    ]
    run(
        "simulator test build",
        [*build, "build-for-testing"],
        cwd=package,
    )
    [binary] = derived.glob("Build/Products/*-iphonesimulator/NoctiumTests.xctest/NoctiumTests")
    archive = package / "CNoctium.xcframework/ios-arm64-simulator/libnoctium_runtime.a"

    def execute(selectors, env):
        only = ["-only-testing:" + name.replace(".", "/", 1) for name in selectors]
        passed = {"TEST_RUNNER_" + key: value for key, value in env.items()}
        return run(
            "simulator tests",
            [*build, *only, "test-without-building"],
            cwd=package,
            env=dict(os.environ, **passed),
            stderr=subprocess.STDOUT,
        )

    def live(endpoint):
        fixture = module["development_fixture"](work, context.bundle, context.params, endpoint)
        output = execute((SWIFT_LOSS,), {"NOCTIUM_SWIFT_LOCALNET_FIXTURE": str(fixture)})
        return swift_live(module["receipts"](output, lost_submit=True))

    return host(
        f"iOS {version} simulator arm64",
        lambda: swift_offline(context, execute),
        live,
        {"runtime": archive, "tests": binary},
        SWIFT_LOSS,
    )


def build_android(context, module, env):
    """Build both apps for an emulator or a phone from one Rust archive in this run's target."""
    work = context.work / "android"
    work.mkdir()
    (work / "cargo").symlink_to(context.target)
    recover, files = module["prepare_lost_submit"](work, context.bundle, context.params, env=env)
    apk = work / "witness.apk"
    module["command"](
        [
            "bash",
            "sdk/android/tests/package-smoke.sh",
            work / "base.aar",
            module["PLAN"],
            apk,
            work / "fixture",
            CORPUS,
        ],
        env,
        240,
    )
    return recover, {**files, "runtime": module["runtime_archive"](work), "witnessApk": apk}


def android_host(context):
    module = load(HERE / "native_k7_android.py")
    env = module["environment"](context.work / "android")
    recover, artifacts = build_android(context, module, env)
    apk = artifacts["witnessApk"]

    def offline():
        started = time.monotonic()
        report = module["run_emulator"](
            env, apk, FINALITY["ENDPOINT"], component=".WitnessSmoke", read=module["witness_report"]
        )
        proof_seconds(report, time.monotonic() - started)
        flags = (
            "wrongArtifactRejected",
            "staleReplyRejected",
            "crossedReplyRejected",
            "cancelledRequestRejected",
        )
        return (
            write_intent(context, report["intent"]),
            report["callbacks"],
            refusals(report, dict.fromkeys(FORMAT["REFUSALS"], "WitnessSmoke"), flags),
        )

    def live(endpoint):
        return AUDIT["host_pair"]("android", recover(endpoint), drop_package_submit=True)

    return host(
        "AOSP Android 35 emulator arm64",
        offline,
        live,
        artifacts,
        "DevelopmentSmoke noctiumLostSubmit",
    )


RUNNERS = {
    "rust": rust_host,
    "cpp": cpp_host,
    "node": node_host,
    "browser": browser_host,
    "swift-macos": swift_macos_host,
    "swift-ios-simulator": swift_simulator_host,
    "android-emulator": android_host,
}


def wait_for_ledger_port():
    """Another project may be using the port. Never stop its ledger."""
    while True:
        with socket.socket() as probe:
            if probe.connect_ex(("127.0.0.1", 39944)) != 0:
                return
        print("Waiting for port 39944", file=sys.stderr, flush=True)
        time.sleep(15)


def finalize(context, name, selected):
    if name == "browser":
        return selected.live(None)
    # Builds and proofs take minutes, so an earlier check says nothing about the port now.
    wait_for_ledger_port()
    with CHAIN["disposable_node"](f"noctium-host-{name}-") as endpoint:
        start = FINALITY["capture_start"](endpoint)
        return FINALITY["verify"](
            endpoint, selected.live(endpoint), context.auditor, context.srs, start=start
        )


def prepare_inputs(context, name):
    """Copy the files that this host reads. Name a missing one before anything is built."""
    context.bundle, context.params = AUDIT["prepare_inputs"](context.work, PARAMETERS[name])
    context.srs = context.params / "bls_midnight_2p9"


def replay(context, name):
    source = FORMAT["source_digest"](name)
    require(DIGEST(CORPUS) == OPERATION["corpusSha256"], "shared corpus")
    prepare_inputs(context, name)
    compiler = FORMAT["IDENTITY"]["bundled_compiler"](ROOT, {"scalar": context.bundle})
    context.library = CPP["LIBRARY"]
    context.rust_tests = AUDIT["build"](context.target, "test", "test", "sdk_host_conformance")
    if name != "browser":  # localnet.py audited the browser's receipts on its own ledger.
        context.auditor = AUDIT["build"](
            context.target, "build", "example", "sdk_scalar_receipt_audit"
        )
    print(f"Building {name}", file=sys.stderr, flush=True)
    selected = RUNNERS[name](context)
    # This program verifies the host's intent and writes the statement, encoding and call data.
    selected.artifacts["verifier"] = context.rust_tests
    if name != "browser":
        selected.artifacts["auditor"] = context.auditor
    artifacts = measure(selected.artifacts)
    print(f"Proving the shared corpus on {name}", file=sys.stderr, flush=True)
    intent, callbacks, refused = selected.offline()
    described = rust_test(context, INTENT_TEST, NOCTIUM_HOST_INTENT=str(intent))
    print(f"Recovering a lost submit reply on {name}", file=sys.stderr, flush=True)
    pair = finalize(context, name, selected)
    require(
        artifacts == measure(selected.artifacts) and source == FORMAT["source_digest"](name),
        "source or build changed during the run",
    )
    report = {
        "format": FORMAT["FORMAT"],
        "schemaVersion": 1,
        "host": name,
        "evidence": HOSTS[name],
        "platform": selected.platform,
        "source": source,
        "compilerDigest": compiler,
        "artifacts": artifacts,
        "operation": OPERATION,
        "statement": {"proofVerified": True, "callbacks": callbacks, **described["statement"]},
        "encoding": {
            key: described["encoding"][key] for key in ("canonical", "bytes", "publicIntentSha256")
        },
        "callData": described["callData"],
        "finalizedState": {"stateBytes": FORMAT["STATE_BYTES"], "receiptAudit": "rust", **pair},
        "refusals": refused,
        # Every live selector asserts Uncertain, one call broadcast and recovery by this ID.
        "submission": {
            "outcome": "uncertain",
            "broadcasts": 1,
            "recoveredTransactionId": pair["call"]["transactionId"],
            "check": selected.submission,
        },
    }
    FORMAT["check_report"](report)
    return report


def refuse_shared_target(target):
    """Other builds in this checkout and in the main one write to these targets.

    A CI job may name its own CARGO_TARGET_DIR, so only the location decides.
    """
    for checkout in {ROOT, Path(os.environ.get("NOCTIUM_CHECKOUT") or ROOT)}:
        shared = (checkout / "runtime/target").resolve()
        for path in (target, *target.parents):
            # Two spellings can name one directory on a case-insensitive disk.
            same = path == shared or (path.exists() and shared.exists() and path.samefile(shared))
            require(not same, f"--target {target} is in the shared Cargo target {shared}")


def private_target(work, chosen=None):
    """Give this process and every build it starts one Cargo target of its own."""
    target = (chosen or work / "cargo").resolve()
    refuse_shared_target(target)
    target.mkdir(parents=True, exist_ok=True)
    os.environ["CARGO_TARGET_DIR"] = str(target)
    return target


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("host", choices=HOSTS)
    parser.add_argument("output", type=Path, help="report to write")
    parser.add_argument("--archive", type=Path, help="packed SDK archive for node or browser")
    parser.add_argument("--live", type=Path, help="localnet.py summary for browser")
    parser.add_argument("--target", type=Path, help="Cargo target that only this run writes to")
    args = parser.parse_args()
    signal.signal(signal.SIGTERM, CPP["terminate"])
    os.umask(0o077)
    for key in (
        "CARGO_BUILD_BUILD_DIR",
        "NODE_OPTIONS",
        "NODE_PATH",
        "DYLD_LIBRARY_PATH",
        "DYLD_FALLBACK_LIBRARY_PATH",
        "DYLD_INSERT_LIBRARIES",
        "LD_LIBRARY_PATH",
        "LD_PRELOAD",
    ):
        os.environ.pop(key, None)
    os.environ.update(CARGO_NET_OFFLINE="true", RUSTUP_AUTO_INSTALL="0")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with (
        tempfile.TemporaryDirectory(prefix="host-conformance.", dir=scratch) as directory,
        contextlib.ExitStack() as cleanup,
    ):
        report = replay(
            types.SimpleNamespace(
                work=Path(directory),
                target=private_target(Path(directory), args.target),
                cleanup=cleanup,
                archive=args.archive and args.archive.resolve(),
                live=args.live,
            ),
            args.host,
        )
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Wrote {args.host} report", file=sys.stderr)


if __name__ == "__main__":
    try:
        main()
    except (
        OSError,
        ValueError,
        RuntimeError,
        KeyError,
        TypeError,
        subprocess.SubprocessError,
    ) as error:
        sys.exit(
            str(error)
            if isinstance(error, (ValueError, RuntimeError))
            else f"SDK host conformance failed: {type(error).__name__}"
        )
