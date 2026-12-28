#!/usr/bin/env python3
"""Preflight retained PrivateClaim K9 inputs or execute a disposable SDK replay."""

import argparse
from contextlib import contextmanager
import errno
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import io
import json
import os
from pathlib import Path
import runpy
import socket
import subprocess
import tempfile
import time
from urllib.parse import urlsplit
import zipfile

import private_claim_handoff as handoff
import private_claim_native_handoff as native


SWIFT = runpy.run_path(str(handoff.PROOFS / "native_k7_swift.py"))
ANDROID = runpy.run_path(str(handoff.PROOFS / "native_k9_android.py"))
RECEIPT_HOSTS = runpy.run_path(str(handoff.PROOFS / "check-private-claim-receipt-report.py"))["HOSTS"]
ANDROID_K7 = ANDROID["K7"]
ANDROID_PROOF = ANDROID["PROOF"]
REQUIRE = handoff.require
REPLAY_ERRORS = (OSError, ValueError, RuntimeError, LookupError, TypeError, subprocess.SubprocessError,
                 zipfile.BadZipFile, ANDROID_PROOF["AAR"]["ArchiveError"])


def local_docker(*args):
    # Reuse the disposable node lifecycle through the local daemon and capture diagnostics.
    env = {key: value for key, value in os.environ.items()
           if key not in {"DOCKER_CONTEXT", "DOCKER_HOST", "DOCKER_TLS_VERIFY",
                          "DOCKER_TLS", "DOCKER_CERT_PATH"}}
    result = subprocess.run(["docker", "--host", "unix:///var/run/docker.sock", *args],
                            env=env, check=True, text=True, capture_output=True, timeout=40)
    return result.stdout.strip()


def local_rpc(method, params, *, endpoint):
    REQUIRE(endpoint == handoff.K7["ENDPOINT"], "endpoint")
    return handoff.K7["rpc"](method, params)


CHAIN_SPEC = spec_from_file_location("private_claim_disposable_node",
                                     handoff.PROOFS / "replay-bounded-scalars-finality.py")
CHAIN = module_from_spec(CHAIN_SPEC)
CHAIN_SPEC.loader.exec_module(CHAIN)
CHAIN.docker = local_docker
CHAIN.rpc = local_rpc


@contextmanager
def phase(name, errors=REPLAY_ERRORS):
    try:
        yield
    except errors:
        raise SystemExit(f"PrivateClaim K9 replay failed during {name}") from None


def file_pins(files):
    return {key: handoff.file_pin(path) for key, path in files.items()}


def android_assets(fixture):
    host_plan = ANDROID_K7["PLAN"]
    REQUIRE(handoff.file_pin(host_plan) == ANDROID["HOST_PLAN"], "Android host plan")
    assets = {"assets/plan.json": host_plan.read_bytes()}
    for path in fixture.rglob("*"):
        REQUIRE(path.resolve(strict=True) == path, "Android asset path")
        if path.is_file():
            assets["assets/proof/" + path.relative_to(fixture).as_posix()] = path.read_bytes()
    return assets


def inspect_assets(archive, assets):
    names = ANDROID_PROOF["AAR"]["members"](archive, "APK")
    REQUIRE({name for name in names if name.startswith("assets/")} == assets.keys(), "asset names")
    REQUIRE(all(archive.read(name) == data for name, data in assets.items()), "asset bytes")
    return ANDROID_PROOF["check_bundle"](archive, names, ANDROID["MANIFEST"], private_claim=True)


def check_retained_parsers(raw, swift, android):
    # Exercise SDK output framing using only the reviewed historical public receipts and state.
    record = handoff.reviewed_record()
    raw_deployment = handoff.K9["read"](raw / "execution/deployment.json", record["deploymentSha256"])
    pair = {}
    for name in ("deployment", "call"):
        old = raw_deployment[name]["receipt"]
        state = bytes(old["contractState"])
        pair[name] = {
            **{field: old[field] for field in handoff.K7["FIELDS"] - {"contractStateSha256", "height", "finalizedHeight"}},
            "height": str(old["height"]),
            "finalizedHeight": str(old["finalizedHeight"]),
            "intentId": old["intentId"],
            "contractStateBytes": len(state),
            "contractStateSha256": sha256(state).hexdigest(),
        }
    call_state = bytes(raw_deployment["call"]["receipt"]["contractState"])
    state_name = "swift-claim-0000000000000001.state"
    export = swift / state_name
    export.write_bytes(call_state)
    swift_data = b"\n".join([
        (handoff.SWIFT_CASE + " started.").encode(),
        handoff.SWIFT_MARKER.encode() + handoff.encode(dict(pair, stateFile=state_name)),
        (handoff.SWIFT_CASE + " passed (1 second).").encode(),
    ])
    android_data = b"\n".join([
        b"INSTRUMENTATION_RESULT: stream=Noctium Android witness passed",
        handoff.ANDROID_MARKER.encode(), handoff.encode(pair),
        handoff.ANDROID_STATE.encode() + call_state.hex().encode(), b"INSTRUMENTATION_CODE: -1",
    ])
    start = {"height": "0", "blockHash": handoff.K7["GENESIS"]}
    try:
        REQUIRE(handoff.receipts("swift", swift_data, 0, start, swift_fixture=swift) == pair, "Swift preflight pair")
        REQUIRE(handoff.receipts("android", android_data, 0, start) == pair, "Android preflight pair")
    finally:
        export.unlink()
    assets = android_assets(android)
    with zipfile.ZipFile(io.BytesIO(), "w") as archive:
        for name, data in assets.items():
            archive.writestr(name, data)
        REQUIRE(inspect_assets(archive, assets)["operation"] == "PrivateClaim.claim", "asset operation")


def swift_runner(work, fixture, *, drop_call_submit=False):
    fixture_files = {path.relative_to(fixture): path for path in fixture.rglob("*") if path.is_file()}
    fixture_pins = file_pins(fixture_files)
    # SwiftPM's debug directory aliases the target-specific build directory.
    products = SWIFT["build"](work, lost_submit=drop_call_submit)
    files = {key.replace("swiftLoss", "swift"): path.resolve(strict=True) for key, path in products.items()}
    selector = handoff.SWIFT_RECOVERY_SELECTOR if drop_call_submit else handoff.SWIFT_SELECTOR
    REQUIRE(all(path.is_relative_to(work) for path in files.values()), "Swift build path")
    suite = files["swiftTests"].parents[2]
    REQUIRE(suite.is_relative_to(work), "Swift suite path")
    REQUIRE(suite.suffix == ".xctest", "Swift suite extension")
    pins = file_pins(files)
    env = {key: os.environ[key] for key in ("PATH", "DEVELOPER_DIR", "HOME", "TMPDIR") if key in os.environ}
    env[handoff.SWIFT_ENV] = str(fixture)

    def run(start):
        with phase("swift SDK input pin verification"):
            REQUIRE(pins == file_pins(files), "Swift binary pins")
            REQUIRE(fixture_pins == file_pins(fixture_files), "Swift fixture pins")
        with phase("swift SDK execution"):
            with phase("swift SDK process start", errors=(OSError,)):
                result = subprocess.run(["xcrun", "xctest", "-XCTest", selector, suite],
                                        cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                        timeout=600)
            REQUIRE(result.returncode == 0, "Swift exit status")
        with phase("swift SDK output pin verification"):
            REQUIRE(pins == file_pins(files), "Swift post-run pins")
        with phase("swift SDK receipt parsing"):
            return handoff.receipts("swift", result.stdout, result.returncode, start, swift_fixture=fixture,
                                    drop_call_submit=drop_call_submit)

    return run, pins


def android_runner(work, fixture, *, drop_call_submit=False):
    env = ANDROID_K7["environment"](work)
    env = {key: value for key, value in env.items() if not key.lower().endswith("_proxy")}
    env["JAVA_TOOL_OPTIONS"] = "-Djava.net.useSystemProxies=false"
    env["ADB_MDNS_AUTO_CONNECT"] = ""
    command = ANDROID["command"]
    sdk = ANDROID["SDK"]
    aar = ANDROID["funded_aar"](work, env, lost_submit=drop_call_submit)
    apk = work / "development.apk"
    assets = android_assets(fixture)
    command(["bash", sdk / "tests/package-smoke.sh", "--localnet", aar, ANDROID_K7["PLAN"], apk, fixture], env, 240)
    pins = {"androidAar": handoff.file_pin(aar), "androidApk": handoff.file_pin(apk)}
    tools = Path(env["ANDROID_SDK_ROOT"]) / "build-tools/35.0.0"
    command([tools / "apksigner", "verify", apk], env, 60)
    permissions = command([tools / "aapt2", "dump", "permissions", apk], env, 30).splitlines()
    REQUIRE(permissions == ["package: " + ANDROID["PACKAGE"], "uses-permission: name='android.permission.INTERNET'"], "APK permissions")
    manifest = command([tools / "aapt2", "dump", "xmltree", apk, "--file", "AndroidManifest.xml"], env, 30)
    REQUIRE(manifest.count("E: instrumentation ") == 1, "instrumentation count")
    REQUIRE('=".DevelopmentSmoke"' in manifest, "instrumentation class")
    inspection = ANDROID_PROOF["AAR"]
    inspection["check_archive"](aar, True)
    with zipfile.ZipFile(aar) as library, zipfile.ZipFile(apk) as app:
        inspect_assets(app, assets)
        names = {info.filename for info in app.infolist() if not info.is_dir()}
        jni = library.read(inspection["JNI"])
        REQUIRE({"AndroidManifest.xml", "classes.dex"} <= names, "APK contents")
        REQUIRE({name for name in names if name.startswith("lib/")} == {ANDROID_PROOF["LIB"]}, "APK libraries")
        REQUIRE(app.read(ANDROID_PROOF["LIB"]) == jni, "APK runtime")
        REQUIRE((ANDROID_K7["LOSS_SYMBOL"] in jni) == drop_call_submit, "APK loss mode")
    env = ANDROID["private_environment"](work, env)

    def run(start):
        def current():
            return {"androidAar": handoff.file_pin(aar), "androidApk": handoff.file_pin(apk)}

        with phase("android SDK input pin verification"):
            REQUIRE(pins == current(), "Android pre-run pins")
        with phase("android SDK process start"):
            output = run_isolated_android(env, apk, drop_call_submit=drop_call_submit)
        with phase("android SDK output pin verification"):
            REQUIRE(pins == current(), "Android post-run pins")
        with phase("android SDK receipt parsing"):
            return handoff.receipts("android", output.encode(), 0, start, drop_call_submit=drop_call_submit)

    return run, pins


def run_isolated_android(env, apk, *, drop_call_submit=False):
    command = ANDROID["command"]
    port, server_port, socket_port = (ANDROID[key] for key in ("PORT", "ADB_PORT", "SOCKET_PORT"))
    serial, avd, package = (ANDROID[key] for key in ("SERIAL", "AVD", "PACKAGE"))
    for probe_port in (port, port + 1, server_port, socket_port):
        with socket.socket() as probe:
            probe.bind(("127.0.0.1", probe_port))
    launch = [env["ANDROID_EMULATOR"], "-avd", avd, "-port", str(port), "-read-only", "-no-snapshot",
              "-no-window", "-no-audio", "-no-metrics", "-net-socket", f"listen=127.0.0.1:{socket_port}"]
    server = [env["ADB"], "-P", str(server_port)]
    # ADB 37 accepts its localhost listener syntax but aborts on a numeric host.
    adb_launch = [env["ADB"], "-L", f"tcp:localhost:{server_port}", "--one-device",
                  "noctium-k9-disabled-usb", "server", "nodaemon"]
    with owned_process(adb_launch, env) as adb_daemon:
        wait_for_adb_port(adb_daemon, server_port)
        devices = command(server + ["devices"], env, 10).splitlines()
        REQUIRE(devices == ["List of devices attached"], "attached devices")
        with owned_process(launch, env) as emulator:
            def adb(*arguments, timeout=15):
                def dispatch():
                    REQUIRE(adb_daemon.poll() is None, "adb process")
                    REQUIRE(emulator.poll() is None, "emulator process")
                    return command(server + ["-s", serial, *arguments], env, timeout)

                if arguments[:3] != ("shell", "am", "instrument"):
                    return dispatch()
                with phase("android SDK execution"):
                    output = dispatch()
                    status = [line for line in output.splitlines() if line.startswith("INSTRUMENTATION_CODE: ")]
                    if len(status) == 1:
                        REQUIRE(status == ["INSTRUMENTATION_CODE: -1"], "instrumentation status")
                    return output

            return instrument(adb, env, apk, avd, serial, package, drop_call_submit=drop_call_submit)


def wait_for_adb_port(process, port):
    deadline = time.monotonic() + 15
    while time.monotonic() < deadline:
        REQUIRE(process.poll() is None, "process startup")
        try:
            with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                REQUIRE(process.poll() is None, "process liveness")
                return
        except OSError:
            time.sleep(0.2)
    raise RuntimeError("isolated Android ADB server did not start")


@contextmanager
def owned_process(arguments, env):
    process = subprocess.Popen(arguments, cwd=handoff.ROOT, env=env,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        yield process
    finally:
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait(timeout=10)


def instrument(adb, env, apk, avd, serial, package, *, drop_call_submit=False):
    deadline = time.monotonic() + 240
    while time.monotonic() < deadline:
        try:
            if adb("shell", "getprop", "sys.boot_completed", timeout=4) == "1":
                break
        except subprocess.SubprocessError:
            pass
        time.sleep(2)
    else:
        raise RuntimeError("isolated Android emulator did not boot")
    REQUIRE(adb("shell", "getprop", "ro.boot.qemu.avd_name") == avd, "emulator name")
    ANDROID["command"](["bash", ANDROID["SDK"] / "tests/check-smoke-emulator.sh", serial], env, 30)
    REQUIRE(not adb("shell", "pm", "list", "packages", package), "existing package")
    relay = ANDROID_K7["PORT"]
    adb("reverse", "--no-rebind", relay, relay)
    try:
        REQUIRE(adb("install", apk, timeout=120).splitlines()[-1:] == ["Success"], "APK install")
        try:
            extra = ("-e", "noctiumLostSubmit", "1") if drop_call_submit else ()
            return adb("shell", "am", "instrument", "-w", "-r", *extra, handoff.ANDROID_SELECTOR, timeout=600)
        finally:
            REQUIRE(adb("uninstall", package, timeout=30) == "Success", "APK uninstall")
    finally:
        adb("reverse", "--remove", relay)


def audit(endpoint, pair, start, auditor, auditor_pin, srs, *, verified_public_suffix=False):
    REQUIRE(endpoint == handoff.K7["ENDPOINT"], "endpoint")
    REQUIRE(handoff.file_pin(auditor) == auditor_pin, "auditor digest")
    REQUIRE(handoff.file_pin(srs) == handoff.reviewed_record()["material"]["srsSha256"], "parameter digest")
    # Independently bind the pre-host head to the same finalized chain.
    at = handoff.K7["start_height"](start)
    REQUIRE(handoff.K7["rpc"]("chain_getBlockHash", [at]) == "0x" + start["blockHash"], "start block hash")
    flags = ["--verified-public-suffix"] if verified_public_suffix else []
    result = subprocess.run([auditor, *flags, endpoint, srs], input=handoff.encode(pair), stdout=subprocess.PIPE,
                            stderr=subprocess.DEVNULL, check=True, timeout=240, env={})
    REQUIRE(len(result.stdout) <= handoff.K7["MAX_REPORT"], "auditor output size")
    try:
        output = json.loads(result.stdout, object_pairs_hook=handoff.K7["unique"])
    except (json.JSONDecodeError, UnicodeDecodeError):
        raise ValueError("invalid PrivateClaim auditor JSON") from None
    if verified_public_suffix:
        REQUIRE(type(output) is dict and output.keys() == {"receipts", "publicStatementSuffix"}, "audit envelope fields")
        REQUIRE(handoff.encode(output["publicStatementSuffix"]) == handoff.encode(handoff.PUBLIC_SUFFIX), "public statement suffix")
        output = output["receipts"]
    REQUIRE(handoff.project(output, start) == pair, "audited receipts")


def probe_loopback(port):
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", port))


def wait_for_loopback_release(port):
    # Docker can finish removing the relay before the host port is released.
    deadline = time.monotonic() + 10
    while True:
        try:
            probe_loopback(port)
            return
        except OSError as error:
            remaining = deadline - time.monotonic()
            if error.errno != errno.EADDRINUSE or remaining <= 0:
                raise
        time.sleep(min(0.2, remaining))


def replay(args, work):
    with phase("retained input verification"):
        proof = handoff.retained_fixture(work, args.raw)
        compiler = handoff.K9["bundle_compiler"](proof, handoff.reviewed_record())
    fixtures = {}
    hosts = args.host or ("swift", "android")
    recover_call = getattr(args, "drop_call_submit", False)
    suffix = getattr(args, "verified_public_suffix", False)
    REQUIRE(not suffix or recover_call, "suffix requires recovery")
    REQUIRE(not recover_call or (args.execute and len(hosts) == 1), "recovery execution mode")
    for host in hosts:
        with phase(f"{host} fixture staging"):
            host_work = work / host
            host_work.mkdir(mode=0o700)
            stage = native.stage if host in ("rust", "cpp") else handoff.stage
            fixtures[host] = stage(host, host_work, proof, args.funding_cache or args.raw / "params")
    if not args.execute:
        with phase("retained receipt and APK asset preflight"):
            check_retained_parsers(args.raw, fixtures["swift"], fixtures["android"])
        return dict(mode="offlinePreflight", operation="PrivateClaim.claim", k=9,
                    manifestSha256=handoff.reviewed_record()["material"]["manifestSha256"],
                    hosts=sorted(hosts), checkedParsersWithRetainedPublicReceipts=True, executedSdk=False)

    with phase("auditor pin verification"):
        REQUIRE(os.access(args.auditor, os.X_OK), "auditor permission")
        auditor = work / "receipt-auditor"
        handoff.copy_pinned(args.auditor, auditor, args.auditor_sha256)
        auditor.chmod(0o500)
    runners = {"swift": swift_runner, "android": android_runner}
    prepared = {}
    for host in hosts:
        with phase(f"{host} package preparation"):
            if host in runners:
                prepared[host] = runners[host](work / host, fixtures[host], drop_call_submit=recover_call)
            else:
                binary = getattr(args, host + "_binary")
                pin = getattr(args, host + "_binary_sha256")
                runtime = {} if host == "rust" else dict(runtime=args.cpp_runtime,
                                                         runtime_sha256=args.cpp_runtime_sha256)
                if recover_call:
                    runtime["drop_call_submit"] = True
                prepared[host] = native.runner(host, work / host, fixtures[host], binary, pin, **runtime)
    reports = {}
    port = urlsplit(handoff.K7["ENDPOINT"]).port
    for host, (run, pins) in prepared.items():
        with phase(f"{host} disposable ledger setup or cleanup"):
            if reports:
                wait_for_loopback_release(port)
            probe_loopback(port)
            with CHAIN.disposable_node(f"noctium-sdk-k9-{host}-", separate_relay_bridge=True) as endpoint:
                with phase(f"{host} finalized head capture"):
                    start = handoff.K7["capture_start"](endpoint)
                with phase(f"{host} SDK execution"):
                    outcome = run(start)
                    if recover_call:
                        REQUIRE(type(outcome) is tuple and len(outcome) == 2, "recovery result")
                        pair, recovery = outcome
                        REQUIRE(handoff.encode(recovery) == handoff.encode(handoff.CALL_RECOVERY), "driver recovery payload")
                    else:
                        pair = outcome
                with phase(f"{host} canonical receipt and proof audit"):
                    audit(endpoint, pair, start, auditor, args.auditor_sha256, fixtures[host] / "srs",
                          verified_public_suffix=suffix)
                reports[host] = {"start": start, "receipts": pair, "binaries": pins}
                if suffix:
                    reports[host]["publicStatementSuffix"] = dict(handoff.PUBLIC_SUFFIX)
                if recover_call:
                    reports[host]["recovery"] = recovery
    with phase("cross-host receipt identity"):
        addresses = {report["receipts"]["call"]["contractAddress"] for report in reports.values()}
        REQUIRE(len(addresses) == len(reports), "reused host address")
        for key in ("transactionId", "extrinsicHash", "intentId"):
            REQUIRE(len({row[key] for report in reports.values() for row in report["receipts"].values()})
                    == 2 * len(reports), f"reused host {key}")
    return dict(mode="disposableDevelopmentReplay", operation="PrivateClaim.claim", k=9,
                manifestSha256=handoff.reviewed_record()["material"]["manifestSha256"],
                compilerDigest=compiler, auditorSha256=args.auditor_sha256, hosts=reports)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--raw", required=True, type=Path)
    parser.add_argument("--funding-cache", type=Path)
    parser.add_argument("--execute", action="store_true", help="build SDKs, then sign and submit on disposable ledgers")
    parser.add_argument("--host", choices=("swift", "android", "rust", "cpp"), action="append")
    parser.add_argument("--drop-call-submit", action="store_true",
                        help="lose the call submission reply and recover the same transaction")
    parser.add_argument("--verified-public-suffix", action="store_true",
                        help="check the 75 public operation fields after verifying the complete proof")
    parser.add_argument("--auditor", type=Path)
    parser.add_argument("--auditor-sha256")
    native_inputs = {"rust": ("rust-binary",), "cpp": ("cpp-binary", "cpp-runtime")}
    for flags in native_inputs.values():
        for flag in flags:
            parser.add_argument("--" + flag, type=Path)
            parser.add_argument("--" + flag + "-sha256")
    args = parser.parse_args()
    if args.verified_public_suffix and not args.drop_call_submit:
        parser.error("--verified-public-suffix requires --drop-call-submit")
    if args.drop_call_submit and (not args.execute or len(args.host or []) != 1):
        parser.error("--drop-call-submit requires --execute and exactly one --host")
    for host, flags in native_inputs.items():
        for flag in flags:
            name = flag.replace("-", "_")
            path = getattr(args, name)
            pin = getattr(args, name + "_sha256")
            if args.execute and host in (args.host or ()):
                if path is None or not handoff.digest(pin):
                    parser.error(f"--host {host} requires --{flag} and --{flag}-sha256")
                setattr(args, name, path.absolute())
            elif path is not None or pin is not None:
                parser.error(f"--{flag} inputs require --execute --host {host}")
    if args.execute and (args.auditor is None or not handoff.digest(args.auditor_sha256)):
        parser.error("--execute requires an independently pinned K9 auditor")
    if not args.execute and any((args.host, args.auditor, args.auditor_sha256)):
        parser.error("the offline preflight checks both hosts without an auditor")
    if args.host and len(set(args.host)) != len(args.host):
        parser.error("--host values must be distinct")
    if args.host and set(args.host) not in RECEIPT_HOSTS.values():
        parser.error("unsupported host combination. Choose one host, the Swift/Android pair, "
                     "the Rust/C++ pair, or all four")
    args.raw = args.raw.absolute()
    if args.funding_cache is not None:
        args.funding_cache = args.funding_cache.absolute()
    if args.auditor is not None:
        args.auditor = args.auditor.absolute()
    os.umask(0o077)
    with phase("scratch directory setup or cleanup"):
        experiments = handoff.ROOT / "build/experiments"
        REQUIRE(experiments.resolve() == experiments, "experiment root")
        experiments.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="private-claim-receipts.", dir=experiments) as directory:
            report = replay(args, Path(directory))
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
