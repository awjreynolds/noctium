"""Offline Android package preflight and disposable API 35 development runner.

Used by replay-native-k7-audit.py --android. DevelopmentSmoke completes submit,
reopens the on-disk journal without a seed, compares the sealed transaction and
checks private commit after finality. The optional submit-loss test drops the
opaque result from one call dispatch. The caller independently audits receipts.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SDK = ROOT / "sdk/android"
PROOF = runpy.run_path(str(SDK / "tests/check-smoke-proof.py"))
AAR = PROOF["AAR"]
FINALITY = runpy.run_path(str(HERE / "check-sdk-scalar-finality.py"))
FUNDING = runpy.run_path(str(HERE / "replay-eligibility-escrow-funded.py"))
MANIFEST = runpy.run_path(str(HERE / "stage_scalar_fixture.py"))["MANIFEST"]
PLAN = ROOT / "runtime/tests/fixtures/witness/321/TypedWitness.scalarHost.control.json"
AVD = "noctium-api35-arm64"
SERIAL = "emulator-5554"
PACKAGE = "org.noctium.sdk.tests"
PORT = "tcp:39944"
PASS = "Noctium Android localnet transaction and private recovery passed"
LOSS_PASS = "Noctium Android lost submit reply recovery passed"
LOSS_SYMBOL = b"Java_org_noctium_sdk_tests_DevelopmentSmoke_submitLoss\0"


def require(condition, reason):
    if not condition:
        raise ValueError("Android K7 " + reason)


def toolchain(work):
    """Return the build environment. The Cargo target under work belongs to this build alone."""
    tools = Path(os.environ.get("NOCTIUM_CHECKOUT", FUNDING["CACHE"])) / "build/toolchains"
    sdk = tools / "android-sdk"
    kotlin = tools / "android-kotlin-1.9.24/kotlinc"
    java = tools / "android-jdk21/jdk-21.0.13.1+2/Contents/Home"
    env = dict(os.environ, ANDROID_SDK_ROOT=str(sdk), ANDROID_AVD_HOME=str(sdk / "avd"),
               ANDROID_NDK_HOME=str(sdk / "ndk/30.0.16248370"), KOTLIN_HOME=str(kotlin),
               JAVA_HOME=str(java), PATH=f"{java}/bin:{kotlin}/bin:{os.environ['PATH']}",
               ADB=str(sdk / "platform-tools/adb"), ANDROID_EMULATOR=str(sdk / "emulator/emulator"),
               CARGO_TARGET_DIR=str(work / "cargo"), CARGO_BUILD_JOBS="2",
               CARGO_NET_OFFLINE="true", RUSTUP_AUTO_INSTALL="0")
    for name in ("ANDROID_SERIAL", "ADB_SERVER_SOCKET", "ANDROID_ADB_SERVER_ADDRESS",
                 "ANDROID_ADB_SERVER_PORT", "ANDROID_EMULATOR_ADB_PORT", "CARGO_BUILD_BUILD_DIR"):
        env.pop(name, None)
    for path in (Path(env["ADB"]), java / "bin/keytool", kotlin / "bin/kotlinc",
                 sdk / "build-tools/35.0.0/apksigner"):
        require(path.is_file() and os.access(path, os.X_OK), "missing local tool")
    return env


def environment(work):
    """Return the build environment after checking the project emulator."""
    env = toolchain(work)
    sdk, emulator = Path(env["ANDROID_SDK_ROOT"]), Path(env["ANDROID_EMULATOR"])
    require(emulator.is_file() and os.access(emulator, os.X_OK), "missing local tool")
    config = sdk / f"avd/{AVD}.avd/config.ini"
    paths = [s[5:] for s in (sdk / f"avd/{AVD}.ini").read_text().splitlines() if s.startswith("path=")]
    require(paths == [str(config.parent)] and
            {"abi.type=arm64-v8a", "image.sysdir.1=system-images/android-35/default/arm64-v8a/"}
            <= set(config.read_text().splitlines()), "unexpected AVD")
    return env


def assets(bundle, params):
    """Copy only authenticated public files. Never package an entire caller-supplied tree."""
    def pinned(path, expected):
        data = path.read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, "input digest mismatch")
        return data

    def encode(data):
        return json.dumps(data, separators=(",", ":"), sort_keys=True).encode()

    target = dict(abiVersion=1, profile=PROOF["PROFILE"], trustedManifestSha256=MANIFEST,
                  k=9, proofParametersSha256=FINALITY["SRS"], ttl=1)  # Replaced using node time.
    client = dict(abiVersion=1, policy=dict(networkId="undeployed", genesis=FINALITY["GENESIS"],
                  specVersion=FINALITY["CHAIN"]["SPEC_VERSION"], transactionVersion=4, profile=PROOF["PROFILE"],
                  maxDust="10000000000000000000000"), capabilities=dict(chain="localnet",
                  funding="development", signing="approval", journal="store"))
    dust = FUNDING["SRS"][12]
    settings = dict(client, endpoint=FINALITY["ENDPOINT"], timeoutMillis=30000,
                    maxResponseBytes=67108864, maxReplayBlocks="100000", publicDevelopmentGenesis=True,
                    parameterSource="https://srs.midnight.network/", dustSrsSha256=dust)
    manifest = pinned(bundle / "manifest.json", MANIFEST)
    files = {"bundle/manifest.json": manifest, "target.json": encode(target),
             "srs": pinned(params / "bls_midnight_2p9", FINALITY["SRS"]),
             "localnet/client.json": encode(client), "localnet/localnet.json": encode(settings)}
    for item in PROOF["parse"](manifest)["entries"]:
        files["bundle/" + item["path"]] = pinned(bundle / item["path"], item["sha256"])
    for name, pin in {"bls_midnight_2p12": dust, **FUNDING["DUST"]}.items():
        files["localnet/params/" + name] = pinned(params / name, pin)
    return files


def command(args, env, timeout):
    return subprocess.run(args, cwd=ROOT, env=env, check=True, capture_output=True,
                          timeout=timeout).stdout.decode().strip()


def check_packages(aar, apk, files, env, *, lost_submit=False):
    signer = Path(env["ANDROID_SDK_ROOT"]) / "build-tools/35.0.0/apksigner"
    command([signer, "verify", apk], env, 60)
    try:
        AAR["check_archive"](aar, True)
        with zipfile.ZipFile(aar) as library, zipfile.ZipFile(apk) as app:
            names = AAR["members"](app, "APK")
            jni = library.read(AAR["JNI"])
            require({"AndroidManifest.xml", "classes.dex"} <= names and
                    {n for n in names if n.startswith("lib/")} == {PROOF["LIB"]} and
                    app.read(PROOF["LIB"]) == jni and (LOSS_SYMBOL in jni) == lost_submit,
                    "wrong JNI package")
            expected = {"assets/proof/" + name: data for name, data in files.items()}
            expected["assets/plan.json"] = PLAN.read_bytes()
            require({n for n in names if n.startswith("assets/")} == expected.keys() and
                    all(app.read(name) == data for name, data in expected.items()), "APK assets")
            PROOF["check_bundle"](app, names, MANIFEST)
    except (zipfile.BadZipFile, AAR["ArchiveError"]) as exc:
        raise ValueError("invalid Android development archive") from exc


def instrumentation(output, *, lost_submit=False):
    # Require precisely the success stream from WitnessSmoke and DevelopmentSmoke.
    # Never echo an unexpected stream or error containing private application data.
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    require(len(lines) == 4 and lines[:2] == [
        "INSTRUMENTATION_RESULT: stream=Noctium Android witness passed", LOSS_PASS if lost_submit else PASS]
        and lines[-1] == "INSTRUMENTATION_CODE: -1", "instrumentation failed")
    report = PROOF["parse"](lines[2])
    flags = {"staleReplyRejected", "sameTransactionBytes", "privateAcknowledged", "sourcePrivateValueMatched"}
    extra = {"callSubmitDispatches", "submitReplyDiscarded"} if lost_submit else set()
    require(set(report) == flags | extra | {"callbacks", "recoveredTransactionId", "deployment", "call"} and
            all(report[name] is True for name in flags) and
            report["callbacks"] == ["cache", "cache", "lookup", "cache", "lookup"], "host controls")
    pair = {name: report[name] for name in ("deployment", "call")}
    fields = FINALITY["FIELDS"]
    for row in pair.values():
        require(type(row) is dict and row.keys() == fields | {"intentId", "contractStateBytes"}
                and type(row["intentId"]) is str and re.fullmatch("[0-9a-f]{64}", row["intentId"])
                and type(row["contractStateBytes"]) is int
                and row["contractStateBytes"] == FINALITY["STATE_BYTES"],
                "receipt fields")
    require(pair["deployment"]["intentId"] != pair["call"]["intentId"], "duplicate intent")
    require(report["recoveredTransactionId"] == pair["call"]["transactionId"], "crossed recovery")
    FINALITY["validate"]({k: {f: row[f] for f in fields} for k, row in pair.items()})
    if lost_submit:
        require(report["submitReplyDiscarded"] is True and type(report["callSubmitDispatches"]) is int
                and report["callSubmitDispatches"] == 1, "submit loss controls")
        pair.update({name: report[name] for name in extra})
    return pair


def witness_report(output):
    """Read the offline WitnessSmoke report. Never echo an unexpected stream."""
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    require(len(lines) == 3 and lines[0] ==
            "INSTRUMENTATION_RESULT: stream=Noctium Android witness passed"
            and lines[-1] == "INSTRUMENTATION_CODE: -1", "instrumentation failed")
    return PROOF["parse"](lines[1])


def run_emulator(env, apk, endpoint, *, lost_submit=False, component=".DevelopmentSmoke", read=None):
    require(endpoint == FINALITY["ENDPOINT"] == "http://127.0.0.1:39944", "wrong endpoint")
    devices = command([env["ADB"], "devices"], env, 10).splitlines()
    require(devices and devices[0] == "List of devices attached" and
            all(line.split()[:1] != [SERIAL] for line in devices[1:]), "occupied emulator")
    process = subprocess.Popen([env["ANDROID_EMULATOR"], "-avd", AVD, "-port", "5554",
                                "-read-only", "-no-snapshot", "-no-window", "-no-audio"],
                               cwd=ROOT, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def adb(*args, timeout=10):
        require(process.poll() is None, "emulator exited")
        return command([env["ADB"], "-s", SERIAL, *args], env, timeout)

    try:
        deadline = time.monotonic() + 240
        while time.monotonic() < deadline:
            try:
                if adb("shell", "getprop", "sys.boot_completed", timeout=4) == "1":
                    break
            except subprocess.SubprocessError:
                pass
            time.sleep(2)
        else:
            raise RuntimeError("Android boot timeout")
        require(adb("shell", "getprop", "ro.boot.qemu.avd_name") == AVD, "wrong AVD")
        command(["bash", SDK / "tests/check-smoke-emulator.sh", SERIAL], env, 30)
        require(not adb("shell", "pm", "list", "packages", PACKAGE), "existing package")
        adb("reverse", "--no-rebind", PORT, PORT)
        try:
            require(adb("install", apk, timeout=120).splitlines()[-1:] == ["Success"], "install failed")
            try:
                options = ["-e", "noctiumLostSubmit", "1"] if lost_submit else []
                output = adb("shell", "am", "instrument", "-w", "-r", *options,
                             PACKAGE + "/" + component, timeout=600)
                return read(output) if read else instrumentation(output, lost_submit=lost_submit)
            finally:
                require(adb("uninstall", PACKAGE, timeout=30) == "Success", "uninstall failed")
        finally:
            adb("reverse", "--remove", PORT)
    finally:
        # Signal only the child owned by this invocation, never an ADB-selected device.
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait(timeout=10)


def package_files(work, lost_submit):
    prefix, stem = ("androidLoss", "submit-loss") if lost_submit else ("android", "development")
    return {prefix + ext.title(): work / f"{stem}.{ext}" for ext in ("aar", "apk")}


def verified_runner(work, bundle, params, pins, *, lost_submit=False):
    """Recheck an isolated build using two independently retained package digests."""
    env = toolchain(work)
    files = package_files(work, lost_submit)
    aar, apk = files.values()

    def checked():
        require({k: hashlib.sha256(path.read_bytes()).hexdigest() for k, path in files.items()} == pins,
                "changed package")

    checked()
    check_packages(aar, apk, assets(bundle, params), env, lost_submit=lost_submit)

    def run(endpoint):
        checked()
        return run_emulator(environment(work), apk, endpoint, lost_submit=lost_submit)

    return run, files


def package_apk(work, bundle, params, env, *, lost_submit=False):
    fixture = work / "fixture"
    fixture.mkdir()
    for name, data in assets(bundle, params).items():
        path = fixture / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    files = package_files(work, lost_submit)
    aar, apk = files.values()
    command(["bash", SDK / "tests/package-smoke.sh", "--localnet", aar, PLAN, apk, fixture], env, 240)
    pins = {name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in files.items()}
    return verified_runner(work, bundle, params, pins, lost_submit=lost_submit)


def prepare(work, bundle, params):
    env = environment(work)
    command(["bash", SDK / "package.sh", "--localnet", work / "development.aar"], env, 1800)
    return package_apk(work, bundle, params, env)


def runtime_archive(work):
    """The Rust library that both packages link. No other build writes to this path."""
    return work / "cargo/aarch64-linux-android/debug/libnoctium_runtime.a"


def link_submit_loss(work, env):
    """Relink only the test JNI library, reusing the isolated build's Rust archive."""
    host = "darwin-x86_64" if sys.platform == "darwin" else "linux-x86_64"
    tools = Path(env["ANDROID_NDK_HOME"]) / "toolchains/llvm/prebuilt" / host / "bin"
    archive = runtime_archive(work)
    library = work / "submit-loss.so"
    command([tools / "aarch64-linux-android24-clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
             "-fPIC", "-shared", "-fvisibility=hidden", "-DNOCTIUM_LOCALNET", "-I", ROOT / "runtime/include",
             SDK / "noctium_jni.c", SDK / "tests/lost-submit.c", archive, "-Wl,--wrap=noctium_localnet_resolve",
             "-Wl,--gc-sections", "-Wl,--exclude-libs,ALL", "-Wl,-z,defs", "-Wl,-z,max-page-size=16384",
             "-Wl,-soname,libnoctium_jni.so", "-llog", "-ldl", "-lm", "-o", library], env, 180)
    command([tools / "llvm-strip", "--strip-debug", library], env, 60)
    with zipfile.ZipFile(work / "base.aar") as base, zipfile.ZipFile(work / "submit-loss.aar", "x") as test:
        require(LOSS_SYMBOL not in base.read(AAR["JNI"]), "test hook in normal package")
        for item in base.infolist():
            test.writestr(item, library.read_bytes() if item.filename == AAR["JNI"] else base.read(item))


def prepare_lost_submit(work, bundle, params, *, env=None):
    """Build the lost-reply app. A phone run passes toolchain(work) and needs no emulator."""
    env = env or environment(work)
    command(["bash", SDK / "package.sh", "--localnet", work / "base.aar"], env, 1800)
    link_submit_loss(work, env)
    return package_apk(work, bundle, params, env, lost_submit=True)
