"""Offline Android package preflight and disposable API 35 development runner.

Used by replay-native-k7-audit.py --android. DevelopmentSmoke completes submit,
reopens the on-disk journal without a seed, compares the sealed transaction and
checks private commit after finality. The caller independently audits receipts.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import time
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SDK = ROOT / "sdk/android"
PROOF = runpy.run_path(str(SDK / "tests/check-smoke-proof.py"))
AAR = PROOF["AAR"]
FINALITY = runpy.run_path(str(HERE / "check-sdk-scalar-finality.py"))
FUNDING = runpy.run_path(str(HERE / "replay-eligibility-escrow-funded.py"))
MANIFEST = "700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc"
PLAN = ROOT / "runtime/tests/fixtures/witness/321/TypedWitness.scalarHost.control.json"
AVD = "noctium-api35-arm64"
SERIAL = "emulator-5554"
PACKAGE = "org.noctium.sdk.tests"
PORT = "tcp:39944"
PASS = "Noctium Android localnet transaction and private recovery passed"


def require(condition, reason):
    if not condition:
        raise ValueError("Android K7 " + reason)


def environment(work):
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
    for path in (Path(env["ADB"]), Path(env["ANDROID_EMULATOR"]), java / "bin/keytool",
                 kotlin / "bin/kotlinc", sdk / "build-tools/35.0.0/apksigner"):
        require(path.is_file() and os.access(path, os.X_OK), "missing local tool")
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
                  k=7, proofParametersSha256=FINALITY["SRS"], ttl=1)  # Replaced using node time.
    client = dict(abiVersion=1, policy=dict(networkId="undeployed", genesis=FINALITY["GENESIS"],
                  specVersion=2001100, transactionVersion=4, profile=PROOF["PROFILE"],
                  maxDust="10000000000000000000000"), capabilities=dict(chain="localnet",
                  funding="development", signing="approval", journal="store"))
    dust = FUNDING["SRS"][13]
    settings = dict(client, endpoint=FINALITY["ENDPOINT"], timeoutMillis=30000,
                    maxResponseBytes=67108864, maxReplayBlocks="100000", publicDevelopmentGenesis=True,
                    parameterSource="https://srs.midnight.network/", dustSrsSha256=dust)
    manifest = pinned(bundle / "manifest.json", MANIFEST)
    files = {"bundle/manifest.json": manifest, "target.json": encode(target),
             "srs": pinned(params / "bls_midnight_2p7", FINALITY["SRS"]),
             "localnet/client.json": encode(client), "localnet/localnet.json": encode(settings)}
    for item in PROOF["parse"](manifest)["entries"]:
        files["bundle/" + item["path"]] = pinned(bundle / item["path"], item["sha256"])
    for name, pin in {"bls_midnight_2p13": dust, **FUNDING["DUST"]}.items():
        files["localnet/params/" + name] = pinned(params / name, pin)
    return files


def command(args, env, timeout):
    return subprocess.run(args, cwd=ROOT, env=env, check=True, capture_output=True,
                          timeout=timeout).stdout.decode().strip()


def check_packages(aar, apk, files, env):
    signer = Path(env["ANDROID_SDK_ROOT"]) / "build-tools/35.0.0/apksigner"
    command([signer, "verify", apk], env, 60)
    try:
        AAR["check_archive"](aar, True)
        with zipfile.ZipFile(aar) as library, zipfile.ZipFile(apk) as app:
            names = AAR["members"](app, "APK")
            require({"AndroidManifest.xml", "classes.dex"} <= names and
                    {n for n in names if n.startswith("lib/")} == {PROOF["LIB"]} and
                    app.read(PROOF["LIB"]) == library.read(AAR["JNI"]), "wrong JNI package")
            expected = {"assets/proof/" + name: data for name, data in files.items()}
            expected["assets/plan.json"] = PLAN.read_bytes()
            require({n for n in names if n.startswith("assets/")} == expected.keys() and
                    all(app.read(name) == data for name, data in expected.items()), "APK assets")
            PROOF["check_bundle"](app, names, MANIFEST)
    except (zipfile.BadZipFile, AAR["ArchiveError"]) as exc:
        raise ValueError("invalid Android development archive") from exc


def instrumentation(output):
    # Require precisely the success stream from WitnessSmoke and DevelopmentSmoke.
    # Never echo an unexpected stream or error containing private application data.
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    require(len(lines) == 4 and lines[:2] == [
        "INSTRUMENTATION_RESULT: stream=Noctium Android witness passed", PASS]
        and lines[-1] == "INSTRUMENTATION_CODE: -1", "instrumentation failed")
    report = PROOF["parse"](lines[2])
    flags = {"staleReplyRejected", "sameTransactionBytes", "privateAcknowledged", "sourcePrivateValueMatched"}
    require(set(report) == flags | {"callbacks", "recoveredTransactionId", "deployment", "call"} and
            all(report[name] is True for name in flags) and
            report["callbacks"] == ["cache", "cache", "lookup", "cache", "lookup"], "host controls")
    pair = {name: report[name] for name in ("deployment", "call")}
    fields = FINALITY["FIELDS"]
    for row in pair.values():
        require(type(row) is dict and row.keys() == fields | {"intentId", "contractStateBytes"}
                and type(row["intentId"]) is str and re.fullmatch("[0-9a-f]{64}", row["intentId"])
                and type(row["contractStateBytes"]) is int and row["contractStateBytes"] == 1482,
                "receipt fields")
    require(pair["deployment"]["intentId"] != pair["call"]["intentId"], "duplicate intent")
    require(report["recoveredTransactionId"] == pair["call"]["transactionId"], "crossed recovery")
    FINALITY["validate"]({k: {f: row[f] for f in fields} for k, row in pair.items()})
    return pair


def run_emulator(env, apk, endpoint):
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
                return instrumentation(adb("shell", "am", "instrument", "-w", "-r",
                                           PACKAGE + "/.DevelopmentSmoke", timeout=600))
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


def verified_runner(work, bundle, params, pins):
    """Recheck an isolated build using two independently retained package digests."""
    env = environment(work)
    files = {"androidAar": work / "development.aar", "androidApk": work / "development.apk"}

    def checked():
        require({k: hashlib.sha256(path.read_bytes()).hexdigest() for k, path in files.items()} == pins,
                "changed package")

    checked()
    check_packages(files["androidAar"], files["androidApk"], assets(bundle, params), env)

    def run(endpoint):
        checked()
        return run_emulator(env, files["androidApk"], endpoint)

    return run, files


def package_apk(work, bundle, params, env):
    fixture = work / "fixture"
    fixture.mkdir()
    for name, data in assets(bundle, params).items():
        path = fixture / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    aar, apk = work / "development.aar", work / "development.apk"
    command(["bash", SDK / "tests/package-smoke.sh", "--localnet", aar, PLAN, apk, fixture], env, 240)
    pins = {"androidAar": hashlib.sha256(aar.read_bytes()).hexdigest(),
            "androidApk": hashlib.sha256(apk.read_bytes()).hexdigest()}
    return verified_runner(work, bundle, params, pins)


def prepare(work, bundle, params):
    env = environment(work)
    command(["bash", SDK / "package.sh", "--localnet", work / "development.aar"], env, 1800)
    return package_apk(work, bundle, params, env)
