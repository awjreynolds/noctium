"""Run an offline PrivateClaim proof with a fresh API 35 ARM64 test app.

The shared K9 runner verifies the deployment record and stages only public
inputs. This driver checks the packaged assets and the returned intent digest.
No ledger, funding service or Android network permission is needed.
"""
from hashlib import sha256
from pathlib import Path
import re
import runpy
import socket
import subprocess
import time
import zipfile

K7 = runpy.run_path(str(Path(__file__).with_name("native_k7_android.py")))
ROOT, SDK, PROOF = K7["ROOT"], K7["SDK"], K7["PROOF"]
command = K7["command"]
MANIFEST = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["claim_pins"]()["nativeManifest"]
VERIFIER = "4533a65273ee1513eab8c85fcfb2e027695fa89627589cfcf7704535a4cd6e84"
HOST_PLAN = "bb0c9e63f621cad815872f2de67c70ebbd6d293f609c0318cda3b262ce1c4675"
PACKAGE = K7["PACKAGE"]
CHAIN_PARAMETERS = ROOT / "runtime/tests/fixtures/ledger-parameters/development.params"
AVD = "noctium-private-claim-api35"
PORT = 5580
SERIAL = f"emulator-{PORT}"
ADB_PORT = 5749
SOCKET_PORT = 5751


def require(ok, reason):
    if not ok:
        raise ValueError("Android K9 " + reason)


def instrumentation(output):
    lines = [line for line in output.splitlines() if line]
    require(len(lines) == 4 and lines[0] == "INSTRUMENTATION_RESULT: stream=Noctium Android witness passed"
            and lines[1] == "NOCTIUM_ANDROID_K9_CLAIM_PASS " + MANIFEST
            and lines[3] == "INSTRUMENTATION_CODE: -1", "instrumentation failed")
    try:
        row = PROOF["parse"](lines[2])
    except (ValueError, RecursionError):
        raise ValueError("Android K9 malformed proof report") from None
    fixed = dict(status="proved", proofVerified=True, operation="PrivateClaim.claim", profile=PROOF["PROFILE"],
                 k=9, manifestSha256=MANIFEST, proofParametersSha256=PROOF["SRS_SHA256"],
                 wrongSecretRejected=True, funded=False, submitted=False)
    controls = dict(wrongVerifierRejected=True, wrongPlanRejected=True, verifierSha256=VERIFIER,
                    planSha256=PROOF["CLAIM_PLAN"], syntheticInputsSha256=PROOF["CLAIM_INPUTS"])
    require(row.keys() == fixed.keys() | controls.keys() | {"publicIntentHex", "publicIntentSha256"}, "proof fields")
    for name, value in (fixed | controls).items():
        require(type(row[name]) is type(value) and row[name] == value, f"proof {name}")
    raw = row["publicIntentHex"]
    require(type(raw) is str and len(raw) % 2 == 0 and re.fullmatch("[a-f0-9]+", raw), "intent encoding")
    digest = sha256(bytes.fromhex(raw)).hexdigest()
    require(row["publicIntentSha256"] == digest, "intent digest")
    return dict(fixed, transactionSubmitted=False, publicIntentSha256=digest,
                alteredVerifierRefused=True, alteredPlanRefused=True)


def assets(fixture):
    manifest = (fixture / "bundle/manifest.json").read_bytes()
    require(sha256(manifest).hexdigest() == MANIFEST, "unreviewed manifest")
    entries = PROOF["parse"](manifest)["entries"]
    expected = {"bundle/" + entry["path"] for entry in entries}
    expected.update(("bundle/manifest.json", "target.json", "synthetic-claim.json", "srs"))
    paths = list(fixture.rglob("*"))
    require(not fixture.is_symlink() and not any(path.is_symlink() for path in paths)
            and {str(path.relative_to(fixture)) for path in paths if path.is_file()} == expected, "fixture files")
    files = {"assets/proof/" + name: (fixture / name).read_bytes() for name in expected}
    files["assets/proof/chain.params"] = CHAIN_PARAMETERS.read_bytes()
    files["assets/plan.json"] = K7["PLAN"].read_bytes()
    require(sha256(files["assets/plan.json"]).hexdigest() == HOST_PLAN, "host plan")
    require(sha256(files[PROOF["BUNDLE"] + "keys/entrypoint.verifier"]).hexdigest() == VERIFIER, "verifier")
    return files


def check_packages(aar, apk, files, env):
    tools = Path(env["ANDROID_SDK_ROOT"]) / "build-tools/35.0.0"
    command([tools / "apksigner", "verify", apk], env, 60)
    permissions = command([tools / "aapt2", "dump", "permissions", apk], env, 30)
    require(permissions == "package: " + PACKAGE, "unexpected app permissions")
    manifest = command([tools / "aapt2", "dump", "xmltree", apk, "--file", "AndroidManifest.xml"], env, 30)
    require(manifest.count("E: instrumentation ") == 1 and '=".PrivateClaimSmoke"' in manifest,
            "wrong instrumentation")
    PROOF["packages"](aar, apk, MANIFEST, private_claim=True)
    with zipfile.ZipFile(apk) as app:
        require({n for n in app.namelist() if n.startswith("assets/")} == files.keys()
                and all(app.read(name) == data for name, data in files.items()), "changed APK assets")


def private_environment(work, env):
    # Copy configuration only. The new AVD never opens a user's disk image.
    config = Path(env["ANDROID_AVD_HOME"]) / (K7["AVD"] + ".avd/config.ini")
    home = work / "home"
    avd = home / ".android/avd"
    image = avd / (AVD + ".avd")
    image.mkdir(parents=True)
    (image / "config.ini").write_bytes(config.read_bytes())
    (avd / (AVD + ".ini")).write_text(f"avd.ini.encoding=UTF-8\npath={image}\ntarget=android-35\n")
    env = dict(env, HOME=str(home), ANDROID_USER_HOME=str(avd.parent), ANDROID_EMULATOR_HOME=str(avd.parent),
               ANDROID_AVD_HOME=str(avd), ANDROID_ADB_SERVER_PORT=str(ADB_PORT),
               ADB_LOCAL_TRANSPORT_MAX_PORT=str(PORT + 1))
    env.pop("ADB_VENDOR_KEYS", None)
    return env


def run_emulator(env, apk):
    for port in (PORT, PORT + 1, ADB_PORT, SOCKET_PORT):
        with socket.socket() as probe:
            probe.bind(("127.0.0.1", port))
    # No user-mode NAT. The virtual network has only a loopback listener with no peer.
    launch = [env["ANDROID_EMULATOR"], "-avd", AVD, "-port", str(PORT), "-read-only", "-no-snapshot",
              "-no-window", "-no-audio", "-no-metrics", "-net-socket", f"listen=127.0.0.1:{SOCKET_PORT}"]
    server = [env["ADB"], "-P", str(ADB_PORT)]
    command(server + ["start-server"], env, 30)
    process = None
    try:
        devices = command(server + ["devices"], env, 10).splitlines()
        require(devices and devices[0] == "List of devices attached" and
                all(line.split()[:1] != [SERIAL] for line in devices[1:]), "occupied emulator")
        process = subprocess.Popen(launch, cwd=ROOT, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

        def adb(*args, timeout=15):
            require(process.poll() is None, "emulator exited")
            return command(server + ["-s", SERIAL, *args], env, timeout)

        deadline = time.monotonic() + 240
        while time.monotonic() < deadline:
            try:
                if adb("shell", "getprop", "sys.boot_completed", timeout=4) == "1":
                    break
            except subprocess.SubprocessError:
                pass
            time.sleep(2)
        else:
            raise RuntimeError("Android K9 boot timeout")
        require(adb("shell", "getprop", "ro.boot.qemu.avd_name") == AVD, "wrong AVD")
        command(["bash", SDK / "tests/check-smoke-emulator.sh", SERIAL], env, 30)
        require(not adb("shell", "pm", "list", "packages", PACKAGE), "existing package")
        require(adb("install", apk, timeout=120).splitlines()[-1:] == ["Success"], "install failed")
        try:
            output = adb("shell", "am", "instrument", "-w", "-r", PACKAGE + "/.PrivateClaimSmoke", timeout=300)
            return instrumentation(output)
        finally:
            require(adb("uninstall", PACKAGE, timeout=30) == "Success", "uninstall failed")
    finally:
        if process is not None and process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait(timeout=10)
        command(server + ["kill-server"], env, 15)


def funded_aar(work, env, *, lost_submit=False):
    """Build the funded Android AAR with the submit-loss hook only on request."""
    aar = work / ("base.aar" if lost_submit else "development.aar")
    command(["bash", SDK / "package.sh", "--localnet", aar], env, 1800)
    if lost_submit:
        K7["link_submit_loss"](work, env)
        return work / "submit-loss.aar"
    return aar


def replay(work, fixture, *, aar=None, aar_sha256=None):
    """Consume a verified fixture and return only the shared public proof fields."""
    env = K7["environment"](work)
    files = assets(fixture)
    require((aar is None) == (aar_sha256 is None), "missing AAR pin")
    if aar is None:
        aar = work / "default.aar"
        command(["bash", SDK / "package.sh", aar], env, 1800)
    else:
        require(not aar.is_symlink() and sha256(aar.read_bytes()).hexdigest() == aar_sha256, "changed AAR")
    apk = work / "private-claim.apk"
    command(["bash", SDK / "tests/package-smoke.sh", "--private-claim", aar, K7["PLAN"], apk, fixture], env, 240)
    packages = {"androidAar": aar, "androidApk": apk}

    def digests():
        return {key: sha256(path.read_bytes()).hexdigest() for key, path in packages.items()}

    pins = digests()
    check_packages(aar, apk, files, env)
    require(pins == digests() and (aar_sha256 is None or pins["androidAar"] == aar_sha256), "package changed")
    result = run_emulator(private_environment(work, env), apk)
    require(pins == digests(), "package changed during replay")
    return dict(result, binaries=pins)
