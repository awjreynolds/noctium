#!/usr/bin/env python3
"""Run the shared scalar witness proof on one phone connected by USB and write its device report.

qualify-device.sh sources the tools and starts this command. It selects the only
connected phone, builds and installs one test app, runs the proof and refusal cases,
collects their output and removes that app. An Android phone also submits to a
disposable development ledger on this Mac through `adb reverse`. The ledger listens
on loopback only. An iPhone has no supported route to it, so its report covers the
witness, refusals and proof. Reports hold no serial number, UDID, name or account data.
"""

import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import types
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DEVICE = runpy.run_path(str(HERE / "sdk_device_conformance.py"))
REPLAY = runpy.run_path(str(HERE / "replay-sdk-host-conformance.py"))
SUITE = runpy.run_path(str(HERE / "replay-sdk-hosts.py"))
ANDROID = REPLAY["load"](HERE / "native_k7_android.py")
AUDIT, FINALITY, DIGEST = REPLAY["AUDIT"], REPLAY["FINALITY"], REPLAY["DIGEST"]
BASE = DEVICE["BASE"]
PACKAGE, PORT = ANDROID["PACKAGE"], ANDROID["PORT"]
IOS_TARGET = "aarch64-apple-ios"
IOS_LOGS = ("device-check.out", "device-check.err")
ANDROID_ADVICE = f"Remove it with `adb uninstall {PACKAGE}`"
IOS_ADVICE = "Delete NoctiumDeviceCheck from the Home Screen"
# The retained host report with the same fields and check names as each device report.
SIMILAR = {"swift-ios-device": "swift-ios-simulator", "android-device": "android-emulator"}
STOP_SIGNALS = (signal.SIGTERM, signal.SIGHUP)
# Prints the peak resident size while the app runs, then stops with the app.
MEMORY_LOOP = (
    "n=0; seen=; while [ $n -lt 3000 ]; do "
    f"p=$(pidof {PACKAGE}); "
    'if [ -n "$p" ]; then seen=1; grep VmHWM /proc/$p/status; '
    'elif [ -n "$seen" ]; then exit 0; fi; '
    "n=$((n+1)); sleep 0.2; done"
)


class QualificationError(ValueError):
    """A device run that must not produce a report."""


def require(condition, message):
    if not condition:
        raise QualificationError(message)


def attempt(command, *, timeout, **options):
    """Run one tool. Return its output, or None when it fails or times out."""
    options = {"stdout": subprocess.PIPE, "stderr": subprocess.DEVNULL, "cwd": ROOT} | options
    try:
        result = subprocess.run(
            [str(part) for part in command],
            check=True,
            timeout=timeout,
            stdin=subprocess.DEVNULL,
            **options,
        )
    except subprocess.SubprocessError:
        return None
    return result.stdout or b""


@contextlib.contextmanager
def removing(remove, leftover):
    """Always undo a change to the phone. Name both failures when the run also failed."""
    failure = None
    try:
        yield
    except Exception as error:
        failure = error
        raise
    finally:
        if not remove():
            first = f"{failure}. " if failure else ""
            raise QualificationError(f"{first}{leftover}")


def only_phone(ready, waiting, advice):
    """Refuse to guess when no phone or several phones are connected."""
    require(ready or waiting, f"no physical phone is connected by USB. {advice}")
    count = len(ready) + len(waiting)
    require(count == 1, f"{count} phones are connected by USB. Leave only one connected")
    require(ready, f"the connected phone is {waiting[0] if waiting else ''}. {advice}")
    return ready[0]


def prepare_verifier(context, selected):
    """Build the Rust test that checks the phone's proof on this Mac."""
    print(f"Selected {selected}. Building", file=sys.stderr, flush=True)
    context.rust_tests = AUDIT["build"](context.target, "test", "test", "sdk_host_conformance")


def require_unchanged(built, artifacts):
    require(built == REPLAY["measure"](artifacts), "a build output changed during the run")


def phone_identifier_form(content, identifiers):
    """Report whether any identifier of at least four characters occurs in the content."""
    text = json.dumps(content, ensure_ascii=False).lower()
    values = [str(value or "").strip().lower() for value in identifiers]
    if any(len(value) >= 4 and value in text for value in values):
        return "literal"
    if any(len(value) >= 4 and value.replace("-", "") in text for value in values):
        return "compact"
    return None



def require_searchable(host, phone, advice):
    """Before a long build, refuse a phone whose name every report would contain.

    The finished report is searched for the name. A name such as Phone occurs in the
    fixed text of a report, so that search would refuse a sound run at its end.
    """
    similar = ROOT / "docs/development/host-conformance" / f"{SIMILAR[host]}.json"
    fixed = [
        *DEVICE["REPORT"],
        *DEVICE["MEASUREMENTS"],
        *(DEVICE["SCOPE"][host], DEVICE["MEMORY"][host]),
        *DEVICE["ARTIFACTS"][host],
        "files",
        BASE["OPERATION"],
        json.loads(similar.read_bytes()),
        heading(host, phone),
    ]
    # Four to six hexadecimal digits can occur in a digest by chance.
    short = any(
        re.fullmatch("[0-9a-f]{4,6}", str(value or "").strip().lower())
        for value in phone.identifiers
    )
    require(
        not short and not phone_identifier_form(fixed, phone.identifiers),
        "the name or an identifier of this phone also occurs in the ordinary text of a "
        f"report, so a report could not be searched for it. {advice}",
    )


# Android


def adb_for(env, serial):
    """Bind every later command to one serial number."""

    def adb(*args, timeout=30):
        output = attempt([env["ADB"], "-s", serial, *args], timeout=timeout, env=env)
        return None if output is None else output.decode(errors="replace").strip()

    return adb


def describe_android(env, serial):
    adb = adb_for(env, serial)

    def prop(name):
        value = adb("shell", "getprop", name)
        require(value is not None, "the phone stopped answering while its properties were read")
        return value

    return types.SimpleNamespace(
        adb=adb,
        env=env,
        shell=[env["ADB"], "-s", serial, "shell"],
        facts={name: prop(name) for name in sorted(DEVICE["ANDROID_FACTS"])},
        model=prop("ro.product.model"),
        version=prop("ro.build.version.release"),
        sdk=prop("ro.build.version.sdk"),
        abi=prop("ro.product.cpu.abi"),
        identifiers=[serial, prop("ro.serialno"), prop("ro.boot.serialno")],
    )


def select_android(env):
    """Read the USB devices. Never contact an emulator serial or a network device."""
    advice = "Unlock the phone, turn on USB debugging and accept the key of this Mac"
    listed = attempt([env["ADB"], "devices"], timeout=30, env=env)
    require(listed is not None, "adb cannot list devices")
    ready, waiting = [], []
    for line in listed.decode().splitlines():
        serial, separator, state = line.partition("\t")
        if not separator or serial.startswith("emulator-"):
            continue
        if ":" in serial or "._adb-tls-connect." in serial:
            continue
        if state != "device":
            waiting.append(state or "unavailable")
            continue
        phone = describe_android(env, serial)
        if DEVICE["android_kind"](phone.facts) == "device":
            ready.append(phone)
        else:
            print("Ignoring an Android emulator", file=sys.stderr)
    phone = only_phone(ready, waiting, advice)
    require(phone.abi == "arm64-v8a", f"the phone uses {phone.abi}. The app needs arm64-v8a")
    require(int(phone.sdk) >= 24, "the app needs Android 7.0 or later")
    return phone


def android_state(adb):
    """Explain a failed step when the real cause is a lost phone."""
    if adb("get-state", timeout=10) == "device":
        return ""
    return ". The phone is no longer connected. Check the cable and unlock it"


def android_has_app(adb):
    """Return None when the phone does not answer."""
    listed = adb("shell", "pm", "list", "packages", PACKAGE)
    return None if listed is None else f"package:{PACKAGE}" in listed.splitlines()


def remove_android(adb):
    adb("uninstall", PACKAGE, timeout=60)
    return android_has_app(adb) is False


def refuse_android_app(adb):
    present = android_has_app(adb)
    require(present is not None, "cannot list the apps on the phone" + android_state(adb))
    require(not present, f"{PACKAGE} is already on the phone. {ANDROID_ADVICE}")


@contextlib.contextmanager
def android_app(adb, apk):
    refuse_android_app(adb)
    leftover = f"The test app could not be removed. {ANDROID_ADVICE}"
    with removing(lambda: remove_android(adb), leftover):
        output = adb("install", apk, timeout=600)
        require(
            output is not None and output.splitlines()[-1:] == ["Success"],
            "the test app was not installed. Accept any prompt on the phone" + android_state(adb),
        )
        yield


def instrument(adb, component, *options):
    """Run one test app component and return its output and duration in seconds."""
    started = time.monotonic()
    output = adb(
        "shell", "am", "instrument", "-w", "-r", *options, f"{PACKAGE}/{component}", timeout=1200
    )
    require(output is not None, "the test app did not finish" + android_state(adb))
    return output, round(time.monotonic() - started, 3)


@contextlib.contextmanager
def android_memory(phone, samples):
    """Collect the peak resident size of the test app while the body runs it."""
    sampler = subprocess.Popen(
        [*phone.shell, MEMORY_LOOP],
        env=phone.env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
    )
    try:
        yield
        output, _ = sampler.communicate(timeout=30)
        rows = re.findall(rb"^VmHWM:\s*([0-9]+) kB\s*$", output, re.MULTILINE)
        samples.extend(int(row) * 1024 for row in rows)
    except subprocess.TimeoutExpired:
        raise QualificationError("the memory sampler did not stop with the test app") from None
    finally:
        sampler.kill()
        sampler.communicate()


def android_offline(context, phone, apk):
    samples = []
    with android_app(phone.adb, apk), android_memory(phone, samples):
        output, seconds = instrument(phone.adb, ".WitnessSmoke")
    require(samples, "the peak memory of the test app could not be read")
    report = ANDROID["witness_report"](output)
    prove_seconds = REPLAY["proof_seconds"](report, seconds)
    flags = (
        "wrongArtifactRejected",
        "staleReplyRejected",
        "crossedReplyRejected",
        "cancelledRequestRejected",
    )
    checks = dict.fromkeys(BASE["REFUSALS"], "WitnessSmoke")
    return types.SimpleNamespace(
        intent=REPLAY["write_intent"](context, report["intent"]),
        callbacks=report["callbacks"],
        refusals=REPLAY["refusals"](report, checks, flags),
        seconds=seconds,
        prove_seconds=prove_seconds,
        memory=max(samples),
    )


def require_ledger_images():
    """The ledger never pulls an image, so a missing one must stop the run before the build."""
    for name in ("NODE_IMAGE", "RELAY_IMAGE"):
        image = REPLAY["CHAIN"][name]
        require(
            attempt(["docker", "image", "inspect", image], timeout=40) is not None,
            f"Docker is not running or lacks a pinned ledger image. Run `docker pull {image}`",
        )


def require_loopback_ledger():
    """The phone reaches the ledger through adb, so nothing else may listen on its port."""
    listed = attempt(["lsof", "-nP", "-iTCP:39944", "-sTCP:LISTEN", "-Fn"], timeout=30)
    names = {line[1:] for line in (listed or b"").decode().splitlines() if line.startswith("n")}
    require(names, "no development ledger listens on port 39944")
    require(
        names <= {"127.0.0.1:39944", "[::1]:39944"},
        "the development ledger is reachable from outside this Mac",
    )


def android_forwards(adb):
    """Return None when the phone does not answer."""
    listed = adb("reverse", "--list")
    return None if listed is None else PORT in listed.split()


def remove_android_forward(adb):
    adb("reverse", "--remove", PORT)
    present = android_forwards(adb)
    # A lost phone drops the forward with its connection.
    return present is False or (present is None and android_state(adb) != "")


@contextlib.contextmanager
def android_forward(adb):
    """Carry the ledger port over USB. Leave a forward that someone else made alone."""
    advice = f"Remove it with `adb reverse --remove {PORT}`"
    present = android_forwards(adb)
    require(present is not None, "cannot list the port forwards" + android_state(adb))
    require(not present, f"the phone already forwards {PORT}. {advice}")
    leftover = f"The port forward could not be removed. {advice}"
    with removing(lambda: remove_android_forward(adb), leftover):
        require(
            adb("reverse", "--no-rebind", PORT, PORT) is not None,
            "cannot forward the ledger port over USB" + android_state(adb),
        )
        yield


def android_live(phone, apk):
    """Submit, lose the reply and recover through the USB connection."""
    require_loopback_ledger()
    with android_forward(phone.adb), android_app(phone.adb, apk):
        output, _ = instrument(phone.adb, ".DevelopmentSmoke", "-e", "noctiumLostSubmit", "1")
    pair = ANDROID["instrumentation"](output, lost_submit=True)
    return AUDIT["host_pair"]("android", pair, drop_package_submit=True)


def qualify_android(context):
    env = ANDROID["toolchain"](context.work / "android")
    phone = select_android(env)
    refuse_android_app(phone.adb)
    require_searchable("android-device", phone, "Use another phone")
    require_ledger_images()
    prepare_verifier(context, f"{phone.model}, Android {phone.version}")
    context.auditor = AUDIT["build"](context.target, "build", "example", "sdk_scalar_receipt_audit")
    _, artifacts = REPLAY["build_android"](context, ANDROID, env)
    artifacts.update(verifier=context.rust_tests, auditor=context.auditor)
    built = REPLAY["measure"](artifacts)
    offline = android_offline(context, phone, artifacts["witnessApk"])
    described = describe(context, offline.intent)
    live = types.SimpleNamespace(
        live=lambda _endpoint: android_live(phone, artifacts["androidLossApk"])
    )
    pair = REPLAY["finalize"](context, "android-device", live)
    require_unchanged(built, artifacts)
    with zipfile.ZipFile(artifacts["witnessApk"]) as app:
        native = app.getinfo("lib/arm64-v8a/libnoctium_jni.so").file_size
    return types.SimpleNamespace(
        phone=phone,
        offline=offline,
        described=described,
        artifacts=built,
        app_bytes=artifacts["witnessApk"].stat().st_size,
        native_bytes=native,
        state={"stateBytes": BASE["STATE_BYTES"], "receiptAudit": "rust", **pair},
        submission={
            "outcome": "uncertain",
            "broadcasts": 1,
            "recoveredTransactionId": pair["call"]["transactionId"],
            "check": "DevelopmentSmoke noctiumLostSubmit",
        },
    )


# iPhone


def devicectl(context, *args, timeout=120):
    """Return the versioned JSON result, or None when the command fails."""
    output = context.work / "devicectl.json"
    output.unlink(missing_ok=True)
    command = ["xcrun", "devicectl", *args, "--quiet", "--json-output", output]
    if attempt(command, timeout=timeout) is None:
        return None
    return json.loads(output.read_bytes()).get("result")


def named(value, names):
    """Yield every value stored under one of these keys at any depth."""
    if isinstance(value, dict):
        for key, child in value.items():
            if key in names:
                yield from child if isinstance(child, list) else [child]
            else:
                yield from named(child, names)
    elif isinstance(value, list):
        for child in value:
            yield from named(child, names)


def describe_iphone(row):
    properties = row["properties"]
    hardware, connection = properties["hardware"], properties["connection"]
    secret = {"udid", "ecid", "serialNumber", "tunnelIPAddress"}
    hosts = {"potentialHostnames", "localHostnames"}
    names = [
        part.get("name")
        for part in (properties.get("state", {}), row.get("deviceProperties", {}))
        # A phone that was never renamed is called iPhone, which identifies nobody.
        if part.get("name") not in ("iPhone", hardware.get("marketingName"))
    ]
    return types.SimpleNamespace(
        udid=hardware["udid"],
        paired=connection.get("pairingState") == "paired",
        facts={
            "reality": hardware["reality"],
            "platform": hardware["platform"],
            "deviceType": hardware["deviceType"],
            "transportType": connection.get("transportType", ""),
        },
        model=hardware["productType"],
        version=properties["software"]["osVersionNumber"]["stringValue"],
        identifiers=[row.get("identifier"), *names, *named(row, secret | hosts)],
    )


def wired_iphones(context):
    listed = devicectl(context, "list", "devices")
    require(listed is not None, "devicectl cannot list devices. Install Xcode 27 or later")
    for row in listed["devices"]:
        hardware = row["properties"]["hardware"]
        if hardware.get("platform") != "iOS" or hardware.get("deviceType") != "iPhone":
            continue
        if DEVICE["ios_kind"](describe_iphone(row).facts) != "device":
            continue
        phone = describe_iphone(row)
        if phone.facts["transportType"] == "wired":
            yield phone


def select_iphone(context):
    phones = list(wired_iphones(context))
    ready = [phone for phone in phones if phone.paired]
    waiting = ["not paired with this Mac" for phone in phones if not phone.paired]
    advice = "Unlock the phone, tap Trust and turn on Developer Mode"
    phone = only_phone(ready, waiting, advice)
    # The SDK supports iOS 16. The XCTest library in Xcode 27 needs iOS 17.
    require(int(phone.version.split(".")[0]) >= 17, "the test app needs iOS 17 or later")
    return phone


def team_id():
    """Read the signing team. It is never written to a report or a project file."""
    team = os.environ.get("NOCTIUM_IOS_TEAM_ID", "")
    require(
        re.fullmatch("[A-Z0-9]{10}", team) is not None,
        "set NOCTIUM_IOS_TEAM_ID to your ten-character Apple team ID",
    )
    return team


def stage_ios_project(context, toolchain):
    """Join the packaged SDK, its own tests and the public fixture in one app project."""
    project = context.work / "ios"
    shutil.copytree(ROOT / "tests/device/ios", project)
    REPLAY["run"](
        "device package",
        ["bash", "sdk/swift/package.sh", project / "Noctium", IOS_TARGET],
        env=dict(os.environ, **toolchain),
    )
    for name in ("WitnessSessionTests.swift", "WitnessHandoffTests.swift"):
        shutil.copyfile(project / "Noctium/Tests/NoctiumTests" / name, project / "Tests" / name)
    fixture = project / "Fixture"
    manifest = json.loads((context.bundle / "manifest.json").read_bytes())
    for name in ("manifest.json", *(entry["path"] for entry in manifest["entries"])):
        target = fixture / "bundle" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(context.bundle / name, target)
    shutil.copyfile(context.srs, fixture / "srs")
    shutil.copyfile(REPLAY["CHAIN_PARAMETERS"], fixture / "chain.params")
    shutil.copyfile(REPLAY["CORPUS"], fixture / "corpus.json")
    descriptor = REPLAY["descriptors"](context)[0]
    del descriptor["bundleDirectory"]  # The app fills in its own container path.
    (fixture / "target.json").write_text(json.dumps(descriptor))
    return project


def xcodebuild(context, project, *args, timeout=1800):
    """Keep the full output in a private local log, because it can name the phone."""
    command = [
        "xcrun",
        "xcodebuild",
        "-project",
        project / "NoctiumDeviceCheck.xcodeproj",
        "-scheme",
        "NoctiumDeviceCheck",
        "-derivedDataPath",
        context.work / "derived",
        *args,
    ]
    with context.log.open("ab") as log:
        return attempt(command, timeout=timeout, stdout=log, stderr=log) is not None


def build_ios(context, project, *args):
    """Build the app. The unsigned build check uses the same step without a phone."""
    built = xcodebuild(context, project, *args, "build-for-testing")
    require(built, f"the app did not build. Read {context.log}")
    app = context.work / "derived/Build/Products/Debug-iphoneos/NoctiumDeviceCheck.app"
    return app, app / "PlugIns/NoctiumTests.xctest/NoctiumTests"


def ios_has_app(context, phone, bundle):
    """Return None when the phone does not answer."""
    listed = devicectl(
        context, "device", "info", "apps", "--device", phone.udid, "--bundle-id", bundle
    )
    return None if listed is None else bool(listed["apps"])


def remove_ios(context, phone, bundle):
    devicectl(context, "device", "uninstall", "app", "--device", phone.udid, bundle)
    return ios_has_app(context, phone, bundle) is False


def fetch_ios_log(context, phone, bundle):
    """Copy both output files from the app, or return None when it never started."""
    parts = []
    for name in IOS_LOGS:
        target = context.work / name
        target.unlink(missing_ok=True)
        copied = devicectl(
            context,
            *("device", "copy", "from", "--device", phone.udid),
            *("--domain-type", "appDataContainer", "--domain-identifier", bundle),
            *("--source", f"Documents/{name}", "--destination", str(target)),
        )
        if copied is None or not target.is_file():
            return None
        parts.append(target.read_bytes())
    # XCTest writes this marker without a newline. xcodebuild normally removes it.
    return b"\n".join(parts).replace(b"XCTestOutputBarrier", b"")


def ios_state(context, phone):
    if any(other.udid == phone.udid for other in wired_iphones(context)):
        return ""
    return ". The phone is no longer connected. Check the cable and unlock it"


def refuse_ios_app(context, phone, bundle):
    present = ios_has_app(context, phone, bundle)
    require(present is not None, "cannot list the apps on the phone" + ios_state(context, phone))
    require(not present, f"the test app is already on the phone. {IOS_ADVICE}")


def run_ios_tests(context, phone, project, bundle, selectors, signing):
    """Install and run the tests, then return the output they kept on the phone."""
    only = ["-only-testing:" + name.replace(".", "/", 1) for name in selectors]
    trust = (
        "With a free team, open Settings, General, VPN & Device Management on the phone "
        "and trust your developer account"
    )

    def launch():
        arguments = ("-destination", f"id={phone.udid}", *signing, *only, "test-without-building")
        passed = xcodebuild(context, project, *arguments)
        return passed, fetch_ios_log(context, phone, bundle)

    refuse_ios_app(context, phone, bundle)
    leftover = f"The test app could not be removed. {IOS_ADVICE}"
    with removing(lambda: remove_ios(context, phone, bundle), leftover):
        passed, output = launch()
        if output is None and not passed and sys.stdin.isatty():
            # Trust is possible only while the app is installed.
            input(f"The app did not start. {trust}. Press Return to try again. ")
            passed, output = launch()
        lost = "" if passed else ios_state(context, phone)
        require(
            output is not None or not passed,
            f"the tests ran, but devicectl could not copy their output{ios_state(context, phone)}",
        )
        require(output is not None, f"the app did not start. {trust}{lost}. Read {context.log}")
        with context.log.open("ab") as log:
            log.write(output)
        require(passed, f"the tests failed on the phone{lost}. Read {context.log}")
    return output


def ios_measurements(output):
    """Read the case duration from XCTest, and the proof time and peak footprint from the app."""
    case = re.escape("Test Case '-[" + REPLAY["SWIFT_PROOF"].replace("/", " ") + "]' passed (")
    seconds = re.findall("^" + case + r"([0-9.]+) seconds\)", output.decode(), re.MULTILINE)
    memory = re.findall(rb"^NOCTIUM_DEVICE_PEAK_MEMORY ([0-9]+)$", output, re.MULTILINE)
    require(len(seconds) == len(memory) == 1, "the app did not report its duration and memory")
    statement = REPLAY["marked"](output, "NOCTIUM_SWIFT_STATEMENT ")
    case_seconds = float(seconds[0])
    return case_seconds, REPLAY["proof_seconds"](statement, case_seconds), int(memory[0])


def qualify_ios(context):
    team, phone = team_id(), select_iphone(context)
    phone.identifiers.append(team)
    # Bundle IDs are unique across Apple teams, so derive one without exposing the team.
    bundle = "org.noctium.device-check.t" + hashlib.sha256(team.encode()).hexdigest()[:10]
    refuse_ios_app(context, phone, bundle)
    rename = "Give it another name in Settings, General, About until the run ends"
    require_searchable("swift-ios-device", phone, rename)
    prepare_verifier(context, f"{phone.model}, iOS {phone.version}")
    signing = (f"DEVELOPMENT_TEAM={team}", f"NOCTIUM_BUNDLE_ID={bundle}")
    toolchain = SUITE["apple_toolchain"](context.work, IOS_TARGET)
    project = stage_ios_project(context, toolchain)
    app, tests = build_ios(
        context,
        project,
        *("-destination", f"id={phone.udid}", *signing),
        *("-allowProvisioningUpdates", "-allowProvisioningDeviceRegistration"),
    )
    artifacts = {
        "runtime": project / "Noctium/CNoctium.xcframework/ios-arm64/libnoctium_runtime.a",
        "tests": tests,
        "verifier": context.rust_tests,
    }
    built = REPLAY["measure"](artifacts)
    outputs = []

    def execute(selectors, _mac_fixture):
        outputs.append(run_ios_tests(context, phone, project, bundle, selectors, signing))
        return outputs[0]

    intent, callbacks, refusals = REPLAY["swift_offline"](context, execute)
    described = describe(context, intent)
    require_unchanged(built, artifacts)
    seconds, prove_seconds, memory = ios_measurements(outputs[0])
    return types.SimpleNamespace(
        phone=phone,
        offline=types.SimpleNamespace(
            callbacks=callbacks,
            refusals=refusals,
            seconds=seconds,
            prove_seconds=prove_seconds,
            memory=memory,
        ),
        described=described,
        artifacts=built,
        app_bytes=sum(path.stat().st_size for path in app.rglob("*") if path.is_file()),
        native_bytes=tests.stat().st_size,
        state=None,
        submission=None,
    )


# Report


def describe(context, intent):
    """Verify the phone's public intent on this Mac and compare it with a fresh Rust run."""
    described = REPLAY["rust_test"](context, REPLAY["INTENT_TEST"], NOCTIUM_HOST_INTENT=str(intent))
    output = context.work / "rust"
    output.mkdir()
    REPLAY["rust_test"](
        context,
        REPLAY["RUST_TEST"],
        NOCTIUM_HOST_OUTPUT=str(output),
        NOCTIUM_HOST_CORPUS=str(REPLAY["CORPUS"]),
    )
    reference = REPLAY["rust_test"](
        context, REPLAY["INTENT_TEST"], NOCTIUM_HOST_INTENT=str(output / "rust.intent")
    )
    require(
        BASE["shared"](described) == BASE["shared"](reference),
        "the phone proved a different statement from this Mac",
    )
    return described


def require_private(report, identifiers):
    """Refuse a report that contains anything naming this phone or its owner."""
    form = phone_identifier_form(report, identifiers)
    if form:
        raise QualificationError(f"the report contains a {form} device or account identifier")


def heading(host, phone):
    """The part of a report that is known as soon as the phone is selected."""
    return {
        "format": DEVICE["FORMAT"],
        "schemaVersion": 1,
        "host": host,
        "evidence": DEVICE["KIND"][host](phone.facts),
        "device": {"model": phone.model, "osVersion": phone.version, "facts": phone.facts},
    }


def assemble(host, run, source, compiler):
    phone, described = run.phone, run.described
    report = {
        **heading(host, phone),
        "scope": DEVICE["SCOPE"][host],
        "measurements": {
            "proofCaseSeconds": run.offline.seconds,
            "proveLocallySeconds": run.offline.prove_seconds,
            "peakMemoryBytes": run.offline.memory,
            "peakMemoryMethod": DEVICE["MEMORY"][host],
            "appBytes": run.app_bytes,
            "nativeBytes": run.native_bytes,
        },
        "source": source,
        "compilerDigest": compiler,
        "artifacts": run.artifacts,
        "operation": BASE["OPERATION"],
        "statement": {
            "proofVerified": True,
            "callbacks": run.offline.callbacks,
            **described["statement"],
        },
        "encoding": {
            key: described["encoding"][key] for key in ("canonical", "bytes", "publicIntentSha256")
        },
        "callData": described["callData"],
        "finalizedState": run.state,
        "refusals": run.offline.refusals,
        "submission": run.submission,
    }
    require_private(report, phone.identifiers)
    DEVICE["check_report"](report)
    return report


PARAMETERS = {"ios": ("bls_midnight_2p9",), "android": REPLAY["PARAMETERS"]["android-emulator"]}
HOSTS = {
    "ios": ("swift-ios-device", qualify_ios),
    "android": ("android-device", qualify_android),
}


def qualify(context, platform):
    host, runner = HOSTS[platform]
    bundle = Path(os.environ.get("NOCTIUM_TYPED_WITNESS_BUNDLE", ""))
    require(
        bundle.is_absolute() and bundle.is_dir(),
        "set NOCTIUM_TYPED_WITNESS_BUNDLE to an existing absolute path",
    )
    source = BASE["source_digest"](host)
    context.params, _ = AUDIT["parameters"](PARAMETERS[platform])
    context.bundle = AUDIT["verified_bundle"]()
    compiler = BASE["IDENTITY"]["bundled_compiler"](ROOT, {"scalar": context.bundle})
    context.srs = context.params / "bls_midnight_2p9"
    require(DIGEST(REPLAY["CORPUS"]) == BASE["OPERATION"]["corpusSha256"], "wrong shared corpus")
    return assemble(host, runner(context), source, compiler)


def compare_with_hosts(output):
    """Show the comparison. Stale desktop reports do not undo a finished phone run."""
    hosts = sorted((ROOT / "docs/development/host-conformance").glob("*.json"))
    absent = BASE["HOSTS"].keys() - {path.stem for path in hosts}
    others = [path for path in sorted(DEVICE["REPORTS"].glob("*.json")) if path != output]
    pending = [part for name in sorted(absent) for part in ("--pending", name)]
    paths = [str(path) for path in (*hosts, *others, output)]
    if DEVICE["main"]([*paths, *pending, "--table"]) != 0:
        print("The phone report is saved. Only the comparison failed.", file=sys.stderr)


def stop(signum, frame):
    """Leave through every cleanup step. A closing terminal can send its signal twice."""
    for number in STOP_SIGNALS:
        signal.signal(number, signal.SIG_IGN)
    REPLAY["CPP"]["terminate"](signum, frame)


def prepare_environment():
    for number in STOP_SIGNALS:
        if signal.getsignal(number) != signal.SIG_IGN:  # nohup asks to outlive the terminal.
            signal.signal(number, stop)
    os.umask(0o077)
    for key in ("CARGO_BUILD_BUILD_DIR", "DYLD_LIBRARY_PATH", "DYLD_INSERT_LIBRARIES"):
        os.environ.pop(key, None)
    os.environ.update(CARGO_NET_OFFLINE="true", RUSTUP_AUTO_INSTALL="0")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("platform", choices=HOSTS)
    parser.add_argument("--output", type=Path, help="report to write instead of the retained one")
    args = parser.parse_args()
    prepare_environment()
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    log = scratch / f"device-{args.platform}.log"
    log.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory(prefix="device.", dir=scratch) as directory:
        context = types.SimpleNamespace(
            work=Path(directory),
            # Another worktree can replace the outputs of the shared Cargo target.
            target=REPLAY["private_target"](Path(directory)),
            library="libnoctium_runtime.dylib",
            log=log,
        )
        report = qualify(context, args.platform)
    output = args.output or DEVICE["REPORTS"] / f"{report['host']}.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n")
    log.unlink(missing_ok=True)  # It can name the phone and is only useful after a failure.
    print(f"Wrote {output}", file=sys.stderr)
    compare_with_hosts(output)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(f"Device qualification failed: {type(error).__name__}: {error}")
