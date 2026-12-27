"""Device runner tests with fake adb and devicectl executables.

These exercise selection, cleanup, refusal and report rules only. No phone, simulator,
emulator, proof or ledger runs here, so a pass is not evidence about any device.
"""
import contextlib
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import signal
import subprocess
import sys
import tempfile
import time
import types
import unittest
from unittest import mock
import zipfile

ROOT = Path(__file__).resolve().parents[1]
HOST_TESTS = runpy.run_path(str(ROOT / "tests/test_sdk_host_conformance.py"))
RUNNER = runpy.run_path(str(ROOT / "scripts/proofs/qualify-device.py"))
DEVICE, BASE, PACKAGE = RUNNER["DEVICE"], RUNNER["BASE"], RUNNER["PACKAGE"]
digest, sample = HOST_TESTS["digest"], HOST_TESTS["sample"]
COMPILER, write_bundle = HOST_TESTS["COMPILER"], HOST_TESTS["write_bundle"]
SERIAL, UDID = "R5CT10ABCDE", "00008150-001A2B3C4D5E6F70"
TEAM, BUNDLE = "A1B2C3D4E5", "org.noctium.device-check.test"
PHONE = {"ro.kernel.qemu": "", "ro.boot.qemu": "", "ro.hardware": "tensor",
         "ro.build.fingerprint": "google/panther/panther:16/BP1A.250505.005/13277630:user/release-keys",
         "ro.product.model": "Pixel 7", "ro.build.version.release": "16",
         "ro.build.version.sdk": "36", "ro.product.cpu.abi": "arm64-v8a",
         "ro.serialno": SERIAL, "ro.boot.serialno": SERIAL}
EMULATOR = PHONE | {"ro.boot.qemu": "1", "ro.hardware": "ranchu",
                    "ro.build.fingerprint": "Android/sdk_phone64_arm64/emu64a:15/A/1:userdebug/test-keys"}
WITNESS = ("INSTRUMENTATION_RESULT: stream=Noctium Android witness passed\n"
           "{report}\nINSTRUMENTATION_CODE: -1\n")
FLAGS = ("wrongArtifactRejected", "staleReplyRejected", "crossedReplyRejected",
         "cancelledRequestRejected")
HEX = re.compile("(0x)?[0-9a-f]{16,}")
SWIFT_LOG = {
    "device-check.err": "Checker\nXCTestOutputBarrierTest Case '-[NoctiumTests.WitnessSessionTests "
                        "testAuthenticatedWitnessProvesLocally]'"
                        " passed (2.125 seconds).\n",
    "device-check.out": "XCTestOutputBarrierNOCTIUM_DEVICE_PEAK_MEMORY 73400320\nXCTestOutputBarrier\n"
                        'NOCTIUM_SWIFT_STATEMENT {"proveLocallySeconds":1.25}\n'}

# Each fake keeps its world in one JSON file and appends every call to a log.
FAKE = '''#!{python}
import json, os, pathlib, signal, sys, time
root = pathlib.Path({root!r})
world = json.loads((root / "world").read_text())
args = sys.argv[1:]
with (root / "calls").open("a") as log:
    log.write(json.dumps(args) + "\\n")
def save():
    (root / "world").write_text(json.dumps(world))
{body}
'''
ADB = '''
if args == ["devices"]:
    print("List of devices attached")
    for serial, phone in world.items():
        if phone["state"] != "gone":
            print(serial + "\\t" + phone["state"])
    sys.exit()
assert args[0] == "-s"
phone, args = world[args[1]], args[2:]
if phone["state"] != "device":
    sys.exit(1)
if args == ["get-state"]:
    print("device")
elif args[:2] == ["shell", "getprop"]:
    print(phone["props"].get(args[2], ""))
elif args[:4] == ["shell", "pm", "list", "packages"]:
    print("package:" + args[4] if phone["app"] else "")
elif args[0] == "install":
    phone["app"] = phone["install"] == "Success"
    save()
    print("Performing Streamed Install\\n" + phone["install"])
elif args[0] == "uninstall":
    if phone["hang"]:
        os.kill(os.getppid(), signal.SIGHUP)  # The terminal signals again during cleanup.
        time.sleep(0.5)
    if not phone["stuck"]:
        phone["app"] = False
        save()
        print("Success")
elif args[:3] == ["shell", "am", "instrument"]:
    if phone["hang"]:
        (root / "running").touch()
        time.sleep(60)
    if phone["lose"]:
        phone["state"] = "gone"
        save()
        sys.exit(1)
    stream = phone["stream"]
    print(stream[args[-1].split("/")[1]] if isinstance(stream, dict) else stream)
elif args[0] == "shell" and "VmHWM" in args[1]:
    print("VmHWM:\\t   1000 kB\\nVmHWM:\\t   3000 kB\\nVmHWM:\\t   2000 kB")
elif args == ["reverse", "--list"]:
    if phone["forward"] == "silent":
        sys.exit(1)
    print("UsbFfs tcp:39944 tcp:39944" if phone["forward"] else "")
elif args[0] == "reverse":
    if args[1] == "--remove" and phone["forward"] in ("stuck", "silent"):
        sys.exit(1)
    phone["forward"] = (phone["forwards"] or True) if args[1] == "--no-rebind" else False
    save()
else:
    sys.exit("unexpected adb call")
'''
XCRUN = '''
if args[0] == "xcodebuild":
    phone = next(p for p in world["phones"] if "id=" + p["udid"] in args)
    if "build-for-testing" in args:
        sys.exit()
    phone["app"] = True
    if phone["lose"]:
        phone["wired"] = False
    save()
    sys.exit(1 if phone["lose"] or not phone["pass"] else 0)
assert args[0] == "devicectl"
output = pathlib.Path(args[args.index("--json-output") + 1])
def reply(result):
    output.write_text(json.dumps({"result": result}))
    sys.exit()
if args[1:3] == ["list", "devices"]:
    reply({"devices": [p["row"] for p in world["phones"] if p["wired"]]})
phone = next(p for p in world["phones"] if p["udid"] == args[args.index("--device") + 1])
if not phone["wired"]:
    sys.exit(1)
if args[2:4] == ["info", "apps"]:
    reply({"apps": [{}] if phone["app"] else []})
if args[2:4] == ["copy", "from"]:
    name = args[args.index("--source") + 1].removeprefix("Documents/")
    if name not in phone["log"]:
        sys.exit(1)
    pathlib.Path(args[args.index("--destination") + 1]).write_text(phone["log"][name])
    reply({})
if args[2:4] == ["uninstall", "app"]:
    if not phone["stuck"]:
        phone["app"] = False
        save()
    reply({})
sys.exit("unexpected devicectl call")
'''


def android(props=PHONE, state="device", **changes):
    return {"state": state, "props": props, "app": False, "install": "Success", "stuck": False,
            "lose": False, "stream": "", "hang": False, "forward": False, "forwards": ""} | changes


def iphone(udid=UDID, reality="physical", transport="wired", pairing="paired",
           name="Ada Example's phone", **changes):
    row = {"identifier": "6F9619FF-8B86-D011-B42D-00C04FC964FF",
           "deviceProperties": {"name": name},
           "hardwareProperties": {"udid": udid, "serialNumber": "F2LXK0ABCD", "ecid": 6871947673600},
           "properties": {
               "connection": {"pairingState": pairing, "transportType": transport},
               "hardware": {"udid": udid, "reality": reality, "platform": "iOS",
                            "deviceType": "iPhone", "productType": "iPhone18,1",
                            "marketingName": "iPhone 17 Pro"},
               "software": {"osVersionNumber": {"stringValue": "27.1"}},
               "state": {"name": name}}}
    return {"udid": udid, "row": row, "wired": True, "app": False, "stuck": False, "lose": False,
            "pass": True, "log": SWIFT_LOG} | changes


# A separate process, because the test sends it a real signal.
STOPPED = '''
import os, runpy, signal, sys, tempfile
signal.signal(signal.SIGHUP, signal.SIG_DFL)  # The tests themselves may run under nohup.
runner = runpy.run_path(sys.argv[1])
runner["android_live"].__globals__["require_loopback_ledger"] = lambda: None
runner["prepare_environment"]()
with tempfile.TemporaryDirectory(dir=sys.argv[3]):
    runner["android_live"](runner["describe_android"](os.environ, sys.argv[2]), "loss.apk")
'''


class FakeTools(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.context = types.SimpleNamespace(work=self.root, log=self.root / "log")
        self.env = dict(os.environ, ADB=str(self.root / "adb"))

    def install(self, name, body, world):
        self.save(world)
        path = self.root / name
        path.write_text(FAKE.replace("{python}", sys.executable).replace("{root!r}", repr(str(self.root)))
                        .replace("{body}", body))
        path.chmod(0o755)
        patch = mock.patch.dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}")
        patch.start()
        self.addCleanup(patch.stop)

    def save(self, world):
        (self.root / "world").write_text(json.dumps(world))

    def world(self):
        return json.loads((self.root / "world").read_text())

    def calls(self):
        path = self.root / "calls"
        return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []

    def refused(self, message):
        return self.assertRaisesRegex(RUNNER["QualificationError"], message)


class AndroidTests(FakeTools):
    def select(self, **phones):
        self.install("adb", ADB, {name.replace("__", ":"): row for name, row in phones.items()})
        with contextlib.redirect_stderr(io.StringIO()):
            return RUNNER["select_android"](self.env)

    def offline(self, proof_time=0.002, **changes):
        report = dict.fromkeys(FLAGS, True) | {
            "callbacks": BASE["CALLBACKS"], "proveLocallySeconds": proof_time,
            "intent": {"publicIntentHex": "00",
                       "publicIntentSha256": hashlib.sha256(b"\0").hexdigest()}}
        stream = WITNESS.format(report=json.dumps(report))
        phone = self.select(**{SERIAL: android(stream=stream, **changes)})
        return RUNNER["android_offline"](self.context, phone, self.root / "witness.apk")

    def test_no_device_is_refused(self):
        with self.refused("no physical phone is connected by USB"):
            self.select()

    def test_two_devices_are_refused_even_when_one_is_locked(self):
        for other in (android(), android(state="unauthorized")):
            with self.subTest(state=other["state"]), self.refused("2 phones are connected"):
                self.select(**{SERIAL: android(), "ZY22BBBBBB": other})

    def test_an_unauthorized_phone_is_named_as_such(self):
        with self.refused("the connected phone is unauthorized. Unlock the phone"):
            self.select(**{SERIAL: android(state="unauthorized")})

    def test_an_emulator_posing_as_a_device_is_refused(self):
        posing = [EMULATOR, PHONE | {"ro.kernel.qemu": "1"}, PHONE | {"ro.boot.qemu": "1"},
                  PHONE | {"ro.hardware": "ranchu"},
                  PHONE | {"ro.build.fingerprint": EMULATOR["ro.build.fingerprint"]}]
        for props in posing:
            with self.subTest(props=props), self.refused("no physical phone"):
                self.select(**{SERIAL: android(props)})

    def test_emulators_and_network_devices_are_never_contacted(self):
        phone = self.select(**{"emulator-5554": android(EMULATOR), "192.168.1.9__5555": android(),
                               SERIAL: android()})
        self.assertEqual(phone.model, "Pixel 7")
        self.assertEqual({call[1] for call in self.calls() if call[0] == "-s"}, {SERIAL})

    def test_a_run_reads_the_report_and_removes_only_its_own_app(self):
        run = self.offline()
        self.assertEqual(run.memory, 3000 * 1024)
        self.assertGreater(run.seconds, 0)
        self.assertEqual(run.prove_seconds, 0.002)
        self.assertEqual(set(run.refusals), set(BASE["REFUSALS"]))
        self.assertIs(self.world()[SERIAL]["app"], False)
        removed = [call[2:] for call in self.calls() if "uninstall" in call]
        self.assertEqual(removed, [["uninstall", PACKAGE]])

    def test_a_proof_time_longer_than_the_run_is_refused(self):
        with self.assertRaisesRegex(ValueError, "proof time"):
            self.offline(proof_time=600)
        self.assertIs(self.world()[SERIAL]["app"], False)

    def test_an_app_that_already_exists_is_left_alone(self):
        with self.refused("is already on the phone"):
            self.offline(app=True)
        self.assertIs(self.world()[SERIAL]["app"], True)
        self.assertFalse([call for call in self.calls() if "uninstall" in call])

    def test_a_refused_install_is_reported(self):
        with self.refused("the test app was not installed"):
            self.offline(install="Failure [INSTALL_FAILED_USER_RESTRICTED]")

    def test_a_phone_lost_during_the_run_names_both_problems(self):
        with self.refused("did not finish. The phone is no longer connected.*could not be removed"):
            self.offline(lose=True)

    def test_an_uninstall_failure_fails_the_run(self):
        with self.refused(f"could not be removed. Remove it with `adb uninstall {PACKAGE}`"):
            self.offline(stuck=True)

    def live(self, **changes):
        phone = self.select(**{SERIAL: android(**changes)})
        with mock.patch.dict(RUNNER["android_live"].__globals__, require_loopback_ledger=lambda: None):
            RUNNER["android_live"](phone, self.root / "loss.apk")

    def test_the_ledger_forward_is_always_removed(self):
        with self.refused("the test app was not installed"):
            self.live(install="Failure")
        self.assertIs(self.world()[SERIAL]["forward"], False)
        self.assertEqual([call[2:] for call in self.calls() if "reverse" in call],
                         [["reverse", "--list"],
                          ["reverse", "--no-rebind", "tcp:39944", "tcp:39944"],
                          ["reverse", "--remove", "tcp:39944"], ["reverse", "--list"]])

    def test_a_forward_left_on_a_connected_phone_is_reported_with_its_command(self):
        command = "The port forward could not be removed. Remove it with `adb reverse --remove tcp:39944`"
        with self.refused(f"the test app was not installed.*{command}"):
            self.live(install="Failure", forwards="stuck")

    def test_a_phone_that_does_not_answer_about_its_forward_is_reported(self):
        with self.refused("the test app was not installed.*could not be removed.*adb reverse --remove"):
            self.live(install="Failure", forwards="silent")

    def test_a_lost_phone_has_no_forward_to_remove(self):
        with self.refused("did not finish.*could not be removed") as caught:
            self.live(lose=True)
        self.assertNotIn("forward", str(caught.exception))

    def test_a_forward_that_already_exists_is_left_alone(self):
        with self.refused("already forwards tcp:39944. Remove it with `adb reverse --remove"):
            self.live(forward=True)
        self.assertIs(self.world()[SERIAL]["forward"], True)

    def test_a_closing_terminal_or_a_stop_request_cleans_up(self):
        work = self.root / "work"
        work.mkdir()
        for number in (signal.SIGHUP, signal.SIGTERM):
            with self.subTest(signal=number.name):
                (self.root / "running").unlink(missing_ok=True)
                self.select(**{SERIAL: android(hang=True)})
                with subprocess.Popen([sys.executable, "-B", "-c", STOPPED, RUNNER["__file__"], SERIAL, work],
                                      env=self.env) as run:
                    self.addCleanup(run.kill)
                    deadline = time.monotonic() + 30
                    while not (self.root / "running").exists():
                        self.assertIsNone(run.poll())
                        self.assertLess(time.monotonic(), deadline)
                        time.sleep(0.05)
                    phone = self.world()[SERIAL]
                    self.assertTrue(phone["app"] and phone["forward"] and list(work.iterdir()))
                    run.send_signal(number)
                    self.assertEqual(run.wait(30), 128 + number)
                phone = self.world()[SERIAL]
                self.assertEqual((phone["app"], phone["forward"], list(work.iterdir())),
                                 (False, False, []))

    def test_nohup_still_outlives_the_terminal(self):
        script = ("import runpy, signal, sys; signal.signal(signal.SIGHUP, signal.SIG_IGN); "
                  "runner = runpy.run_path(sys.argv[1]); runner['prepare_environment'](); "
                  "signal.raise_signal(signal.SIGHUP)")
        subprocess.run([sys.executable, "-B", "-c", script, RUNNER["__file__"]], check=True, timeout=60)

    def test_a_missing_ledger_image_is_named_with_its_command(self):
        images = [RUNNER["REPLAY"]["CHAIN"][name] for name in ("NODE_IMAGE", "RELAY_IMAGE")]
        docker = "sys.exit(args[:2] != ['image', 'inspect'] or args[2] not in world)"
        self.install("docker", docker, images)
        RUNNER["require_ledger_images"]()
        for missing in images:
            self.save([image for image in images if image != missing])
            with self.subTest(missing=missing), self.refused(f"Run `docker pull {missing}`"):
                RUNNER["require_ledger_images"]()

    def test_a_ledger_that_listens_beyond_loopback_is_refused(self):
        cases = {"n127.0.0.1:39944": None, "n127.0.0.1:39944\nn*:39944": "outside this Mac",
                 "n192.168.1.4:39944": "outside this Mac", "p12": "no development ledger"}
        for listing, message in cases.items():
            self.install("lsof", f"print({listing!r})", {})
            with self.subTest(listing=listing):
                if message is None:
                    RUNNER["require_loopback_ledger"]()
                else:
                    with self.refused(message):
                        RUNNER["require_loopback_ledger"]()


class IPhoneTests(FakeTools):
    def select(self, *phones):
        self.install("xcrun", XCRUN, {"phones": phones})
        return RUNNER["select_iphone"](self.context)

    def run_tests(self, **changes):
        phone = self.select(iphone(**changes))
        with mock.patch.object(sys, "stdin", io.StringIO()):
            return RUNNER["run_ios_tests"](self.context, phone, self.root, BUNDLE, ("A.B/c",), ())

    def test_no_device_is_refused(self):
        for phones in ((), (iphone(transport="localNetwork"),)):
            with self.subTest(phones=len(phones)), self.refused("no physical phone"):
                self.select(*phones)

    def test_two_devices_are_refused(self):
        with self.refused("2 phones are connected"):
            self.select(iphone(), iphone("00008150-00FFFFFFFFFFFFFF"))

    def test_a_simulator_posing_as_a_wired_phone_is_refused(self):
        with self.refused("no physical phone"):
            self.select(iphone(reality="simulated"))

    def test_an_unpaired_phone_is_named_as_such(self):
        with self.refused("the connected phone is not paired with this Mac"):
            self.select(iphone(pairing="unpaired"))

    def test_a_phone_older_than_the_test_library_is_refused(self):
        old = iphone()
        old["row"]["properties"]["software"]["osVersionNumber"]["stringValue"] = "16.7"
        with self.refused("needs iOS 17 or later"):
            self.select(old)

    def test_a_run_uses_one_phone_and_removes_only_its_own_app(self):
        output = self.run_tests()
        self.assertEqual(RUNNER["ios_measurements"](output), (2.125, 1.25, 73400320))
        with self.assertRaisesRegex(ValueError, "proof time"):
            RUNNER["ios_measurements"](output.replace(b":1.25}", b":2.126}"))
        self.assertIs(self.world()["phones"][0]["app"], False)
        removed = [call[4:7] for call in self.calls() if "uninstall" in call]
        self.assertEqual(removed, [["--device", UDID, BUNDLE]])

    def test_an_app_that_already_exists_is_left_alone(self):
        with self.refused("already on the phone"):
            self.run_tests(app=True)
        self.assertFalse([call for call in self.calls() if "uninstall" in call])

    def test_failed_tests_and_an_app_that_never_started_are_refused(self):
        with self.refused("the tests failed on the phone"):
            self.run_tests(**{"pass": False})
        with self.refused("the app did not start.*trust your developer account"):
            self.run_tests(**{"pass": False, "log": {}})
        with self.refused("devicectl could not copy their output"):
            self.run_tests(log={"device-check.out": "only one file"})

    def test_the_app_library_is_built_in_the_target_of_the_run(self):
        built = []
        with mock.patch.dict(RUNNER["REPLAY"], run=lambda *_, env: built.append(env)):
            with mock.patch.dict(os.environ, CARGO_TARGET_DIR="private"):
                with self.assertRaisesRegex(
                    FileNotFoundError, "WitnessSessionTests.swift"
                ):  # Nothing was packaged.
                    RUNNER["stage_ios_project"](self.context, {"RUSTUP_HOME": "clone"})
        self.assertEqual([(env["CARGO_TARGET_DIR"], env["RUSTUP_HOME"]) for env in built],
                         [("private", "clone")])

    def test_only_an_app_that_did_not_start_waits_for_trust(self):
        phone = self.select(iphone(**{"pass": False, "log": {}}))
        terminal = mock.Mock(isatty=lambda: True)

        def trust(prompt):
            self.assertIn("trust your developer account", prompt)
            world = self.world()
            world["phones"][0].update({"pass": True, "log": SWIFT_LOG})
            self.save(world)

        arguments = (self.context, phone, self.root, BUNDLE, ("A.B/c",), ())
        with mock.patch.object(sys, "stdin", terminal):
            with mock.patch("builtins.input", side_effect=trust) as prompt:
                RUNNER["ios_measurements"](RUNNER["run_ios_tests"](*arguments))
                self.assertEqual(prompt.call_count, 1)
            self.save({"phones": [iphone(log={})]})
            with mock.patch("builtins.input", side_effect=AssertionError("prompted")):
                with self.refused("devicectl could not copy their output"):
                    RUNNER["run_ios_tests"](*arguments)

    def test_a_phone_lost_during_the_run_names_both_problems(self):
        with self.refused("The phone is no longer connected.*could not be removed"):
            self.run_tests(lose=True)

    def test_an_uninstall_failure_fails_the_run(self):
        with self.refused("could not be removed. Delete NoctiumDeviceCheck"):
            self.run_tests(stuck=True)

    def test_the_team_id_must_come_from_the_environment(self):
        for value in ("", "short", "a1b2c3d4e5"):
            environment = mock.patch.dict(os.environ, NOCTIUM_IOS_TEAM_ID=value)
            with self.subTest(value=value), environment, self.refused("set NOCTIUM_IOS_TEAM_ID"):
                RUNNER["team_id"]()


def device_report(host, source):
    """Build a valid synthetic report from the host sample."""
    base = sample("rust", source)
    base = json.loads(json.dumps(base).replace(digest("rust", "i"), digest(host, "i")))
    for role in ("deployment", "call"):
        base["finalizedState"][role] = HOST_TESTS["receipt"](
            host, role, "Deploy" if role == "deployment" else "Call", "5" if role == "deployment" else "8")
    base["submission"]["recoveredTransactionId"] = base["finalizedState"]["call"]["transactionId"]
    del base["platform"]
    if host == "swift-ios-device":
        base.update(finalizedState=None, submission=None)
        facts = {"reality": "physical", "platform": "iOS", "deviceType": "iPhone", "transportType": "wired"}
        device = {"model": "iPhone18,1", "osVersion": "27.1", "facts": facts}
    else:
        facts = {name: PHONE[name] for name in sorted(DEVICE["ANDROID_FACTS"])}
        device = {"model": "Pixel 7", "osVersion": "16", "facts": facts}
    return copy.deepcopy(base | {
        "format": DEVICE["FORMAT"], "host": host, "evidence": "device", "device": device,
        "scope": DEVICE["SCOPE"][host], "source": source,
        "artifacts": {name: digest(host, name) for name in DEVICE["ARTIFACTS"][host]},
        "measurements": {"proofCaseSeconds": 2.5, "proveLocallySeconds": 1.5, "peakMemoryBytes": 1, "appBytes": 1,
                         "nativeBytes": 1, "peakMemoryMethod": DEVICE["MEMORY"][host]}})


class DeviceReportTests(unittest.TestCase):
    def setUp(self):
        # Every report uses the same source record, so only the report rules are under test.
        self.source = {"files": 1, "sha256": digest("source")}
        for scope in (BASE["compare"].__globals__, BASE):
            patch = mock.patch.dict(scope, source_digest=lambda _host, _root=None: self.source)
            patch.start()
            self.addCleanup(patch.stop)
        self.hosts = [sample(host, self.source) for host in BASE["HOSTS"]]
        self.ios = device_report("swift-ios-device", self.source)
        self.android = device_report("android-device", self.source)

    def refuses(self, message, *devices):
        with self.assertRaisesRegex(BASE["ConformanceError"], message):
            DEVICE["compare"]([*self.hosts, *devices])

    def test_missing_devices_are_pending_and_do_not_fail(self):
        result = DEVICE["compare"](self.hosts)
        self.assertEqual(result["pendingDevices"], ["swift-ios-device", "android-device"])
        self.assertEqual(result["physicalDevices"], [])
        self.assertIs(result["complete"], False)
        self.assertEqual(DEVICE["table"](result, self.hosts).count("device, pending"), 2)

    def test_device_reports_are_compared_and_state_their_scope(self):
        reports = [*self.hosts, self.ios, self.android]
        result = DEVICE["compare"](reports)
        self.assertEqual((result["pendingDevices"], result["complete"]), ([], True))
        self.assertIs(result["releaseApproved"], False)
        self.assertEqual([row["host"] for row in result["physicalDevices"]],
                         ["swift-ios-device", "android-device"])
        self.assertIn("submission", result["physicalDevices"][0]["scope"]["notRun"])
        rows = DEVICE["table"](result, reports).splitlines()
        self.assertIn("iPhone18,1, iOS 27.1 | Equal | Not run | Refused | Not run", rows[-2])
        self.assertIn("Equal, block 8", rows[-1])

    def test_simulator_and_emulator_reports_cannot_use_a_device_name(self):
        self.ios["device"]["facts"]["reality"] = "simulated"
        self.refuses("swift-ios-device evidence kind", self.ios)
        for name, value in (("ro.kernel.qemu", "1"), ("ro.boot.qemu", "1"), ("ro.hardware", "ranchu"),
                            ("ro.build.fingerprint", EMULATOR["ro.build.fingerprint"])):
            with self.subTest(fact=name):
                self.setUp()
                self.android["device"]["facts"][name] = value
                self.refuses("android-device evidence kind", self.android)
        for source, name in (("swift-ios-simulator", "swift-ios-device"),
                             ("android-emulator", "android-device")):
            self.refuses("device report: missing", sample(source, self.source) | {"host": name})

    def test_a_device_report_names_the_compiler_of_the_hosts(self):
        DEVICE["compare"]([*self.hosts, self.ios])
        self.ios["compilerDigest"] = "6" * 64
        with self.assertRaisesRegex(BASE["ConformanceError"],
                                    "swift-ios-device compilerDigest differs from rust"):
            DEVICE["compare"]([*self.hosts, self.ios])
        self.ios["compilerDigest"] = "A" * 64
        self.refuses("swift-ios-device compilerDigest: expected a SHA-256 digest", self.ios)
        del self.ios["compilerDigest"]
        self.refuses("device report: missing compilerDigest", self.ios)

    def test_a_device_report_cannot_use_a_simulator_or_emulator_name(self):
        for report, name in ((self.ios, "swift-ios-simulator"), (self.android, "android-emulator")):
            with self.subTest(name=name):
                hosts = [row for row in self.hosts if row["host"] != name]
                with self.assertRaisesRegex(BASE["ConformanceError"], name):
                    DEVICE["compare"]([*hosts, report | {"host": name}])

    def test_every_build_output_must_be_recorded(self):
        for report in (self.ios, self.android):
            for name in DEVICE["ARTIFACTS"][report["host"]]:
                with self.subTest(host=report["host"], name=name):
                    changed = copy.deepcopy(report)
                    del changed["artifacts"][name]
                    self.refuses(f"{report['host']} artifacts: missing {name}", changed)

    def test_an_iphone_report_needs_a_cable(self):
        self.ios["device"]["facts"]["transportType"] = "localNetwork"
        self.refuses("swift-ios-device transport", self.ios)

    def test_the_proof_time_fits_inside_its_case(self):
        for name, value in (("proveLocallySeconds", 2.6), ("proveLocallySeconds", 0),
                            ("proveLocallySeconds", "1"), ("proofCaseSeconds", 3601)):
            with self.subTest(name=name, value=value):
                self.setUp()
                self.ios["measurements"][name] = value
                self.refuses(f"swift-ios-device {name}", self.ios)
        self.setUp()
        del self.android["measurements"]["proveLocallySeconds"]
        self.refuses("missing proveLocallySeconds", self.android)

    def test_an_iphone_report_cannot_claim_submission(self):
        self.ios["finalizedState"] = self.android["finalizedState"]
        self.refuses("swift-ios-device finalizedState", self.ios)
        self.setUp()
        self.ios["scope"] = DEVICE["SCOPE"]["android-device"]
        self.refuses("swift-ios-device scope", self.ios)

    def test_differences_refusals_reuse_and_stale_source_are_refused(self):
        self.ios["statement"]["sharedFields"][3] = digest("other")
        self.refuses("statement fields differ", self.ios)
        self.setUp()
        self.ios["refusals"]["cancellation"]["refused"] = False
        self.refuses("cancellation refused", self.ios)
        self.setUp()
        self.ios["encoding"]["publicIntentSha256"] = self.hosts[0]["encoding"]["publicIntentSha256"]
        self.refuses("reuses evidence", self.ios)
        self.setUp()
        self.refuses("more than one report", self.ios, self.ios)
        self.android["source"] = {"files": 1, "sha256": digest("older")}
        self.refuses("source has changed", self.android)

    def test_identifier_shapes_and_extra_fields_are_refused(self):
        for value in (UDID, "6F9619FF-8B86-D011-B42D-00C04FC964FF", "Ada's phone", "ada@example.org"):
            with self.subTest(model=value):
                self.setUp()
                self.ios["device"]["model"] = value
                self.refuses("swift-ios-device model", self.ios)
        self.setUp()
        self.android["device"]["facts"]["ro.build.fingerprint"] += "/0123456789abcdef"
        self.refuses("ro.build.fingerprint looks like an identifier", self.android)
        self.ios["device"]["udid"] = UDID
        self.refuses("unexpected udid", self.ios)

    def test_an_identifier_never_reaches_a_written_report(self):
        phone = RUNNER["describe_iphone"](iphone()["row"])
        self.assertTrue({UDID, "F2LXK0ABCD", 6871947673600, "Ada Example's phone",
                         "6F9619FF-8B86-D011-B42D-00C04FC964FF"} <= set(phone.identifiers))
        RUNNER["require_private"](self.ios, phone.identifiers)
        for value in (*phone.identifiers, TEAM):
            leaked = copy.deepcopy(self.ios)
            leaked["refusals"]["cancellation"]["check"] = f"ran on {str(value).lower()}"
            with self.subTest(value=value), self.assertRaisesRegex(
                    RUNNER["QualificationError"], "^the report contains a literal device or account identifier$") as caught:
                RUNNER["require_private"](leaked, [*phone.identifiers, TEAM])
            self.assertNotIn(str(value), str(caught.exception))

    def test_compact_identifier_is_refused_without_echoing_its_value(self):
        RUNNER["require_private"](self.ios, ["sample-identifier"])
        with self.assertRaisesRegex(RUNNER["QualificationError"],
                                    "^the report contains a compact device or account identifier$"):
            RUNNER["require_private"]({"model": "SampleIdentifier"}, ["sample-identifier"])

    def test_the_runner_assembles_a_report_only_from_device_facts(self):
        phone = RUNNER["describe_iphone"](iphone()["row"])
        run = types.SimpleNamespace(
            phone=phone, artifacts=self.ios["artifacts"], app_bytes=9, native_bytes=4, state=None,
            submission=None, described=self.ios,
            offline=types.SimpleNamespace(callbacks=BASE["CALLBACKS"], seconds=2.5, memory=7,
                                          prove_seconds=1.235, refusals=self.ios["refusals"]))
        del self.ios["statement"]["proofVerified"], self.ios["statement"]["callbacks"]
        report = RUNNER["assemble"]("swift-ios-device", run, self.source, COMPILER)
        self.assertEqual((report["evidence"], report["device"]["model"]), ("device", "iPhone18,1"))
        self.assertEqual(report["measurements"]["proveLocallySeconds"], 1.235)
        phone.facts["reality"] = "simulated"
        with self.assertRaisesRegex(BASE["ConformanceError"], "evidence: .* got 'simulator'"):
            RUNNER["assemble"]("swift-ios-device", run, self.source, COMPILER)
        phone.facts["reality"] = "physical"
        phone.model = "F2LXK0ABCD"
        with self.assertRaisesRegex(RUNNER["QualificationError"], "^the report contains a literal device or account identifier$"):
            RUNNER["assemble"]("swift-ios-device", run, self.source, COMPILER)


class WholeRunTests(FakeTools):
    """Run each platform to a synthetic report. Builds, proofs and the ledger are replaced."""

    def setUp(self):
        super().setUp()
        self.source = {"files": 1, "sha256": digest("source")}
        self.intent = {"publicIntentHex": "00", "publicIntentSha256": hashlib.sha256(b"\0").hexdigest()}
        self.context.target = self.context.bundle = self.root
        self.started = []  # Phones whose build started.
        self.context.srs = self.root / "srs"
        self.context.srs.write_bytes(b"srs")
        self.context.rust_tests = self.root / "verifier"
        self.context.rust_tests.write_bytes(b"verifier")
        self.replace(BASE["compare"].__globals__, source_digest=lambda _host, _root=None: self.source)
        self.replace(BASE, source_digest=lambda _host, _root=None: self.source)
        self.replace(RUNNER["qualify"].__globals__, prepare_verifier=lambda _, phone: self.started.append(phone),
                     describe=lambda *_: device_report("android-device", self.source),
                     require_loopback_ledger=lambda: None, require_ledger_images=lambda: None)

    def replace(self, scope, **names):
        patch = mock.patch.dict(scope, names)
        patch.start()
        self.addCleanup(patch.stop)

    def report(self, host, run):
        with contextlib.redirect_stderr(io.StringIO()):
            result = run(self.context)
            self.phone = result.phone
            # The synthetic description already holds the two fields that the runner adds.
            for name in ("proofVerified", "callbacks"):
                del result.described["statement"][name]
            return RUNNER["assemble"](host, result, self.source, COMPILER)

    def android_report(self, props=PHONE, **changes):
        rows = device_report("android-device", self.source)["finalizedState"]
        pair = {role: rows[role] | {"finalizedHash": rows[role]["blockHash"]}
                for role in ("deployment", "call")}
        native = {role: row | {"intentId": digest(role), "contractStateBytes": BASE["STATE_BYTES"]}
                  for role, row in pair.items()}
        witness = dict.fromkeys(FLAGS, True) | {
            "callbacks": BASE["CALLBACKS"], "intent": self.intent, "proveLocallySeconds": 0.001}
        loss = native | {
            "callbacks": BASE["CALLBACKS"], "callSubmitDispatches": 1, "submitReplyDiscarded": True,
            "recoveredTransactionId": pair["call"]["transactionId"], "staleReplyRejected": True,
            "sameTransactionBytes": True, "privateAcknowledged": True, "sourcePrivateValueMatched": True}
        streams = {".WitnessSmoke": WITNESS.format(report=json.dumps(witness)),
                   ".DevelopmentSmoke": WITNESS.format(
                       report=RUNNER["ANDROID"]["LOSS_PASS"] + "\n" + json.dumps(loss))}
        self.install("adb", ADB, {SERIAL: android(props, stream=streams, **changes)})
        apk = self.root / "witness.apk"
        with zipfile.ZipFile(apk, "w") as archive:
            archive.writestr("lib/arm64-v8a/libnoctium_jni.so", b"native")
        self.replace(RUNNER["ANDROID"], toolchain=lambda _work: self.env,
                     environment=mock.Mock(side_effect=AssertionError("asked for an emulator")))
        self.auditor = self.root / "auditor"
        self.auditor.write_bytes(b"auditor")
        self.replace(RUNNER["AUDIT"], build=lambda *_: self.auditor)
        names = ("androidLossAar", "androidLossApk", "runtime", "witnessApk")
        self.replace(RUNNER["REPLAY"], build_android=lambda *_: (None, dict.fromkeys(names, apk)),
                     finalize=lambda _context, _name, host: host.live("endpoint"))
        return pair, self.report("android-device", RUNNER["qualify_android"])

    def test_an_android_run_produces_a_checked_report(self):
        pair, report = self.android_report()
        self.assertEqual(report["finalizedState"]["call"], pair["call"])
        self.assertEqual(report["measurements"]["nativeBytes"], 6)
        self.assertNotIn(SERIAL, json.dumps(report))

    def test_a_phone_that_reports_an_identifier_as_its_model_produces_no_report(self):
        for run in (lambda: self.android_report(PHONE | {"ro.product.model": SERIAL}),
                    lambda: self.iphone_report(TEAM)):
            with self.refused("could not be searched for it"):
                run()
            with mock.patch.dict(RUNNER["qualify"].__globals__, require_searchable=lambda *_: None):
                with self.refused("device or account identifier"):
                    run()

    def test_an_ordinary_phone_name_is_refused_before_the_build(self):
        for name in ("Phone", "iphone", "Device", "PROOF", "Transaction", "cafe", "123456"):
            with self.subTest(name=name), self.refused(
                    "could not be searched for it. Give it another name in Settings") as caught:
                self.iphone_report(name=name)
            self.assertNotIn(f" {name} ", str(caught.exception))
        self.assertEqual(self.started, [])
        for name in ("iPhone", "iPhone 17 Pro", "Ada", "Phone of Ada"):
            with self.subTest(name=name):
                self.iphone_report(name=name)

    def test_every_fixed_text_of_a_report_is_known_before_the_build(self):
        def texts(value):
            if isinstance(value, dict):
                return set(value) | texts(list(value.values()))
            if isinstance(value, list):
                return set().union(*map(texts, value))
            return {value} if type(value) is str else set()

        for host, run in (("android-device", lambda: self.android_report()[1]),
                          ("swift-ios-device", self.iphone_report)):
            # A digest is new in each run, and shorter text is never searched for.
            fixed = [text for text in texts(run()) if len(text) >= 4 and not HEX.fullmatch(text)]
            self.assertGreater(len(fixed), 50)
            for text in fixed:
                self.phone.identifiers = [text]
                with self.subTest(host=host, text=text), self.refused("could not be searched for it"):
                    RUNNER["require_searchable"](host, self.phone, "")

    def test_an_installed_app_is_refused_before_the_build(self):
        for run in (self.android_report, self.iphone_report):
            with self.refused("already on the phone"):
                run(app=True)
        self.assertEqual(self.started, [])

    def test_a_build_output_that_changes_during_the_run_is_refused(self):
        """Another build can overwrite the auditor or a library after it was recorded."""
        self.replace(RUNNER["android_live"].__globals__, require_loopback_ledger=lambda: (
            self.auditor.write_bytes(b"another worktree")))
        with self.refused("a build output changed during the run"):
            self.android_report()
        fetch = RUNNER["fetch_ios_log"]

        def overwrite(context, *args):
            for path in self.root.rglob("libnoctium_runtime.a"):
                path.write_bytes(b"another worktree")
            return fetch(context, *args)

        self.replace(RUNNER["qualify"].__globals__, fetch_ios_log=overwrite)
        with self.refused("a build output changed during the run"):
            self.iphone_report()

    def test_a_report_binds_the_program_that_describes_its_statement(self):
        """The Mac's verifier, not the phone, writes the statement, encoding and call data."""
        def describe(context, _intent):
            context.rust_tests.write_bytes(b"another worktree")
            return device_report("android-device", self.source)

        for run in (lambda: self.android_report()[1], self.iphone_report):
            self.context.rust_tests.write_bytes(b"verifier")
            self.assertEqual(run()["artifacts"]["verifier"], hashlib.sha256(b"verifier").hexdigest())
            with mock.patch.dict(RUNNER["qualify"].__globals__, describe=describe):
                with self.refused("a build output changed during the run"):
                    run()

    def test_a_missing_ledger_image_is_refused_before_the_build(self):
        def missing():
            raise RUNNER["QualificationError"]("no image")

        self.replace(RUNNER["qualify"].__globals__, require_ledger_images=missing)
        with self.refused("no image"):
            self.android_report()
        self.assertEqual(self.started, [])

    def iphone_report(self, model="iPhone18,1", **changes):
        statement = {"intent": self.intent, "callbacks": BASE["CALLBACKS"],
                     "proveLocallySeconds": 0.002} | dict.fromkeys(FLAGS, True)
        cancelled = SWIFT_LOG["device-check.err"].replace(
            "WitnessSessionTests testAuthenticatedWitnessProvesLocally",
            "WitnessHandoffTests testAuthenticatedWitnessHandoffAndProofCancellation")
        log = {"device-check.err": SWIFT_LOG["device-check.err"] + cancelled,
               "device-check.out": f"NOCTIUM_SWIFT_STATEMENT {json.dumps(statement)}\n"
                                   + SWIFT_LOG["device-check.out"].split("NOCTIUM_SWIFT")[0]}
        phone = iphone(log=log, **changes)
        phone["row"]["properties"]["hardware"]["productType"] = model
        self.install("xcrun", XCRUN, {"phones": [phone]})
        self.context.work = Path(tempfile.mkdtemp(dir=self.root))
        app = self.context.work / "derived/Build/Products/Debug-iphoneos/NoctiumDeviceCheck.app"
        tests = app / "PlugIns/NoctiumTests.xctest/NoctiumTests"
        runtime = self.root / "Noctium/CNoctium.xcframework/ios-arm64/libnoctium_runtime.a"
        for path in (tests, runtime):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"native")
        self.replace(RUNNER["SUITE"], apple_toolchain=lambda *_: {})
        # xcodebuild installs the app only when it runs the tests.
        self.replace(RUNNER["qualify"].__globals__, stage_ios_project=lambda *_: self.root)
        with mock.patch.dict(os.environ, NOCTIUM_IOS_TEAM_ID=TEAM):
            with mock.patch.object(sys, "stdin", io.StringIO()):
                return self.report("swift-ios-device", RUNNER["qualify_ios"])

    def test_an_iphone_run_produces_a_checked_report_without_submission(self):
        report = self.iphone_report()
        self.assertIsNone(report["submission"])
        self.assertEqual(report["measurements"]["appBytes"], 6)
        self.assertEqual(report["measurements"]["proveLocallySeconds"], 0.002)
        text = json.dumps(report)
        for value in (TEAM, UDID, "Ada", "org.noctium.device-check.t"):
            self.assertNotIn(value, text)


class InputTests(unittest.TestCase):
    def test_a_missing_input_directory_is_named(self):
        names = ("NOCTIUM_TYPED_WITNESS_BUNDLE", "NOCTIUM_REPLAY_PARAMETERS")
        for name in names:
            for value in ("", "relative", str(ROOT / "absent")):
                paths = dict.fromkeys(names, str(ROOT)) | {name: value}
                with self.subTest(name=name, value=value), mock.patch.dict(os.environ, paths):
                    with self.assertRaisesRegex(ValueError, f"set {name} to"):
                        RUNNER["qualify"](types.SimpleNamespace(), "android")

    def test_each_missing_parameter_file_is_named_before_a_phone_is_used(self):
        paths = {"NOCTIUM_TYPED_WITNESS_BUNDLE": str(ROOT), "NOCTIUM_REPLAY_PARAMETERS": str(ROOT)}
        expected = {"ios": {"bls_midnight_2p9"},
                    "android": {"bls_midnight_2p9", "bls_midnight_2p12", "dust/11/spend.bzkir",
                                "dust/11/spend.prover", "dust/11/spend.verifier"}}
        for platform, names in expected.items():
            with self.subTest(platform=platform), mock.patch.dict(os.environ, paths):
                with self.assertRaisesRegex(ValueError, "is missing") as caught:
                    RUNNER["qualify"](types.SimpleNamespace(), platform)
                found = dict(re.findall(r"(\S+) \(SHA-256 ([0-9a-f]{64})\) is missing", str(caught.exception)))
                self.assertEqual(found, {name: RUNNER["AUDIT"]["PARAMETERS"][name] for name in names})

    def test_a_run_takes_the_compiler_from_its_bundle(self):
        bundle = Path(self.enterContext(tempfile.TemporaryDirectory()))
        run, assemble = mock.Mock(), mock.Mock(side_effect=lambda *values: values[-1])
        self.enterContext(mock.patch.dict(os.environ, NOCTIUM_TYPED_WITNESS_BUNDLE=str(bundle)))
        self.enterContext(mock.patch.dict(
            RUNNER["AUDIT"], parameters=lambda _: (bundle, None), verified_bundle=lambda: bundle))
        self.enterContext(mock.patch.dict(
            RUNNER["qualify"].__globals__, assemble=assemble,
            HOSTS={"ios": ("swift-ios-device", run)}))
        write_bundle(bundle)
        self.assertEqual(RUNNER["qualify"](types.SimpleNamespace(), "ios"), COMPILER)
        write_bundle(bundle, "6" * 64)
        with self.assertRaisesRegex(ValueError, "the bundles name compiler 6+, but commit "):
            RUNNER["qualify"](types.SimpleNamespace(), "ios")
        run.assert_called_once()

    def test_a_run_builds_in_a_target_that_no_other_worktree_uses(self):
        def stop(context, _platform):
            self.assertEqual(os.environ["CARGO_TARGET_DIR"], str(context.target))
            self.assertTrue(context.target.is_dir())
            self.assertTrue(context.target.is_relative_to(context.work.resolve()))
            raise RuntimeError("checked")

        with mock.patch.dict(RUNNER["main"].__globals__, qualify=stop, prepare_environment=lambda: None), \
                mock.patch.dict(os.environ, CARGO_TARGET_DIR="/shared"), \
                mock.patch.object(sys, "argv", ["qualify-device.py", "android"]):
            with self.assertRaisesRegex(RuntimeError, "checked"):
                RUNNER["main"]()


class SourceTests(unittest.TestCase):
    def test_both_mobile_tests_time_only_the_proof_call(self):
        """A wider window still fits inside its case, so no bound on the value can refuse it."""
        clocks = {
            "sdk/android/tests/WitnessSmoke.kt": (
                "val started = System.nanoTime()", "val reply = native.proveLocally()",
                "proveLocallySeconds = (System.nanoTime() - started) / 1e9"),
            "sdk/swift/Tests/NoctiumTests/WitnessSessionTests.swift": (
                "let started = DispatchTime.now().uptimeNanoseconds", "let reply = try proof.proveLocally()",
                "let proveLocallySeconds = Double(DispatchTime.now().uptimeNanoseconds - started) / 1e9")}
        for name, lines in clocks.items():
            with self.subTest(source=name):
                source = "\n".join(line.strip() for line in (ROOT / name).read_text().splitlines())
                self.assertEqual(source.count("\n".join(lines) + "\n"), 1)

    def test_device_sources_exist_and_leave_the_host_digests_alone(self):
        original = runpy.run_path(str(ROOT / "scripts/proofs/sdk_host_conformance.py"))
        for host in original["HOSTS"]:
            self.assertEqual(BASE["source_digest"](host), original["source_digest"](host))
        for host in DEVICE["KIND"]:
            self.assertGreater(BASE["source_digest"](host)["files"], 0)
            self.assertNotIn(host, BASE["HOSTS"])

    def test_a_device_report_binds_every_file_that_its_run_uses(self):
        """Follow plain imports, late load() calls and the files that Rust sources compile in."""
        sources = HOST_TESTS["SOURCES"]
        starts = {"scripts/proofs/qualify-device.sh", "scripts/proofs/qualify-device.py"}
        for host in DEVICE["KIND"]:
            with self.subTest(host=host):
                used = sources["follow"](starts | sources["host_programs"](BASE, host))
                self.assertIn("scripts/proofs/replay-sdk-hosts.py", used)
                missing = sources["unbound"](BASE, host, used)
                self.assertEqual(missing, sources["NOT_USED"][host])


if __name__ == "__main__":
    unittest.main()
