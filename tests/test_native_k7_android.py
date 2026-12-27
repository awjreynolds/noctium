"""Android K7 runner controls. No Android SDK, device or ledger required."""
import hashlib
import importlib.util
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("android", ROOT / "scripts/proofs/native_k7_android.py")
ANDROID = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ANDROID)
ARCHIVE = runpy.run_path(str(ANDROID.SDK / "tests/test_check_android_aar.py"))
ENDPOINT = ANDROID.FINALITY["ENDPOINT"]
SYNTHETIC = runpy.run_path(str(ROOT / "tests/synthetic_scalar_runs.py"))
STATE_BYTES = ANDROID.FINALITY["STATE_BYTES"]
ENV = {"ADB": "adb", "ANDROID_EMULATOR": "emulator"}


def pair():
    return SYNTHETIC["raw_pair"]("android")


def stream(report):
    report = dict({"callbacks": ["cache", "cache", "lookup", "cache", "lookup"],
                   "staleReplyRejected": True, "sameTransactionBytes": True, "privateAcknowledged": True,
                   "sourcePrivateValueMatched": True, "recoveredTransactionId": report["call"]["transactionId"]},
                  **report)
    return ("INSTRUMENTATION_RESULT: stream=Noctium Android witness passed\r\n" +
            ANDROID.PASS + "\r\n" + json.dumps(report) + "\r\n\r\nINSTRUMENTATION_CODE: -1")


def lost_pair():
    return dict(pair(), submitReplyDiscarded=True, callSubmitDispatches=1)


def lost_stream(report):
    return stream(report).replace(ANDROID.PASS, ANDROID.LOSS_PASS)


class AndroidK7(unittest.TestCase):
    def test_lost_submit_requires_exclusive_marker_and_one_dispatch(self):
        report = lost_pair()
        self.assertEqual(ANDROID.instrumentation(lost_stream(report), lost_submit=True), report)
        with self.assertRaisesRegex(ValueError, "Android K7 instrumentation failed"):
            ANDROID.instrumentation(lost_stream(report))
        for output, text in (
            (stream(pair()), "Android K7 instrumentation failed"),
            (stream(report), "Android K7 instrumentation failed"),
            (lost_stream(pair()), "Android K7 host controls"),
            (lost_stream(dict(report, extra=True)), "Android K7 host controls"),
        ):
            with self.assertRaisesRegex(ValueError, text):
                ANDROID.instrumentation(output, lost_submit=True)
        for field, value, text in (
            ("submitReplyDiscarded", 1, "Android K7 submit loss controls"),
            ("submitReplyDiscarded", False, "Android K7 submit loss controls"),
            ("callSubmitDispatches", 0, "Android K7 submit loss controls"),
            ("callSubmitDispatches", 2, "Android K7 submit loss controls"),
            ("callSubmitDispatches", True, "Android K7 submit loss controls"),
            ("callSubmitDispatches", 1.0, "Android K7 submit loss controls"),
            ("recoveredTransactionId", "0" * 64, "Android K7 crossed recovery"),
            ("privateAcknowledged", False, "Android K7 host controls"),
        ):
            with self.subTest(field=field, value=value), self.assertRaisesRegex(ValueError, text):
                ANDROID.instrumentation(lost_stream({**report, field: value}), lost_submit=True)

    def test_the_offline_report_needs_the_whole_success_stream(self):
        first, last = "INSTRUMENTATION_RESULT: stream=Noctium Android witness passed", "INSTRUMENTATION_CODE: -1"
        report = '{"callbacks": 5}'
        good = [first, report, "", last]
        self.assertEqual(ANDROID.witness_report("\r\n".join(good)), {"callbacks": 5})
        for name, bad in {
            "no code": [first, report], "another code": [first, report, "INSTRUMENTATION_CODE: 0"],
            "another line for the code": [first, report, "private-sentinel"],
            "no pass": [report, last], "another first line": ["private-sentinel", report, last],
            "one line more": [first, report, "private-sentinel", last],
        }.items():
            with self.subTest(name), self.assertRaises(ValueError) as caught:
                ANDROID.witness_report("\n".join(bad))
            self.assertEqual(str(caught.exception), "Android K7 instrumentation failed")

    def test_success_only_no_unexpected_diagnostics(self):
        output = stream(pair())
        self.assertEqual(ANDROID.instrumentation(output), pair())
        for bad, text in (
            (output + "\nINSTRUMENTATION_CODE: -1", "Android K7 instrumentation failed"),
            (output.replace("-1", "0"), "Android K7 instrumentation failed"),
            (output.replace(ANDROID.PASS, "pass"), "Android K7 instrumentation failed"),
            (output + "\nprivate-sentinel", "Android K7 instrumentation failed"),
            (
                output.replace('"deployment":', '"deployment":null,"deployment":'),
                "duplicate JSON key",
            ),
            (stream(dict(pair(), privateJournal="private-sentinel")), "Android K7 host controls"),
        ):
            with self.assertRaisesRegex(ValueError, text) as err:
                ANDROID.instrumentation(bad)
            self.assertNotIn("private-sentinel", str(err.exception))
        for field, value, text in (
            ("staleReplyRejected", False, "Android K7 host controls"),
            ("sameTransactionBytes", 1, "Android K7 host controls"),
            ("privateAcknowledged", "true", "Android K7 host controls"),
            ("sourcePrivateValueMatched", None, "Android K7 host controls"),
            ("callbacks", ["cache"], "Android K7 host controls"),
            ("recoveredTransactionId", "0" * 64, "Android K7 crossed recovery"),
        ):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, text):
                ANDROID.instrumentation(stream({**pair(), field: value}))
        for field, value, text in (
            ("intentId", pair()["deployment"]["intentId"], "Android K7 duplicate intent"),
            ("contractStateBytes", float(STATE_BYTES), "Android K7 receipt fields"),
            ("contractStateBytes", STATE_BYTES - 1, "Android K7 receipt fields"),
            ("event", "Deploy", "invalid ScalarWitness finality evidence: receipt event$"),
            ("contractStateSha256", "0" * 64, "invalid ScalarWitness finality evidence: state digest$"),
            ("private", "private-sentinel", "Android K7 receipt fields"),
        ):
            report = pair()
            report["call"][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, text):
                ANDROID.instrumentation(stream(report))

    def test_closed_apk_and_development_jni(self):
        with tempfile.TemporaryDirectory() as directory:
            aar = Path(directory) / "development.aar"
            apk = Path(directory) / "development.apk"
            aar.write_bytes(ARCHIVE["archive_bytes"](ARCHIVE["aar_members"](True)))
            expected = {"localnet/localnet.json": b"loopback"}
            entries = {ANDROID.PROOF["LIB"]: ARCHIVE["elf"](), "AndroidManifest.xml": b"manifest",
                       "classes.dex": b"dex", "assets/plan.json": ANDROID.PLAN.read_bytes(),
                       "assets/proof/localnet/localnet.json": b"loopback"}

            def check(patch_entries):
                apk.write_bytes(ARCHIVE["archive_bytes"](entries | patch_entries))
                ANDROID.check_packages(aar, apk, expected, {"ANDROID_SDK_ROOT": directory})

            with patch.object(ANDROID, "command") as command, patch.dict(ANDROID.PROOF, check_bundle=Mock()):
                check({})
                self.assertEqual(command.call_args.args[0][1:], ["verify", apk])
                for key, text in (
                    ("assets/proof/synthetic-claim.json", "Android K7 APK assets"),
                    ("assets/extra", "Android K7 APK assets"),
                    ("assets/proof/localnet/localnet.json", "Android K7 APK assets"),
                    ("assets/plan.json", "Android K7 APK assets"),
                    ("lib/x86/lib.so", "Android K7 wrong JNI package"),
                    (ANDROID.PROOF["LIB"], "Android K7 wrong JNI package"),
                ):
                    with self.subTest(key=key), self.assertRaisesRegex(ValueError, text):
                        check({key: b"unexpected"})
                aar.write_bytes(ARCHIVE["archive_bytes"](ARCHIVE["aar_members"](False)))
                with self.assertRaisesRegex(ValueError, "invalid Android development archive"):
                    check({})

    def test_loss_hook_only_in_matching_test_aar_and_apk(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(ANDROID, "command"), \
                patch.dict(ANDROID.PROOF, check_bundle=Mock()):
            aar, apk = ANDROID.package_files(Path(directory), True).values()
            for loss in (False, True):
                jni = ARCHIVE["elf"]() + (ANDROID.LOSS_SYMBOL if loss else b"")
                aar.write_bytes(ARCHIVE["archive_bytes"](ARCHIVE["aar_members"](True) | {ANDROID.AAR["JNI"]: jni}))
                apk.write_bytes(ARCHIVE["archive_bytes"]({
                    ANDROID.PROOF["LIB"]: jni, "AndroidManifest.xml": b"manifest", "classes.dex": b"dex",
                    "assets/plan.json": ANDROID.PLAN.read_bytes()}))
                env = {"ANDROID_SDK_ROOT": directory}
                ANDROID.check_packages(aar, apk, {}, env, lost_submit=loss)
                with self.assertRaisesRegex(ValueError, "Android K7 wrong JNI package"):
                    ANDROID.check_packages(aar, apk, {}, env, lost_submit=not loss)

    def test_preflight_no_emulator_and_stale_apk_refused_before_boot(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(ANDROID, "toolchain", return_value=ENV), \
                patch.object(ANDROID, "environment", side_effect=ValueError("no emulator")) as emulator, \
                patch.object(ANDROID, "check_packages"), patch.object(ANDROID, "assets", return_value={}), \
                patch.object(ANDROID, "run_emulator") as run:
            root = Path(directory)
            for suffix in ("apk", "aar"):
                (root / ("development." + suffix)).write_bytes(suffix.encode())
            pins = {"android" + suffix.title(): hashlib.sha256(suffix.encode()).hexdigest()
                    for suffix in ("apk", "aar")}
            with self.assertRaisesRegex(ValueError, "Android K7 changed package"):
                ANDROID.verified_runner(root, None, None, dict(pins, androidApk="0" * 64))
            invoke, files = ANDROID.verified_runner(root, None, None, pins)
            self.assertEqual(files.keys(), pins.keys())
            with self.assertRaisesRegex(ValueError, "no emulator"):
                invoke(ENDPOINT)
            emulator.side_effect, emulator.return_value = None, ENV
            files["androidApk"].write_bytes(b"mutated")
            with self.assertRaisesRegex(ValueError, "changed package"):
                invoke(ENDPOINT)
            run.assert_not_called()

    def test_only_an_emulator_run_needs_the_emulator_and_its_device(self):
        with tempfile.TemporaryDirectory() as directory, \
                patch.dict("os.environ", NOCTIUM_CHECKOUT=directory, CARGO_TARGET_DIR="/shared"):
            work, tools = Path(directory) / "work", Path(directory) / "build/toolchains"
            sdk = tools / "android-sdk"

            def tool(path):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch(0o755)

            for path in ("platform-tools/adb", "build-tools/35.0.0/apksigner"):
                tool(sdk / path)
            tool(tools / "android-kotlin-1.9.24/kotlinc/bin/kotlinc")
            with self.assertRaisesRegex(ValueError, "missing local tool"):
                ANDROID.toolchain(work)
            tool(tools / "android-jdk21/jdk-21.0.13.1+2/Contents/Home/bin/keytool")
            self.assertEqual(ANDROID.toolchain(work)["CARGO_TARGET_DIR"], str(work / "cargo"))
            with self.assertRaisesRegex(ValueError, "missing local tool"):
                ANDROID.environment(work)
            tool(sdk / "emulator/emulator")
            with self.assertRaisesRegex(FileNotFoundError, f"{ANDROID.AVD}.ini"):
                ANDROID.environment(work)
            config = sdk / f"avd/{ANDROID.AVD}.avd/config.ini"
            config.parent.mkdir(parents=True)
            (sdk / f"avd/{ANDROID.AVD}.ini").write_text(f"path={config.parent}\n")
            config.write_text("abi.type=x86_64\n")
            with self.assertRaisesRegex(ValueError, "unexpected AVD"):
                ANDROID.environment(work)
            config.write_text("abi.type=arm64-v8a\nimage.sysdir.1=system-images/android-35/default/arm64-v8a/\n")
            self.assertEqual(ANDROID.environment(work), ANDROID.toolchain(work))

    def test_refuse_wrong_endpoint_or_preexisting_serial_before_start(self):
        with patch.object(ANDROID, "command") as command, patch.object(subprocess, "Popen") as launch:
            with self.assertRaisesRegex(ValueError, "Android K7 wrong endpoint"):
                ANDROID.run_emulator(ENV, "apk", "http://127.0.0.1:29944")
            command.assert_not_called()
            for state in ("device", "offline", "unauthorized"):
                command.return_value = "List of devices attached\nemulator-5554\t" + state
                with self.assertRaisesRegex(ValueError, "Android K7 occupied emulator"):
                    ANDROID.run_emulator(ENV, "apk", ENDPOINT)
            launch.assert_not_called()

    def test_device_order_cleanup_and_failure_paths(self):
        causes = {"avd": "Android K7 wrong AVD", "identity": "check-smoke-emulator",
                  "existing": "Android K7 existing package", "reverse": "--no-rebind",
                  "install": "'install'", "instrument": "'instrument'"}
        for failure in (None, *causes, "loss"):
            actions = []
            lost_submit = failure == "loss"
            options = ("-e", "noctiumLostSubmit", "1") if lost_submit else ()

            def command(args, env, timeout):
                self.assertEqual(env, ENV)
                self.assertGreater(timeout, 0)
                if args == ["adb", "devices"]:
                    return "List of devices attached\nphysical-serial\tdevice"
                if args[0] == "bash":
                    self.assertEqual(args[1:], [ANDROID.SDK / "tests/check-smoke-emulator.sh", ANDROID.SERIAL])
                    action = "identity"
                else:
                    self.assertEqual(args[:3], ["adb", "-s", ANDROID.SERIAL])
                    action = {
                        ("shell", "getprop", "sys.boot_completed"): "boot",
                        ("shell", "getprop", "ro.boot.qemu.avd_name"): "avd",
                        ("shell", "pm", "list", "packages", ANDROID.PACKAGE): "existing",
                        ("reverse", "--no-rebind", "tcp:39944", "tcp:39944"): "reverse",
                        ("install", "apk"): "install",
                        ("shell", "am", "instrument", "-w", "-r", *options, ANDROID.PACKAGE + "/.DevelopmentSmoke"):
                            "instrument",
                        ("uninstall", ANDROID.PACKAGE): "uninstall",
                        ("reverse", "--remove", "tcp:39944"): "remove",
                    }[tuple(args[3:])]
                actions.append(action)
                if action == failure:
                    if action in ("avd", "existing"):
                        return "unexpected"
                    raise subprocess.CalledProcessError(1, args)
                marker = lost_stream(lost_pair()) if lost_submit else stream(pair())
                return {"boot": "1", "avd": ANDROID.AVD, "existing": "", "instrument": marker,
                        "install": "Success", "uninstall": "Success"}.get(action, "")

            with self.subTest(failure=failure), patch.object(ANDROID, "command", command), \
                    patch.object(subprocess, "Popen") as launch:
                child = launch.return_value
                child.poll.return_value = None
                if failure is None or lost_submit:
                    self.assertEqual(ANDROID.run_emulator(ENV, "apk", ENDPOINT, lost_submit=lost_submit),
                                     lost_pair() if lost_submit else pair())
                else:
                    with self.assertRaisesRegex(
                        (ValueError, subprocess.CalledProcessError), causes[failure]
                    ):
                        ANDROID.run_emulator(ENV, "apk", ENDPOINT)
                self.assertIn("-read-only", launch.call_args.args[0])
                self.assertIn("-no-snapshot", launch.call_args.args[0])
                child.terminate.assert_called_once()
                child.wait.assert_called_once()
                expected = ["boot", "avd", "identity", "existing", "reverse", "install", "instrument"]
                if failure and not lost_submit:
                    expected = expected[:expected.index(failure) + 1]
                if "instrument" in expected:
                    expected.append("uninstall")
                if "install" in expected:
                    expected.append("remove")
                self.assertEqual(actions, expected)


if __name__ == "__main__":
    unittest.main()
