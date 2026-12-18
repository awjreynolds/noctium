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
ENV = {"ADB": "adb", "ANDROID_EMULATOR": "emulator"}


def pair():
    # Exercise the parser with a public archived pair. Freshness belongs to
    # the independent verifier while its own disposable node stays alive.
    record = json.loads((ROOT / "docs/development/android-localnet-receipt.json").read_bytes())
    return {k: record[k] for k in ("deployment", "call")}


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
        with self.assertRaises(ValueError):
            ANDROID.instrumentation(lost_stream(report))
        for output in (stream(pair()), stream(report), lost_stream(pair()),
                       lost_stream(dict(report, extra=True))):
            with self.assertRaises(ValueError):
                ANDROID.instrumentation(output, lost_submit=True)
        for field, value in (("submitReplyDiscarded", 1), ("submitReplyDiscarded", False),
                             ("callSubmitDispatches", 0), ("callSubmitDispatches", 2),
                             ("callSubmitDispatches", True), ("callSubmitDispatches", 1.0),
                             ("recoveredTransactionId", "0" * 64), ("privateAcknowledged", False)):
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                ANDROID.instrumentation(lost_stream({**report, field: value}), lost_submit=True)

    def test_success_only_no_unexpected_diagnostics(self):
        output = stream(pair())
        self.assertEqual(ANDROID.instrumentation(output), pair())
        for bad in (output + "\nINSTRUMENTATION_CODE: -1", output.replace("-1", "0"),
                    output.replace(ANDROID.PASS, "pass"), output + "\nprivate-sentinel",
                    output.replace('"deployment":', '"deployment":null,"deployment":'),
                    stream(dict(pair(), privateJournal="private-sentinel"))):
            with self.assertRaises(ValueError) as err:
                ANDROID.instrumentation(bad)
            self.assertNotIn("private-sentinel", str(err.exception))
        for field, value in (("staleReplyRejected", False), ("sameTransactionBytes", 1),
                             ("privateAcknowledged", "true"), ("sourcePrivateValueMatched", None),
                             ("callbacks", ["cache"]), ("recoveredTransactionId", "0" * 64)):
            with self.subTest(field=field), self.assertRaises(ValueError):
                ANDROID.instrumentation(stream({**pair(), field: value}))
        for field, value in (("intentId", pair()["deployment"]["intentId"]),
                             ("contractStateBytes", 1482.0), ("event", "Deploy"),
                             ("contractStateSha256", "0" * 64), ("private", "private-sentinel")):
            report = pair()
            report["call"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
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
                for key in ("assets/proof/synthetic-claim.json", "assets/extra",
                            "assets/proof/localnet/localnet.json", "assets/plan.json",
                            "lib/x86/lib.so", ANDROID.PROOF["LIB"]):
                    with self.subTest(key=key), self.assertRaises(ValueError):
                        check({key: b"unexpected"})
                aar.write_bytes(ARCHIVE["archive_bytes"](ARCHIVE["aar_members"](False)))
                with self.assertRaises(ValueError):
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
                with self.assertRaises(ValueError):
                    ANDROID.check_packages(aar, apk, {}, env, lost_submit=not loss)

    def test_preflight_no_emulator_and_stale_apk_refused_before_boot(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(ANDROID, "environment", return_value=ENV), \
                patch.object(ANDROID, "check_packages"), patch.object(ANDROID, "assets", return_value={}), \
                patch.object(ANDROID, "run_emulator") as run:
            root = Path(directory)
            for suffix in ("apk", "aar"):
                (root / ("development." + suffix)).write_bytes(suffix.encode())
            pins = {"android" + suffix.title(): hashlib.sha256(suffix.encode()).hexdigest()
                    for suffix in ("apk", "aar")}
            with self.assertRaises(ValueError):
                ANDROID.verified_runner(root, None, None, dict(pins, androidApk="0" * 64))
            invoke, files = ANDROID.verified_runner(root, None, None, pins)
            self.assertEqual(files.keys(), pins.keys())
            files["androidApk"].write_bytes(b"mutated")
            with self.assertRaises(ValueError):
                invoke(ENDPOINT)
            run.assert_not_called()

    def test_refuse_wrong_endpoint_or_preexisting_serial_before_start(self):
        with patch.object(ANDROID, "command") as command, patch.object(subprocess, "Popen") as launch:
            with self.assertRaises(ValueError):
                ANDROID.run_emulator(ENV, "apk", "http://127.0.0.1:19944")
            command.assert_not_called()
            for state in ("device", "offline", "unauthorized"):
                command.return_value = "List of devices attached\nemulator-5554\t" + state
                with self.assertRaises(ValueError):
                    ANDROID.run_emulator(ENV, "apk", ENDPOINT)
            launch.assert_not_called()

    def test_device_order_cleanup_and_failure_paths(self):
        for failure in (None, "avd", "identity", "existing", "reverse", "install", "instrument", "loss"):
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
                    with self.assertRaises((ValueError, subprocess.CalledProcessError)):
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
