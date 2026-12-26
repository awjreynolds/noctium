"""Check redacted replay failures without launching an SDK, emulator or ledger."""

from contextlib import contextmanager, redirect_stderr, redirect_stdout
from importlib import import_module
from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import traceback
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/proofs"))
REPLAY = import_module("replay-private-claim-receipts")


class ReplayDiagnosticsTest(unittest.TestCase):
    def setUp(self):
        experiments = ROOT / "build/experiments"
        experiments.mkdir(parents=True, exist_ok=True)
        scratch = tempfile.TemporaryDirectory(prefix="private-claim-diagnostics-test.", dir=experiments)
        self.addCleanup(scratch.cleanup)
        self.work = Path(scratch.name)
        self.fixture = self.work / "fixture"
        self.fixture.mkdir()
        self.start = {"height": "0", "blockHash": REPLAY.handoff.K7["GENESIS"]}

    def check_stage(self, expected, operation):
        stdout, stderr = StringIO(), StringIO()
        with redirect_stdout(stdout), redirect_stderr(stderr), self.assertRaises(SystemExit) as stopped:
            operation()
        error = stopped.exception
        self.assertEqual(str(error), "PrivateClaim K9 replay failed during " + expected)
        self.assertEqual(stdout.getvalue() + stderr.getvalue(), "")
        self.assertNotIn("private diagnostic", "".join(traceback.format_exception(error)))

    def test_failed_head_capture_has_its_own_stage(self):
        auditor = self.work / "auditor"
        auditor.write_bytes(b"fixture auditor")
        auditor.chmod(0o700)
        args = SimpleNamespace(raw=self.fixture, funding_cache=self.fixture, host=["swift"], execute=True,
                               auditor=auditor, auditor_sha256=REPLAY.handoff.file_pin(auditor))

        @contextmanager
        def ledger(prefix, *, separate_relay_bridge):
            yield REPLAY.handoff.K7["ENDPOINT"]

        @contextmanager
        def socket():
            yield SimpleNamespace(bind=lambda address: None)

        def head(endpoint):
            raise RuntimeError("private diagnostic in head response")

        with (
            patch.object(REPLAY.handoff, "retained_fixture", return_value=self.fixture),
            patch.dict(REPLAY.handoff.K9, bundle_compiler=lambda _fixture, _record: "a" * 64),
            patch.object(REPLAY.handoff, "stage", return_value=self.fixture),
            patch.object(REPLAY, "swift_runner", return_value=(lambda start: self.fail("unexpected launch"), {})),
            patch.object(REPLAY.socket, "socket", side_effect=socket),
            patch.object(REPLAY.CHAIN, "disposable_node", ledger),
            patch.dict(REPLAY.handoff.K7, capture_start=head),
        ):
            self.check_stage("swift finalized head capture", lambda: REPLAY.replay(args, self.work))

    def test_swift_start_execution_and_parse_failures_have_fixed_stages(self):
        suite = self.work / "Test.xctest"
        binary = suite / "Contents/MacOS/Test"
        binary.parent.mkdir(parents=True)
        binary.write_bytes(b"fixture XCTest executable")
        with patch.dict(REPLAY.SWIFT, build=lambda root, *, lost_submit: {"swiftTests": binary}):
            run, _ = REPLAY.swift_runner(self.work, self.fixture)
        payload = b"private diagnostic in child output"
        failures = (
            ("swift SDK process start", OSError("private diagnostic in executable path")),
            ("swift SDK execution", subprocess.TimeoutExpired(["private diagnostic"], 1, output=payload)),
            ("swift SDK execution", subprocess.CompletedProcess([], 1, stdout=payload)),
            ("swift SDK receipt parsing", subprocess.CompletedProcess([], 0, stdout=payload)),
        )
        for stage, result in failures:
            with self.subTest(stage=stage), patch.object(REPLAY.subprocess, "run", side_effect=[result]):
                self.check_stage(stage, lambda: run(self.start))

    def prepare_mock_android(self, *, drop_call_submit=False):
        android = REPLAY.ANDROID
        jni = REPLAY.ANDROID_PROOF["AAR"]["JNI"]
        apk_jni = REPLAY.ANDROID_PROOF["LIB"]
        env = {"ANDROID_SDK_ROOT": str(self.work), "ADB": "/adb", "ANDROID_EMULATOR": "/emulator"}
        work = self.work / ("recovery" if drop_call_submit else "normal")
        work.mkdir()
        build_calls = []

        def build_or_inspect(args, env, timeout):
            if args[0] == "bash":
                if Path(args[1]).name == "package.sh":
                    build_calls.append(args[3])
                    with zipfile.ZipFile(args[3], "x") as archive:
                        archive.writestr(jni, b"fixture library")
                else:
                    with zipfile.ZipFile(args[3]) as aar, zipfile.ZipFile(args[5], "x") as apk:
                        apk.writestr(apk_jni, aar.read(jni))
                        apk.writestr("AndroidManifest.xml", b"fixture manifest")
                        apk.writestr("classes.dex", b"fixture classes")
                return ""
            if "permissions" in args:
                return f"package: {android['PACKAGE']}\nuses-permission: name='android.permission.INTERNET'"
            if "xmltree" in args:
                return 'E: instrumentation A: android:name=".DevelopmentSmoke"'
            return ""

        def link_submit_loss(root, child):
            with zipfile.ZipFile(root / "base.aar") as aar, zipfile.ZipFile(root / "submit-loss.aar", "x") as loss:
                loss.writestr(jni, aar.read(jni) + REPLAY.ANDROID_K7["LOSS_SYMBOL"])

        with (
            patch.dict(android, command=build_or_inspect, private_environment=lambda work, child: child),
            patch.dict(android["funded_aar"].__globals__, command=build_or_inspect),
            patch.dict(REPLAY.ANDROID_K7, environment=lambda work: env, link_submit_loss=link_submit_loss),
            patch.dict(REPLAY.ANDROID_PROOF["AAR"], check_archive=lambda aar, localnet: None),
            patch.object(REPLAY, "inspect_assets"),
            patch.object(REPLAY, "android_assets", return_value={}),
        ):
            run, pins = REPLAY.android_runner(work, self.fixture, drop_call_submit=drop_call_submit)

        aar = work / ("submit-loss.aar" if drop_call_submit else "development.aar")
        apk = work / "development.apk"
        self.assertEqual(build_calls, [work / ("base.aar" if drop_call_submit else "development.aar")])
        self.assertEqual(pins, {"androidAar": REPLAY.handoff.file_pin(aar), "androidApk": REPLAY.handoff.file_pin(apk)})
        return run, env

    @contextmanager
    def mock_android_processes(self, env, command):
        @contextmanager
        def socket():
            yield SimpleNamespace(bind=lambda address: None)

        @contextmanager
        def process(arguments, child):
            if arguments[0] == env["ADB"]:
                self.assertEqual(arguments[1:4], ["-L", f"tcp:localhost:{REPLAY.ANDROID['ADB_PORT']}", "--one-device"])
            yield SimpleNamespace(poll=lambda: None)

        with (
            patch.object(REPLAY.socket, "socket", side_effect=socket),
            patch.object(REPLAY, "owned_process", process),
            patch.object(REPLAY, "wait_for_adb_port"),
            patch.dict(REPLAY.ANDROID, command=command),
        ):
            yield

    def test_android_start_execution_and_parse_failures_have_fixed_stages(self):
        run, env = self.prepare_mock_android()

        def instrument(adb, env, apk, avd, serial, package, *, drop_call_submit):
            self.assertIs(drop_call_submit, False)
            return adb("shell", "am", "instrument")

        def command(args, child, timeout):
            if args[-1] == "devices":
                return "List of devices attached"
            return "private diagnostic in Android instrumentation\nINSTRUMENTATION_CODE: 0"

        with self.mock_android_processes(env, command), patch.object(REPLAY, "instrument", instrument):
            self.check_stage("android SDK execution", lambda: run(self.start))
        with patch.object(REPLAY, "run_isolated_android", side_effect=OSError("private diagnostic at startup")):
            self.check_stage("android SDK process start", lambda: run(self.start))
        with patch.object(REPLAY, "run_isolated_android", return_value="private diagnostic in receipt"):
            self.check_stage("android SDK receipt parsing", lambda: run(self.start))

    def test_android_replay_selects_the_requested_loss_package_and_instrumentation(self):
        android = REPLAY.ANDROID
        output = "INSTRUMENTATION_CODE: -1"
        for drop_call_submit in (False, True):
            with self.subTest(drop_call_submit=drop_call_submit):
                run, env = self.prepare_mock_android(drop_call_submit=drop_call_submit)
                commands = []

                def command(args, child, timeout):
                    commands.append(args)
                    if "instrument" in args:
                        return output
                    if "install" in args or "uninstall" in args:
                        return "Success"
                    return {
                        "devices": "List of devices attached",
                        "sys.boot_completed": "1",
                        "ro.boot.qemu.avd_name": android["AVD"],
                    }.get(args[-1], "")

                result = object()
                with self.mock_android_processes(env, command), patch.object(
                    REPLAY.handoff, "receipts", return_value=result,
                ) as parse:
                    self.assertIs(run(self.start), result)
                extra = ["-e", "noctiumLostSubmit", "1"] if drop_call_submit else []
                self.assertEqual([args for args in commands if "instrument" in args], [
                    [env["ADB"], "-P", str(android["ADB_PORT"]), "-s", android["SERIAL"],
                     "shell", "am", "instrument", "-w", "-r", *extra, REPLAY.handoff.ANDROID_SELECTOR],
                ])
                parse.assert_called_once_with("android", output.encode(), 0, self.start,
                                              drop_call_submit=drop_call_submit)

if __name__ == "__main__":
    unittest.main()
