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
        with patch.dict(REPLAY.SWIFT, build=lambda root: {"swiftTests": binary}):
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

    def test_android_start_execution_and_parse_failures_have_fixed_stages(self):
        android = REPLAY.ANDROID
        jni = REPLAY.ANDROID_PROOF["AAR"]["JNI"]
        apk_jni = REPLAY.ANDROID_PROOF["LIB"]
        env = {"ANDROID_SDK_ROOT": str(self.work), "ADB": "/adb", "ANDROID_EMULATOR": "/emulator"}

        def build_or_inspect(args, env, timeout):
            if args[0] == "bash":
                is_aar = Path(args[1]).name == "package.sh"
                with zipfile.ZipFile(args[3] if is_aar else args[5], "w") as archive:
                    archive.writestr(jni if is_aar else apk_jni, b"fixture library")
                    archive.writestr("AndroidManifest.xml", b"fixture manifest")
                    archive.writestr("classes.dex", b"fixture classes")
                return ""
            if "permissions" in args:
                return f"package: {android['PACKAGE']}\nuses-permission: name='android.permission.INTERNET'"
            if "xmltree" in args:
                return 'E: instrumentation A: android:name=".DevelopmentSmoke"'
            return ""

        with (
            patch.dict(android, command=build_or_inspect, private_environment=lambda work, child: child),
            patch.dict(REPLAY.ANDROID_K7, environment=lambda work: env),
            patch.dict(REPLAY.ANDROID_PROOF["AAR"], check_archive=lambda aar, localnet: None),
            patch.object(REPLAY, "inspect_assets"),
            patch.object(REPLAY, "android_assets", return_value={}),
        ):
            run, _ = REPLAY.android_runner(self.work, self.fixture)

        @contextmanager
        def socket():
            yield SimpleNamespace(bind=lambda address: None)

        @contextmanager
        def process(arguments, child):
            if arguments[0] == env["ADB"]:
                self.assertEqual(arguments[1:4], ["-L", f"tcp:localhost:{android['ADB_PORT']}", "--one-device"])
            yield SimpleNamespace(poll=lambda: None)

        def instrument(adb, env, apk, avd, serial, package):
            return adb("shell", "am", "instrument")

        def command(args, child, timeout):
            if args[-1] == "devices":
                return "List of devices attached"
            return "private diagnostic in Android instrumentation\nINSTRUMENTATION_CODE: 0"

        with (
            patch.object(REPLAY.socket, "socket", side_effect=socket),
            patch.object(REPLAY, "owned_process", process),
            patch.object(REPLAY, "wait_for_adb_port"),
            patch.object(REPLAY, "instrument", instrument),
            patch.dict(android, command=command),
        ):
            self.check_stage("android SDK execution", lambda: run(self.start))
        with patch.object(REPLAY, "run_isolated_android", side_effect=OSError("private diagnostic at startup")):
            self.check_stage("android SDK process start", lambda: run(self.start))
        with patch.object(REPLAY, "run_isolated_android", return_value="private diagnostic in receipt"):
            self.check_stage("android SDK receipt parsing", lambda: run(self.start))


if __name__ == "__main__":
    unittest.main()
