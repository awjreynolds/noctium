"""Exercise the producer-to-reader boundary with synthetic K9 receipts."""

from contextlib import contextmanager, redirect_stderr, redirect_stdout
from hashlib import sha256
from importlib import import_module
from io import StringIO
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/test_private_claim_receipt_report.py"))
READER = FIXTURE["READER"]
sys.path.insert(0, str(ROOT / "scripts/proofs"))
try:
    REPLAY = import_module("replay-private-claim-receipts")
finally:
    sys.path.pop(0)


class RetainedReceiptTest(unittest.TestCase):
    def setUp(self):
        self.addCleanup(os.umask, os.umask(0o077))
        (ROOT / "build/experiments").mkdir(parents=True, exist_ok=True)
        scratch = tempfile.TemporaryDirectory(prefix="synthetic-k9-retention.", dir=ROOT / "build/experiments")
        self.addCleanup(scratch.cleanup)
        self.work = Path(scratch.name)
        self.auditor = self.work / "synthetic-auditor"
        self.auditor.write_bytes(b"synthetic auditor")
        self.auditor.chmod(0o700)
        self.auditor_pin = sha256(self.auditor.read_bytes()).hexdigest()
        self.binary_pins = FIXTURE["BINARIES"] | FIXTURE["NATIVE_BINARIES"]
        self.hosts = {host: FIXTURE["host_record"](host) for host in ("swift", "android")}

    def emit(self, *hosts, drop_call_submit=False, verified_public_suffix=False):
        selecting = [part for host in hosts for part in ("--host", host)]
        args = ["replay-private-claim-receipts.py", "--raw", str(self.work),
                "--execute", "--auditor", str(self.auditor), "--auditor-sha256", self.auditor_pin, *selecting]
        if "rust" in hosts:
            binary = self.work / "rust-input"
            binary.write_bytes(b"synthetic rustTests")
            binary.chmod(0o700)
            args.extend(("--rust-binary", str(binary), "--rust-binary-sha256", self.binary_pins["rustTests"]))
        if drop_call_submit:
            args.append("--drop-call-submit")
        if verified_public_suffix:
            args.append("--verified-public-suffix")
        expected_suffix = verified_public_suffix
        observed = []

        @contextmanager
        def node(prefix, *, separate_relay_bridge):
            self.assertTrue(separate_relay_bridge)
            yield REPLAY.handoff.K7["ENDPOINT"]

        @contextmanager
        def socket():
            yield SimpleNamespace(bind=lambda address: None)

        def prepare(host):
            result = self.hosts[host]
            return (lambda start: result["receipts"], result["binaries"])

        srs = b"synthetic K9 parameters"

        def stage_rust(host, work, proof, funding):
            self.assertEqual(host, "rust")
            fixture = work / "funded-fixture"
            fixture.mkdir()
            (fixture / "srs").write_bytes(srs)
            return fixture

        def launch_rust(command, *, cwd, **options):
            binary = cwd / "native-host-bin/sdk_private_claim_localnet"
            fixture = cwd / "funded-fixture"
            flags = ["--drop-call-submit"] if drop_call_submit else []
            self.assertEqual(command, [binary, *flags, fixture])
            self.assertEqual(options["env"], {})
            host = self.hosts["rust"]
            response = dict(host["receipts"])
            if drop_call_submit:
                response["recovery"] = host["recovery"]
            return SimpleNamespace(returncode=0, stdout=REPLAY.handoff.encode(response))

        def audit(endpoint, receipt_pair, start, executable, pin, srs, *, verified_public_suffix=False):
            self.assertIs(verified_public_suffix, expected_suffix)
            self.assertEqual(pin, self.auditor_pin)
            self.assertEqual(sha256(executable.read_bytes()).hexdigest(), pin)
            observed.append(receipt_pair)

        output = StringIO()
        with (
            patch.object(sys, "argv", args),
            patch.object(REPLAY.handoff, "retained_fixture", return_value=self.work),
            patch.dict(REPLAY.handoff.K9, bundle_compiler=lambda _fixture, record:
                       record["specification"]["compilerDigest"]),
            patch.object(REPLAY.handoff, "stage", side_effect=lambda host, work, proof, funding: work),
            patch.object(REPLAY.native, "stage", side_effect=stage_rust),
            patch.object(REPLAY.native, "fixture_pins", return_value={"srs": sha256(srs).hexdigest()}),
            patch.object(REPLAY.native.subprocess, "run", side_effect=launch_rust) as launch,
            patch.object(REPLAY, "swift_runner", return_value=prepare("swift")),
            patch.object(REPLAY, "android_runner", return_value=prepare("android")),
            patch.object(REPLAY.CHAIN, "disposable_node", node),
            patch.object(REPLAY.socket, "socket", side_effect=socket),
            patch.dict(REPLAY.handoff.K7, capture_start=lambda endpoint: self.hosts["swift"]["start"]),
            patch.object(REPLAY, "audit", side_effect=audit),
            redirect_stdout(output),
        ):
            REPLAY.main()
        self.assertEqual(launch.call_count, int("rust" in hosts))
        self.assertEqual(observed, [self.hosts[host]["receipts"] for host in hosts or ("swift", "android")])
        return output.getvalue().encode()

    def review(self, raw, *, mode="both", **overrides):
        selected = READER["HOSTS"][mode]
        pins = {
            "pin": sha256(raw).hexdigest(),
            "auditor_pin": self.auditor_pin,
            "binary_pins": {name: self.binary_pins[name] for host in selected for name in self.hosts[host]["binaries"]},
        }
        return READER["review"](raw, mode=mode, **(pins | overrides))

    def test_retains_the_exact_producer_stdout(self):
        raw = self.emit()
        reviewed_pin = sha256(raw).hexdigest()
        self.assertEqual(self.review(raw, pin=reviewed_pin),
                         {"reportSha256": reviewed_pin, "checkedHosts": ["android", "swift"], "checkedReceipts": 4})
        for changed in (raw.rstrip(b"\n"), json.dumps(json.loads(raw), indent=2).encode() + b"\n"):
            with self.subTest(size=len(changed)):
                self.assertEqual(json.loads(changed), json.loads(raw))
                with self.assertRaisesRegex(ValueError, READER["INVALID"]):
                    self.review(changed, pin=reviewed_pin)

    def test_single_host_stdout_keeps_its_own_mode(self):
        for host in self.hosts:
            with self.subTest(host=host):
                raw = self.emit(host)
                self.assertEqual(self.review(raw, mode=host)["checkedReceipts"], 2)
                with self.assertRaisesRegex(ValueError, READER["INVALID"]):
                    self.review(raw)

    def test_rust_producer_stdout_requires_the_matching_reader_cli_mode(self):
        recovery = {"boundary": "lostSubmitAcknowledgement", "callSubmitDispatches": 1,
                    "recoveredSameTransaction": True, "seedless": True}
        suffix = {"arity": 75, "sha256": "3def0c27b32f5ccf9273048b8a657233d938f1974fbad462063f7f2547e2cd68"}
        self.hosts["rust"] = FIXTURE["host_record"]("rust") | {"recovery": recovery}
        modes = {
            "rust": (False, False),
            "rust-recovery": (True, False),
            "rust-recovery-suffix": (True, True),
        }
        for mode, (drop_call_submit, verified_public_suffix) in modes.items():
            with self.subTest(mode=mode):
                raw = self.emit("rust", drop_call_submit=drop_call_submit,
                                verified_public_suffix=verified_public_suffix)
                pin = sha256(raw).hexdigest()
                report = self.work / f"{mode}.json"
                report.write_bytes(raw)
                expected = {"reportSha256": pin, "checkedHosts": ["rust"], "checkedReceipts": 2}
                if drop_call_submit:
                    expected["checkedRecovery"] = recovery
                if verified_public_suffix:
                    expected["publicStatementSuffix"] = suffix
                for reader_mode in modes:
                    with self.subTest(reader_mode=reader_mode):
                        result = subprocess.run(
                            [sys.executable, "-B", FIXTURE["SCRIPT"], report, "--sha256", pin,
                             "--mode", reader_mode, "--auditor-sha256", self.auditor_pin,
                             "--binary-sha256", f"rustTests={self.binary_pins['rustTests']}"],
                            capture_output=True, text=True, check=False, timeout=10,
                        )
                        if reader_mode == mode:
                            self.assertEqual(result.returncode, 0, result.stderr)
                            self.assertEqual(json.loads(result.stdout), expected)
                        else:
                            self.assertEqual(result.returncode, 1)
                            self.assertEqual(result.stdout, "")
                            self.assertEqual(result.stderr.strip(), READER["INVALID"])

    def test_changed_report_bytes_do_not_substitute_external_binary_pins(self):
        raw = self.emit()
        self.assertEqual(self.review(raw)["checkedReceipts"], 4)
        report = json.loads(raw)
        report["hosts"]["swift"]["binaries"]["swiftTests"] = self.binary_pins["androidApk"]
        with self.assertRaisesRegex(
            ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
        ):
            self.review(json.dumps(report).encode())

        report = json.loads(raw)
        report["auditorSha256"] = self.binary_pins["swiftRuntime"]
        with self.assertRaisesRegex(
            ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
        ):
            self.review(json.dumps(report).encode())


class NativeReceiptCliTest(unittest.TestCase):
    PIN = "a1" * 32
    EXECUTE = ("--execute", "--auditor", "unused-auditor", "--auditor-sha256", PIN)
    NATIVE = {"rust": ("rust-binary",), "cpp": ("cpp-binary", "cpp-runtime")}

    def reject(self, args, expected):
        argv = ["replay-private-claim-receipts.py", "--raw", "unused-raw", *args]
        stdout, stderr = StringIO(), StringIO()
        with (
            patch.object(sys, "argv", argv),
            patch.object(os, "umask", side_effect=AssertionError("argument validation opened replay setup")),
            redirect_stdout(stdout),
            redirect_stderr(stderr),
            self.assertRaises(SystemExit) as exit_status,
        ):
            REPLAY.main()
        self.assertEqual(exit_status.exception.code, 2)
        self.assertEqual(stdout.getvalue(), "")
        self.assertIn(f"error: {expected}\n", stderr.getvalue())

    def native_options(self, host):
        options = {}
        for name in self.NATIVE[host]:
            options[f"--{name}"] = f"unused-{name}"
            options[f"--{name}-sha256"] = self.PIN
        return options

    def host_args(self, host, options):
        return (*self.EXECUTE, "--host", host, *(token for pair in options.items() for token in pair))

    def test_drop_call_submit_requires_one_executing_host(self):
        for args in ((), self.EXECUTE, (*self.EXECUTE, "--host", "swift", "--host", "android"),
                     (*self.EXECUTE, "--host", "rust", "--host", "cpp")):
            with self.subTest(args=args):
                self.reject((*args, "--drop-call-submit"),
                            "--drop-call-submit requires --execute and exactly one --host")

    def test_verified_public_suffix_requires_drop_call_submit(self):
        args = self.host_args("rust", self.native_options("rust"))
        self.reject((*args, "--verified-public-suffix"), "--verified-public-suffix requires --drop-call-submit")

    def test_rejects_paths_and_pins_for_unselected_native_hosts(self):
        for host in self.NATIVE:
            other = "cpp" if host == "rust" else "rust"
            cross_host = self.host_args(other, self.native_options(other))
            for flag, value in self.native_options(host).items():
                name = flag.removesuffix("-sha256")
                for mode, args in (("offline", ()), ("default", self.EXECUTE), (other, cross_host)):
                    with self.subTest(host=host, flag=flag, mode=mode):
                        self.reject((*args, flag, value), f"{name} inputs require --execute --host {host}")

    def test_requires_both_path_and_pin_for_every_selected_native_input(self):
        for host in self.NATIVE:
            original = self.native_options(host)
            for omitted in original:
                with self.subTest(host=host, omitted=omitted):
                    options = original.copy()
                    del options[omitted]
                    flag = omitted.removesuffix("-sha256")
                    self.reject(self.host_args(host, options), f"--host {host} requires {flag} and {flag}-sha256")

    def test_rejects_malformed_native_pins(self):
        for host, inputs in self.NATIVE.items():
            for name in inputs:
                for pin in ("0" * 64, "g" * 64, self.PIN[:-1]):
                    with self.subTest(host=host, input=name, pin=pin):
                        options = self.native_options(host) | {f"--{name}-sha256": pin}
                        self.reject(self.host_args(host, options),
                                    f"--host {host} requires --{name} and --{name}-sha256")

    def test_rejects_duplicate_hosts_with_complete_inputs(self):
        for host in self.NATIVE:
            with self.subTest(host=host):
                args = self.host_args(host, self.native_options(host))
                self.reject((*args, "--host", host), "--host values must be distinct")

    def selected_host_args(self, hosts):
        selectors = [token for host in hosts for token in ("--host", host)]
        options = [token for host in hosts if host in self.NATIVE
                   for pair in self.native_options(host).items() for token in pair]
        return [*self.EXECUTE, *selectors, *options]

    def test_rejects_mixed_host_sets_with_no_retained_receipt_mode(self):
        for hosts in (
            ("swift", "rust"), ("swift", "cpp"), ("android", "rust"), ("android", "cpp"),
            ("swift", "android", "rust"), ("swift", "android", "cpp"),
            ("swift", "rust", "cpp"), ("android", "rust", "cpp"),
        ):
            with self.subTest(hosts=hosts):
                self.reject(self.selected_host_args(hosts), "unsupported host combination. Choose one host, "
                            "the Swift/Android pair, the Rust/C++ pair, or all four")

    def test_accepts_reportable_host_sets_at_argument_validation(self):
        for hosts in ((), ("swift",), ("android",), ("rust",), ("cpp",), ("swift", "android"),
                      ("cpp", "rust"), ("swift", "android", "rust", "cpp")):
            with self.subTest(hosts=hosts):
                argv = ["replay-private-claim-receipts.py", "--raw", "unused-raw", *self.selected_host_args(hosts)]
                with (
                    patch.object(sys, "argv", argv),
                    patch.object(os, "umask", side_effect=RuntimeError("valid arguments reached setup")),
                    self.assertRaisesRegex(RuntimeError, "valid arguments reached setup"),
                ):
                    REPLAY.main()

    def test_offline_preflight_rejects_host_selection(self):
        for host in ("swift", "android", "rust", "cpp"):
            with self.subTest(host=host):
                self.reject(("--host", host), "the offline preflight checks both hosts without an auditor")


if __name__ == "__main__":
    unittest.main()
