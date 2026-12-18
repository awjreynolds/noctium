"""Exercise the producer-to-reader boundary with synthetic K9 receipts."""

from contextlib import contextmanager, redirect_stdout
from hashlib import sha256
from importlib import import_module
from io import StringIO
import json
import os
from pathlib import Path
import runpy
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
        self.binary_pins = FIXTURE["BINARIES"].copy()
        self.hosts = {host: FIXTURE["host_record"](host) for host in ("swift", "android")}

    def emit(self, *hosts):
        selecting = [part for host in hosts for part in ("--host", host)]
        args = ["replay-private-claim-receipts.py", "--raw", str(self.work),
                "--execute", "--auditor", str(self.auditor), "--auditor-sha256", self.auditor_pin, *selecting]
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

        def audit(endpoint, receipt_pair, start, executable, pin, srs):
            self.assertEqual(pin, self.auditor_pin)
            self.assertEqual(sha256(executable.read_bytes()).hexdigest(), pin)
            observed.append(receipt_pair)

        output = StringIO()
        with (
            patch.object(sys, "argv", args),
            patch.object(REPLAY.handoff, "retained_fixture", return_value=self.work),
            patch.object(REPLAY.handoff, "stage", side_effect=lambda host, work, proof, funding: work),
            patch.object(REPLAY, "swift_runner", return_value=prepare("swift")),
            patch.object(REPLAY, "android_runner", return_value=prepare("android")),
            patch.object(REPLAY.CHAIN, "disposable_node", node),
            patch.object(REPLAY.socket, "socket", side_effect=socket),
            patch.dict(REPLAY.handoff.K7, capture_start=lambda endpoint: self.hosts["swift"]["start"]),
            patch.object(REPLAY, "audit", side_effect=audit),
            redirect_stdout(output),
        ):
            REPLAY.main()
        self.assertEqual(observed, [self.hosts[host]["receipts"] for host in hosts or ("swift", "android")])
        return output.getvalue().encode()

    def review(self, raw, *, mode="both", **overrides):
        selected = ("swift", "android") if mode == "both" else (mode,)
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
                with self.assertRaises(ValueError):
                    self.review(changed, pin=reviewed_pin)

    def test_single_host_stdout_keeps_its_own_mode(self):
        for host in self.hosts:
            with self.subTest(host=host):
                raw = self.emit(host)
                self.assertEqual(self.review(raw, mode=host)["checkedReceipts"], 2)
                with self.assertRaises(ValueError):
                    self.review(raw)

    def test_changed_report_bytes_do_not_substitute_external_binary_pins(self):
        raw = self.emit()
        report = json.loads(raw)
        report["hosts"]["swift"]["binaries"]["swiftTests"] = self.binary_pins["androidApk"]
        with self.assertRaises(ValueError):
            self.review(json.dumps(report).encode())

        report = json.loads(raw)
        report["auditorSha256"] = self.binary_pins["swiftRuntime"]
        with self.assertRaises(ValueError):
            self.review(json.dumps(report).encode())


if __name__ == "__main__":
    unittest.main()
