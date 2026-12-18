"""Check comparisons of two separately pinned public K9 receipt reports."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-private-claim-receipt-batches.py"
sys.path.insert(0, str(SCRIPT.parent))
try:
    CHECKER = runpy.run_path(str(SCRIPT))
finally:
    sys.path.pop(0)
FIXTURE = runpy.run_path(str(ROOT / "tests/test_private_claim_receipt_report.py"))
RECEIPT = CHECKER["RECEIPT"]
MOBILE_AUDITOR = FIXTURE["AUDITOR"]
DESKTOP_AUDITOR = sha256(b"synthetic desktop auditor").hexdigest()
MOBILE_BINARIES = FIXTURE["BINARIES"]
DESKTOP_BINARIES = FIXTURE["NATIVE_BINARIES"]
RECOVERY_AUDITOR = FIXTURE["token"]("synthetic recovery auditor")
RECOVERY_BINARIES = {"rustTests": FIXTURE["token"]("synthetic recovery Rust binary")}


class ReceiptBatchesTest(unittest.TestCase):
    def setUp(self):
        fixture = FIXTURE["ReportTest"]()
        fixture.setUp()
        self.mobile = fixture.report
        self.desktop = self.mobile | {
            "auditorSha256": DESKTOP_AUDITOR,
            "hosts": {host: FIXTURE["host_record"](host) for host in ("rust", "cpp")},
        }

    def recovery_inputs(self, report=None):
        host = FIXTURE["host_record"]("rust-recovery") | {
            "binaries": RECOVERY_BINARIES,
            "recovery": dict(RECEIPT["CALL_RECOVERY"]),
        }
        report = self.mobile | {
            "auditorSha256": RECOVERY_AUDITOR,
            "hosts": {"rust": host},
        } if report is None else report
        raw = json.dumps(report).encode()
        return dict(recovery_raw=raw, recovery_pin=sha256(raw).hexdigest(),
                    recovery_auditor_pin=RECOVERY_AUDITOR, recovery_binary_pins=RECOVERY_BINARIES)

    def compare(self, desktop=None, **overrides):
        mobile_raw = json.dumps(self.mobile).encode()
        desktop_raw = json.dumps(self.desktop if desktop is None else desktop).encode()
        pins = {
            "mobile_pin": sha256(mobile_raw).hexdigest(),
            "desktop_pin": sha256(desktop_raw).hexdigest(),
            "mobile_auditor_pin": MOBILE_AUDITOR,
            "desktop_auditor_pin": DESKTOP_AUDITOR,
            "mobile_binary_pins": MOBILE_BINARIES,
            "desktop_binary_pins": DESKTOP_BINARIES,
        }
        return CHECKER["compare"](mobile_raw, desktop_raw, **(pins | overrides))

    def test_preserves_report_pins_and_checks_all_receipts(self):
        result = self.compare()
        self.assertEqual(result["checkedAddresses"], 4)
        self.assertEqual(result["checkedReceipts"], 8)
        for batch, hosts in (("mobile", ["android", "swift"]), ("desktop", ["cpp", "rust"])):
            report = getattr(self, batch)
            self.assertEqual(result[batch], {
                "reportSha256": sha256(json.dumps(report).encode()).hexdigest(),
                "checkedHosts": hosts,
                "checkedReceipts": 4,
            })
        pair = self.desktop["hosts"]["cpp"]["receipts"]
        for row in pair.values():
            event = row["event"]
            self.assertEqual(result["publicStateSha256"][event], row["contractStateSha256"])
            self.assertEqual(result["publicStateBytes"][event], row["contractStateBytes"])

    def test_requires_the_separate_report_and_binary_pins(self):
        for override in (
            {"mobile_pin": "1" * 64}, {"desktop_pin": "1" * 64},
            {"mobile_auditor_pin": DESKTOP_AUDITOR}, {"desktop_auditor_pin": MOBILE_AUDITOR},
            {"mobile_binary_pins": MOBILE_BINARIES | {"swiftTests": "1" * 64}},
            {"desktop_binary_pins": DESKTOP_BINARIES | {"rustTests": "1" * 64}},
        ):
            with self.subTest(override=override), self.assertRaises(ValueError):
                self.compare(**override)
        with self.assertRaises(ValueError):
            self.compare(desktop=self.mobile)

    def test_rejects_identity_reuse_between_individually_valid_reports(self):
        mobile_call = self.mobile["hosts"]["android"]["receipts"]["call"]
        for field in ("contractAddress", "transactionId", "intentId", "extrinsicHash"):
            with self.subTest(field=field):
                desktop = deepcopy(self.desktop)
                pair = desktop["hosts"]["cpp"]["receipts"]
                rows = pair.values() if field == "contractAddress" else (pair["deployment"],)
                for row in rows:
                    row[field] = mobile_call[field]
                desktop_raw = json.dumps(desktop).encode()
                reviewed = RECEIPT["review"](
                    desktop_raw, sha256(desktop_raw).hexdigest(), mode="rust-cpp",
                    auditor_pin=DESKTOP_AUDITOR, binary_pins=DESKTOP_BINARIES,
                )
                self.assertEqual(reviewed["checkedReceipts"], 4)
                with self.assertRaisesRegex(ValueError, CHECKER["INVALID"]):
                    self.compare(desktop=desktop)

    def test_rejects_different_state_pins_with_fresh_report_pins(self):
        for field, value in (("contractStateSha256", "1" * 64), ("contractStateBytes", 1)):
            with self.subTest(field=field), self.assertRaises(ValueError):
                desktop = deepcopy(self.desktop)
                desktop["hosts"]["rust"]["receipts"]["call"][field] = value
                self.compare(desktop=desktop)


    def test_keeps_recovery_separate_from_the_other_rust_report(self):
        recovery = self.recovery_inputs()
        result = self.compare(**recovery)
        self.assertEqual(result["checkedAddresses"], 5)
        self.assertEqual(result["checkedReceipts"], 10)
        self.assertEqual(result["desktop"]["checkedHosts"], ["cpp", "rust"])
        self.assertEqual(result["desktop"]["checkedReceipts"], 4)
        self.assertEqual(result["recovery"], {
            "checkedHosts": ["rust"], "checkedReceipts": 2,
            "checkedRecovery": RECEIPT["CALL_RECOVERY"], "reportSha256": recovery["recovery_pin"],
        })
        for missing in recovery:
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, CHECKER["INVALID"]):
                self.compare(**(recovery | {missing: None}))
        for crossed in (
            {"recovery_pin": result["desktop"]["reportSha256"]},
            {"recovery_auditor_pin": DESKTOP_AUDITOR},
            {"recovery_binary_pins": {"rustTests": DESKTOP_BINARIES["rustTests"]}},
        ):
            with self.subTest(crossed=crossed), self.assertRaisesRegex(ValueError, CHECKER["INVALID"]):
                self.compare(**(recovery | crossed))

    def test_refuses_recovery_identity_reuse_across_the_normal_batches(self):
        for batch in (self.desktop, self.mobile):
            for host, normal in batch["hosts"].items():
                for field in ("contractAddress", "transactionId", "intentId", "extrinsicHash"):
                    with self.subTest(host=host, field=field):
                        report = json.loads(self.recovery_inputs()["recovery_raw"])
                        pair = report["hosts"]["rust"]["receipts"]
                        rows = pair.values() if field == "contractAddress" else (pair["deployment"],)
                        for row in rows:
                            row[field] = normal["receipts"]["call"][field]
                        recovery = self.recovery_inputs(report)
                        individual = RECEIPT["review"](
                            recovery["recovery_raw"], recovery["recovery_pin"], mode="rust-recovery",
                            auditor_pin=RECOVERY_AUDITOR, binary_pins=RECOVERY_BINARIES,
                        )
                        self.assertEqual(individual["checkedReceipts"], 2)
                        with self.assertRaisesRegex(ValueError, CHECKER["INVALID"]):
                            self.compare(**recovery)


if __name__ == "__main__":
    unittest.main()
