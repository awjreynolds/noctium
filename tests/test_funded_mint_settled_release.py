"""Offline controls for the opt-in funded mint release capture."""
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "scripts/proofs/check-funded-mint-settled-release.py"
CHECK = runpy.run_path(str(CHECKER))
DUST = CHECK["DUST"]
ERROR = CHECK["ReplayError"]
encode = CHECK["canonical_bytes"]
sha256 = CHECK["sha256"]


class FundedMintSettledReleaseTest(unittest.TestCase):
    def setUp(self):
        mint = {
            "event": "Call",
            "transactionId": "1" * 64,
            "extrinsicBlake2b256": "2" * 64,
            "intentId": "3" * 64,
        }
        self.report = {"schemaVersion": 1, "receipts": {"claimMintAndMint": mint}}
        report_pin = CHECK["ADAPTER"]["canonical_report_sha256"](self.report)
        self.report["canonicalReportSha256"] = report_pin
        self.dust = {
            "reportSha256": report_pin,
            "transactionId": mint["transactionId"],
            "extrinsicBlake2b256": mint["extrinsicBlake2b256"],
            "fundingSegment": 2,
            "dustSpendCount": 1,
            "dustSpentSpecks": "25",
        }
        self.release = {
            "schemaVersion": 1,
            "reportSha256": report_pin,
            "transactionId": mint["transactionId"],
            "extrinsicBlake2b256": mint["extrinsicBlake2b256"],
            "intentId": mint["intentId"],
            "claimChecked": True,
            "membershipChecked": True,
        }

    def capture(self):
        return b"".join(marker + b"=" + encode(record) + b"\n" for marker, record in (
            (CHECK["RELEASE_MARKER"], self.release),
            (DUST["DUST_MARKER"], self.dust),
            (DUST["FUNDED_MARKER"], self.report),
        ))

    def check(self, capture=None, pin=None):
        capture = self.capture() if capture is None else capture
        return CHECK["check_capture"](capture, sha256(capture) if pin is None else pin)

    def test_retained_development_settlement(self):
        raw = (ROOT / "docs/development/mint-settled-release-public.txt").read_bytes()
        pin = "276cdae6d008919aadb2cb57f756c76f0b338dbfbc76eba2a15ee52aac220112"
        result = self.check(raw, pin)
        self.assertEqual(result["status"], "passed")
        self.assertIs(result["releaseApproved"], False)
        report = json.loads(raw.splitlines()[2].partition(b"=")[2])
        self.assertEqual(report["compilerRevision"], "77b3171baa8821c55f276948640bc5de59fa1fe0")
        mint = report["receipts"]["claimMintAndMint"]
        self.assertEqual((mint["event"], mint["inclusionHeight"], mint["finalizedHeight"]),
                         ("Call", 18, 18))

    def test_checked_release(self):
        result = self.check()
        self.assertEqual(result["status"], "passed")
        self.assertIs(result["claimChecked"], True)
        self.assertIs(result["membershipChecked"], True)
        self.assertIs(result["releaseApproved"], False)
        self.assertEqual(result["reportSha256"], self.release["reportSha256"])

    def test_cli_requires_reviewed_pin(self):
        raw = self.capture()
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "public.txt"
            path.write_bytes(raw)
            command = [sys.executable, "-B", str(CHECKER), str(path), "--sha256"]
            good = subprocess.run(command + [sha256(raw)], capture_output=True, check=True)
            self.assertEqual(json.loads(good.stdout), self.check())
            bad = subprocess.run(command + ["0" * 64], capture_output=True, check=False)
            self.assertEqual(bad.returncode, 2)
            self.assertIn(b"capture pin mismatch", bad.stderr)
            self.assertFalse(bad.stdout)

    def test_independent_capture_pin(self):
        original = self.capture()
        with self.assertRaisesRegex(ERROR, "capture pin mismatch"):
            self.check(original + b"\n", sha256(original))

    def test_historical_pair_is_not_a_settled_release_capture(self):
        release, dust, report = self.capture().splitlines(keepends=True)
        suffix = dust + report
        DUST["read_capture"](suffix, sha256(suffix))
        with self.assertRaisesRegex(ERROR, "expected three"):
            self.check(suffix)
        with self.assertRaisesRegex(ERROR, "marker or order"):
            self.check(dust + release + report)

    def test_closed_release_schema(self):
        for field in tuple(self.release):
            with self.subTest(field=field):
                previous = self.release.pop(field)
                with self.assertRaisesRegex(ERROR, "release schema mismatch"):
                    self.check()
                self.release[field] = previous
        self.release["unexpected"] = True
        with self.assertRaisesRegex(ERROR, "release schema mismatch"):
            self.check()

    def test_requires_checked_booleans(self):
        for field in CHECK["RELEASE_CHECKS"]:
            for value in (False, 1, "true"):
                with self.subTest(field=field, value=value):
                    self.release[field] = value
                    with self.assertRaisesRegex(ERROR, f"did not pass: {field}"):
                        self.check()
            self.release[field] = True
        self.release["schemaVersion"] = True
        with self.assertRaisesRegex(ERROR, "release schema mismatch"):
            self.check()

    def test_release_must_name_same_receipt_and_report(self):
        for field in CHECK["RECEIPT_IDENTITIES"]:
            with self.subTest(field=field):
                previous = self.release[field]
                self.release[field] = "4" * 64
                with self.assertRaisesRegex(ERROR, "different mint " + field):
                    self.check()
                self.release[field] = previous
        self.release["reportSha256"] = "4" * 64
        with self.assertRaisesRegex(ERROR, "different funded report"):
            self.check()

    def test_duplicate_keys_and_crossed_dust(self):
        duplicate = self.capture().replace(
            b'"claimChecked":true', b'"claimChecked":false,"claimChecked":true')
        with self.assertRaisesRegex(ERROR, "duplicate public mint JSON key"):
            self.check(duplicate)
        self.dust["transactionId"] = "4" * 64
        with self.assertRaisesRegex(ERROR, "DUST observation transaction differs"):
            self.check()


if __name__ == "__main__":
    unittest.main()
