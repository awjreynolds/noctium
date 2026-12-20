"""Offline checks for the retained staged verifier upgrade receipts."""
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-staged-upgrade.py"))
RECORD = ROOT / "docs/development/sdk-staged-upgrade.json"
INVALID_RECEIPT = "invalid ScalarWitness finality evidence"


class StagedUpgradeTests(unittest.TestCase):
    def setUp(self):
        self.report = self.read_report()
        self.receipts = self.report["receipts"]

    @staticmethod
    def read_report():
        return json.loads(RECORD.read_bytes())

    def validate(self):
        return REPLAY["validate"](self.report)

    def test_retained_report(self):
        rows = self.validate()
        self.assertIs(self.report["releaseCredit"], False)
        self.assertEqual([row["event"] for row in rows], ["Deploy", "Call", "Maintain", "Call", "Maintain"])
        self.assertEqual(len({row["contractAddress"] for row in rows}), 1)

    def test_report_scope(self):
        for field, value in (
            ("releaseCredit", True),
            ("releaseCredit", 0),
            ("genesis", self.report["start"]["blockHash"]),
            ("pins", {**self.report["pins"], "replacement": self.report["pins"]["prior"]}),
        ):
            with self.subTest(field=field, value=value):
                report = {**self.report, field: value}
                with self.assertRaisesRegex(ValueError, "staged upgrade: scope"):
                    REPLAY["validate"](report)

    def test_incomplete_history(self):
        self.receipts.pop()
        with self.assertRaisesRegex(ValueError, "staged upgrade: receipt count"):
            self.validate()

    def test_wrong_event_for_stage(self):
        self.receipts[2]["event"] = "Call"
        with self.assertRaisesRegex(ValueError, INVALID_RECEIPT):
            self.validate()

    def test_state_length(self):
        self.receipts[1]["contractStateBytes"] -= 1
        with self.assertRaisesRegex(ValueError, "staged upgrade: state size"):
            self.validate()

    def test_state_encoding_is_canonical(self):
        row = self.receipts[1]
        row["contractStateHex"] = row["contractStateHex"].upper()
        with self.assertRaisesRegex(ValueError, "staged upgrade: state bytes"):
            self.validate()

    def test_state_digest_binds_receipt_to_state(self):
        row = self.receipts[1]
        state = row["contractStateHex"]
        row["contractStateHex"] = ("1" if state[0] == "0" else "0") + state[1:]
        with self.assertRaisesRegex(ValueError, INVALID_RECEIPT):
            self.validate()

    def test_rejects_receipt_from_another_contract(self):
        self.receipts[3]["contractAddress"] = self.receipts[0]["transactionId"]
        with self.assertRaisesRegex(ValueError, "staged upgrade: address or order"):
            self.validate()

    def test_inclusion_must_follow_previous_finalization(self):
        self.receipts[2]["finalizedHeight"] = self.receipts[3]["height"]
        self.receipts[2]["finalizedHash"] = self.receipts[2]["transactionId"]
        with self.assertRaisesRegex(ValueError, "staged upgrade: address or order"):
            self.validate()

    def test_rejects_reused_start_or_genesis_hash(self):
        for block_hash in (self.report["start"]["blockHash"], self.report["genesis"]):
            with self.subTest(block_hash=block_hash):
                report = self.read_report()
                report["receipts"][0].update(blockHash=block_hash, finalizedHash=block_hash)
                with self.assertRaisesRegex(ValueError, "staged upgrade: address or order"):
                    REPLAY["validate"](report)

    def test_rejects_duplicate_receipts_across_nonadjacent_stages(self):
        first = self.receipts[0]
        for fields in (
            {"transactionId": first["transactionId"]},
            {"extrinsicHash": first["extrinsicHash"]},
            {"blockHash": first["blockHash"], "finalizedHash": first["blockHash"]},
        ):
            with self.subTest(fields=fields):
                report = self.read_report()
                report["receipts"][-1].update(fields)
                with self.assertRaisesRegex(ValueError, INVALID_RECEIPT):
                    REPLAY["validate"](report)


if __name__ == "__main__":
    unittest.main()
