"""Offline checks for the retained staged verifier upgrade receipts."""
import hashlib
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

    def test_retained_recovery_report(self):
        raw = REPLAY["RECOVERY_RECORD"].read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), REPLAY["RECOVERY_PIN"])
        report = json.loads(raw, object_pairs_hook=REPLAY["AUDIT"]["unique"])
        rows = REPLAY["validate_recovery"](report)
        self.assertEqual([row["height"] for row in rows], ["5", "8", "11", "14", "17"])
        self.assertEqual([entry["transactionId"] for entry in report["recoveries"]],
                         [row["transactionId"] for row in rows if row["event"] == "Maintain"])

    def test_recovery_pin_rejects_reformatted_report(self):
        raw = REPLAY["RECOVERY_RECORD"].read_bytes()
        with self.assertRaisesRegex(ValueError, "record pin"):
            REPLAY["check_record"](raw + b" ", REPLAY["RECOVERY_PIN"], REPLAY["validate_recovery"])

    def recovery_report(self):
        # Synthetic restart fields isolate the validator from the funded test.
        return self.report | {"recoveries": [
            {"transactionId": self.receipts[i]["transactionId"], "submissions": 1,
             "deploymentTransactionId": self.receipts[0]["transactionId"],
             "publicClientResumePhase": "AwaitingCas",
             "phaseAfterLostAcknowledgement": "Submitted", "childExitCode": 42,
             "terminalPhase": "Committed", "terminalReplayMatched": True, "recoverySubmissions": 0}
            for i in (2, 4)
        ]}

    def test_maintenance_recovery_requires_both_matching_attempts(self):
        report = self.recovery_report()
        self.assertEqual(REPLAY["validate_recovery"](report), self.receipts)
        entries = report["recoveries"]
        for invalid in (entries[::-1], entries[:1], entries + entries, [entries[0]] * 2):
            with self.subTest(entries=invalid), self.assertRaises(ValueError):
                REPLAY["validate_recovery"](report | {"recoveries": invalid})
        with self.assertRaises(ValueError):
            REPLAY["validate_recovery"](self.report)

    def test_recovery_rejects_wrong_phase_retries_and_unexpected_fields(self):
        for i in range(2):
            for field, value in (
                ("transactionId", self.receipts[1]["transactionId"]),
                ("deploymentTransactionId", self.receipts[1]["transactionId"]),
                ("submissions", 2), ("submissions", True), ("recoverySubmissions", 1),
                ("recoverySubmissions", False), ("childExitCode", 0), ("childExitCode", 42.0),
                ("phaseAfterLostAcknowledgement", "Prepared"), ("terminalPhase", "AwaitingCas"),
                ("publicClientResumePhase", "Committed"), ("terminalReplayMatched", False), ("terminalReplayMatched", 1), ("unexpected", 1),
            ):
                report = self.recovery_report()
                report["recoveries"][i][field] = value
                with self.subTest(i=i, field=field, value=value), self.assertRaisesRegex(
                        ValueError, "maintenance recovery"):
                    REPLAY["validate_recovery"](report)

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
