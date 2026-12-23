"""Offline checks for the retained layout migration receipts."""
import copy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-layout-migration.py"))
RAW = REPLAY["RECORD"].read_bytes()


class LayoutMigrationTests(unittest.TestCase):
    def setUp(self):
        self.report = json.loads(RAW)

    def refuse(self, message):
        with self.assertRaisesRegex(ValueError, message):
            REPLAY["validate"](self.report)

    def test_retained_record(self):
        result = REPLAY["check_record"](RAW, REPLAY["PIN"])
        self.assertEqual(result["heights"], [str(height) for height in range(5, 30, 3)])
        self.assertIs(result["liveLedgerRun"], False)

    def test_record_pin(self):
        with self.assertRaisesRegex(ValueError, "record pin"):
            REPLAY["check_record"](RAW + b" ", REPLAY["PIN"])

    def test_scope(self):
        for field, value in (("releaseCredit", True), ("releaseCredit", 0),
                             ("genesis", self.report["start"]["blockHash"]),
                             ("pins", self.report["pins"] | {"next-total": "0" * 64}),
                             ("journal", "private")):
            with self.subTest(field=field):
                self.report = json.loads(RAW) | {field: value}
                self.refuse("scope")

    def test_refusals(self):
        original = copy.deepcopy(self.report)
        for name in original["refusals"]:
            with self.subTest(name=name):
                self.report = copy.deepcopy(original)
                self.report["refusals"][name] = "BindingMismatch"
                self.refuse("refusals")
                del self.report["refusals"][name]
                self.refuse("refusals")

    def test_interruption(self):
        original = copy.deepcopy(self.report)
        for field, value in (("childExitCode", 0), ("childExitCode", 42.0),
                             ("phaseAfterLostAcknowledgement", "Committed"),
                             ("firstHostResumedFrom", "journal"), ("refusals", {})):
            with self.subTest(field=field, value=value):
                self.report = copy.deepcopy(original)
                self.report["interruption"][field] = value
                self.refuse("interruption")

    def test_receipt_order_and_count(self):
        rows = self.report["receipts"]
        self.report["receipts"] = rows[:4] + rows[5:]
        self.refuse("receipt count")
        self.report["receipts"] = rows[:4] + [rows[5], rows[4]] + rows[6:]
        self.refuse("address or order")

    def test_state_bytes(self):
        row = self.report["receipts"][4]
        row["contractStateHex"] = ("00" if row["contractStateHex"][:2] != "00" else "01") + row["contractStateHex"][2:]
        self.refuse("invalid ScalarWitness finality evidence")

    def test_extrinsics(self):
        original = copy.deepcopy(self.report)
        for name in REPLAY["EXTRINSICS"]:
            with self.subTest(name=name):
                self.report = copy.deepcopy(original)
                self.report["extrinsics"][name] += "00"
                self.refuse(name + " extrinsic")

    def test_migration_must_change_the_state(self):
        rows = self.report["receipts"]
        for field in ("contractStateHex", "contractStateBytes", "contractStateSha256"):
            rows[4][field] = rows[3][field]
        self.refuse("contract states")
        # The following total call would then also see the old cells.
        for field in ("contractStateHex", "contractStateBytes", "contractStateSha256"):
            rows[5][field] = rows[3][field]
        self.refuse("contract states")


if __name__ == "__main__":
    unittest.main()
