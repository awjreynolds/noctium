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
        self.assertEqual(result["heights"], ["5", "8", "12", "16", "20", "24", "28", "32", "35"])
        self.assertIs(result["liveLedgerRun"], False)
        self.assertEqual(result["competingTransactions"], 5)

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

    def refuse_competition(self, message, change):
        self.report = json.loads(RAW)
        change(self.report["competition"])
        self.refuse(message)

    def test_competing_outcomes(self):
        for name, facts in REPLAY["RACES"].items():
            for field in facts:
                with self.subTest(name=name, field=field):
                    self.refuse_competition(name + " race", lambda races: races[name].update({field: "Accepted"}))
                    self.refuse_competition(name + " race", lambda races: races[name].pop(field))
        self.refuse_competition("migration race", lambda races: races["migration"].update(ownerTransactionId="0"))
        self.refuse_competition("competition", lambda races: races.update(journal="private"))

    def test_competing_transactions(self):
        for name, role in REPLAY["LANDINGS"]:
            for field, value in (("events", ["TxApplied"]), ("blockHash", "0"), ("extrinsicIndex", True),
                                 ("height", 40), ("journal", "private")):
                with self.subTest(name=name, role=role, field=field):
                    self.refuse_competition(f"{name} {role}", lambda races: races[name][role].update({field: value}))

    def test_competing_order(self):
        def swap(races):
            race = races["upgrade"]
            race["stranger"], race["owner"] = (race["owner"] | {"events": race["stranger"]["events"]},
                                               race["stranger"] | {"events": race["owner"]["events"]})
        self.refuse_competition("upgrade owner order", swap)
        # The owner's call landed only inside the stranger's transaction, so the two IDs differ.
        self.refuse_competition("increase merged order", lambda races: races["increase"].update(
            ownerTransactionId=races["increase"]["merged"]["transactionId"]))
        self.refuse_competition("increase merged order", lambda races: races["increase"]["merged"].update(
            height=races["upgrade"]["owner"]["height"]))

    def test_competing_retirement(self):
        main = self.report["receipts"][7]
        self.refuse_competition("address or order", lambda races: races.update(retirement=main))
        self.refuse_competition("competing retirement", lambda races: races["retirement"].update(
            contractAddress=main["contractAddress"]))
        self.refuse_competition("competing retirement", lambda races: races["retirement"].update(
            transactionId=races["migration"]["ownerTransactionId"]))

    def test_competing_extrinsics(self):
        for name in REPLAY["COMPETING_EXTRINSICS"]:
            with self.subTest(name=name):
                self.refuse_competition(name + " extrinsic",
                                        lambda races: races["extrinsics"].update({name: races["extrinsics"][name] + "00"}))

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
