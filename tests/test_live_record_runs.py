import json
import runpy
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-live-record-runs.py"))
FIRST, SECOND = "docs/first.json", "tests/second.json"
PAIR = (FIRST, SECOND)
THIRD = "tests/third.json"


def digest(number):
    return f"{number:064x}"


def receipt(number, address=None, **others):
    return {
        "receipt": {
            "transactionId": digest(number),
            "contractAddress": digest(address or number + 100),
            "extrinsicHash": digest(number + 200),
        },
        **others,
    }


class LiveRecordRuns(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)

    def write(self, name, value):
        path = self.root / name
        path.parent.mkdir(exist_ok=True)
        path.write_text(json.dumps(value))
        subprocess.run(["git", "add", name], cwd=self.root, check=True)

    def faults(self, first, second, allowed=None):
        self.write(FIRST, first)
        self.write(SECOND, second)
        return self.check(
            pairs=[
                {"records": pair, "shares": kind, "reason": "One run."}
                for pair, kind in (allowed or {}).items()
            ]
        )

    def check(self, pairs=(), repeats=(), waiting=None, hidden=None, before_chrome=True):
        listed = {
            "pairs": pairs,
            "repeats": repeats,
            "withoutTransaction": hidden or {},
            "beforeChrome": waiting or {},
        }
        records = CHECK["tracked"](self.root)
        return CHECK["faults"](records, listed, before_chrome=before_chrome)

    def alone(self, value, places=()):
        self.write(FIRST, value)
        entry = {"records": [FIRST], "places": list(places), "reason": "One transaction."}
        return self.check(repeats=[entry] if places else [])

    def test_two_runs_pass(self):
        self.assertEqual(self.faults(receipt(1), receipt(2)), [])

    def test_a_copied_receipt_is_refused(self):
        self.assertEqual(
            self.faults(receipt(1), receipt(1)), [f"{FIRST} and {SECOND} hold the same transaction"]
        )

    def test_a_copy_under_another_name_is_refused(self):
        for copy in (
            {"observed": "0x" + digest(201)},
            {"observed": digest(201).upper()},
            {"calls": [{"value": [digest(1)]}]},
            {digest(1): True},
            {"text": f"finalized as 0x{digest(1)}, block 3"},
        ):
            with self.subTest(copy):
                self.assertEqual(
                    self.faults(receipt(1), copy),
                    [f"{FIRST} and {SECOND} hold the same transaction"],
                )

    def test_each_transaction_field_counts(self):
        text = f"{FIRST} and {SECOND} hold the same transaction"
        for name in (
            "transactionId",
            "transactionIds",
            "recoveredTransactionId",
            "deploymentTransaction",
            "observerExtrinsicHash",
            "extrinsicBlake2b256",
            "intentId",
            "txHash",
        ):
            with self.subTest(name):
                self.assertEqual(self.faults({name: digest(7)}, {"other": digest(7)}), [text])
        for nested in (
            {"callTransaction": {"block": 3, "hash": digest(7)}},
            {"transactions": [{"hash": digest(7)}]},
            {"transactionIds": {"deploy": digest(6), "call": digest(7)}},
            {"extrinsicHashes": {"call": [digest(7)]}},
        ):
            with self.subTest(nested):
                self.assertEqual(self.faults(nested, {"other": digest(7)}), [text])

    def test_a_shared_block_is_not_a_shared_transaction(self):
        first = {"transaction": {"hash": digest(7), "block": {"hash": digest(8)}}}
        self.assertEqual(
            self.faults(first, {"transactionId": digest(9), "blockHash": digest(8)}), []
        )

    def test_a_live_record_needs_a_known_transaction_or_a_reason(self):
        text = f"{FIRST} is a live record without a known transaction"
        for value in (
            {"blockHash": digest(1), "submittedAs": digest(2)},
            {"report": [{"finalizedHeight": 12}]},
            {"heights": ["12", "15"]},
            {"genesis": digest(1)},
            {"nodeImage": "node@sha256:" + digest(1)},
            {"extrinsicIndex": 4},
        ):
            with self.subTest(value):
                self.write(FIRST, value)
                self.assertEqual(self.check(), [text])
                self.assertEqual(self.check(hidden={FIRST: "It names no run."}), [])
                self.assertEqual(self.check(hidden={FIRST: " "}), [text])

    def test_a_record_that_needs_no_entry_must_not_have_one(self):
        for value in (receipt(1), {"genesis": False, "circuitSha256": digest(1)}):
            with self.subTest(value):
                self.write(FIRST, value)
                self.assertEqual(self.check(), [])
                self.assertEqual(
                    self.check(hidden={FIRST: "It names no run."}),
                    [f"{FIRST} is listed without a need"],
                )

    def test_other_shared_digests_pass(self):
        common = {"verifierKeySha256": digest(9), "blockHash": digest(8), "recipient": "11" * 32}
        self.assertEqual(self.faults(receipt(1) | common, receipt(2) | common), [])

    def test_a_shared_contract_is_refused(self):
        self.assertEqual(
            self.faults(receipt(1, 5), receipt(2, 5)),
            [f"{FIRST} and {SECOND} hold the same contract address"],
        )

    def test_a_listed_run_must_be_named_by_path_or_digest(self):
        allowed = {PAIR: "run"}
        self.assertEqual(
            self.faults(receipt(1), receipt(1), allowed),
            [f"{FIRST} and {SECOND} share a run, and neither names the other"],
        )
        self.assertEqual(self.faults(receipt(1), receipt(1, source=FIRST), allowed), [])
        self.assertEqual(self.faults(receipt(1, source=SECOND), receipt(1), allowed), [])
        source = CHECK["Record"](FIRST, json.dumps(receipt(1)).encode()).digest
        self.assertEqual(self.faults(receipt(1), receipt(1, sourceSha256=source), allowed), [])

    def test_a_named_run_must_be_listed(self):
        self.assertEqual(len(self.faults(receipt(1), receipt(1, source=FIRST))), 1)

    def test_a_listed_address_does_not_allow_a_shared_run(self):
        allowed = {PAIR: "address"}
        self.assertEqual(self.faults(receipt(1, 5), receipt(2, 5), allowed), [])
        self.assertEqual(
            self.faults(receipt(1), receipt(1, source=FIRST), allowed),
            [f"{FIRST} and {SECOND} are listed for a shared address, found run"],
        )

    def test_a_listed_pair_that_shares_nothing_is_refused(self):
        self.assertEqual(
            self.faults(receipt(1), receipt(2), {PAIR: "run"}),
            [f"{FIRST} and {SECOND} are listed and share nothing"],
        )

    def test_a_receipt_copied_inside_one_record_is_refused(self):
        first, second = receipt(1)["receipt"], receipt(2)["receipt"]
        for value, place in (
            ({"transactions": [first, second, first]}, "transactions/0=2"),
            ({"transactionIds": [digest(1), digest(2), digest(1)]}, "transactionIds/0=2"),
            ({"hosts": {"node": first, "browser": first}}, "hosts/node=browser"),
            ({"deployment": first, "call": {**first, "height": "9"}}, "deployment=call"),
            ({"runs": [{"call": first}, {"start": {}, "call": first}]}, "runs/0=1"),
            ({"rows": [{"tx": {"hash": digest(1)}}, {"tx": {"hash": digest(1)}}]}, "rows/0=1"),
        ):
            with self.subTest(place):
                text = f"{FIRST} holds one transaction twice at {place}"
                self.assertEqual(self.alone(value), [text])
                self.assertEqual(self.alone(value, [place]), [])

    def test_one_receipt_and_its_summary_pass(self):
        first, second = receipt(1)["receipt"], receipt(2)["receipt"]
        value = {
            "transactions": [{**row, "verifierKeySha256": digest(5)} for row in (first, second)],
            "deployment": first,
            "call": second,
            "recovery": {"recoveredTransactionId": digest(2), "submittedSha256": digest(2)},
            "receipts": [first, second],
        }
        self.assertEqual(self.alone(value), [])

    def test_a_listed_place_without_a_repeat_is_refused(self):
        value = {"transactions": [receipt(n)["receipt"] for n in (1, 2, 1)]}
        self.assertEqual(
            self.alone(value, ["transactions/0=1", "transactions/0=2"]),
            [f"{FIRST} repeats nothing at the listed transactions/0=1"],
        )

    def test_a_repeat_entry_needs_places_a_reason_and_one_line(self):
        entry = {"records": [FIRST], "places": ["a=b"], "reason": "One transaction."}
        self.assertEqual(CHECK["allowed_repeats"]([entry]), {FIRST: {"a=b"}})
        for entries, text in (
            ([entry, entry], "are listed twice"),
            ([entry | {"places": []}], "need places and a reason"),
            ([entry | {"reason": ""}], "need places and a reason"),
        ):
            with self.subTest(entries), self.assertRaisesRegex(SystemExit, text):
                CHECK["allowed_repeats"](entries)

    def test_before_chrome_only_the_old_records_may_share_a_run(self):
        old = {FIRST: receipt(1), SECOND: receipt(1, second=True), THIRD: receipt(1, third=True)}
        for name, value in old.items():
            self.write(name, value)
        waiting = {
            name: CHECK["Record"](name, json.dumps(value).encode()).digest
            for name, value in old.items()
        }
        self.assertEqual(self.check(waiting=waiting), [])
        self.assertEqual(len(self.check(waiting=waiting, before_chrome=False)), 3)

        other = "docs/other.json"
        self.write(other, receipt(1, other=True))
        self.assertEqual(len(self.check(waiting=waiting)), 3)
        self.write(other, receipt(2))
        self.assertEqual(self.check(waiting=waiting), [])

        self.write(THIRD, receipt(1, third=False))
        self.assertEqual(self.check(waiting=waiting), [f"{THIRD} is not the old Chrome record"])
        self.write(THIRD, receipt(3))
        self.assertEqual(
            self.check(waiting=waiting),
            [
                f"{THIRD} is not the old Chrome record",
                f"{FIRST} and {THIRD} no longer wait for a Chrome run",
                f"{SECOND} and {THIRD} no longer wait for a Chrome run",
            ],
        )

    def test_a_list_entry_needs_its_order_kind_and_reason(self):
        entry = {"records": list(PAIR), "shares": "run", "reason": "One run."}
        self.assertEqual(CHECK["allowed_pairs"]([entry]), {PAIR: "run"})
        order, needs = "out of order or listed twice", "need a kind and a reason"
        for entries, text in (
            ([entry, entry], order),
            ([entry | {"records": [SECOND, FIRST]}], order),
            ([entry | {"shares": "state"}], needs),
            ([entry | {"reason": " "}], needs),
        ):
            with self.subTest(entries), self.assertRaisesRegex(SystemExit, text):
                CHECK["allowed_pairs"](entries)


if __name__ == "__main__":
    unittest.main()
