"""Compare pinned event bytes and identities offline, without a live indexer."""
import hashlib
import json
import os
import unittest
from copy import deepcopy
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NULLIFIER = bytes(range(1, 33)).hex()
ARTIFACTS = os.environ.get("NOCTIUM_EVENT_BOUNDARIES_DIR")


def read(name):
    return json.loads((ROOT / "tests" / f"{name}.json").read_bytes())


def digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


class EventReceipts(unittest.TestCase):
    def check_confirmation(self, receipt):
        self.assertEqual(receipt["height"], receipt["finalizedHeight"])
        self.assertEqual(receipt["blockHash"], receipt["finalizedHash"])
        for key in ("blockHash", "transactionId"):
            self.assertRegex(receipt[key], "^[0-9a-f]{64}$")

    def test_ordered_catalog_and_flag_bytes(self):
        catalog = read("standard-event-catalog-localnet-evidence")["report"]
        flags = read("standard-event-flag-branches-localnet-evidence")["report"]
        for name, receipt in (("catalog", catalog), ("flag-branches", flags)):
            reference = receipt["compactReference"]
            source = reference.get("source", "tests/compact/StandardEventCatalog.compact")
            # Compare the pinned input and data, independent of the historical runner.
            self.assertEqual(digest(source), reference["sourceSha256"])
            expected = reference.get("referenceSha256", reference.get("payloadReferenceSha256"))
            self.assertEqual(digest(f"tests/standard-event-{name}-compact.json"), expected)
            self.assertTrue(receipt["stateUnchanged"])
        self.check_confirmation(catalog["call"])
        self.assertEqual(catalog["logs"], read("standard-event-catalog-compact")["events"])
        self.assertEqual([log["tag"] for log in catalog["logs"]], list(range(11)))
        cases = read("standard-event-flag-branches-compact")["cases"]
        self.assertEqual(len(cases), 4)
        self.assertEqual(len({call["contractAddress"] for call in flags["calls"]}), 1)
        for call, case in zip(flags["calls"], cases, strict=True):
            self.check_confirmation(call["confirmation"])
            self.assertEqual({key: call[key] for key in ("present", "route", "events")}, case)

    def check_indexer(self, fixture):
        reference = read("standard-helper-event-localnet-evidence")
        address = fixture["receipts"]["contractAddress"]
        kinds = {0: "ShieldedSpendEvent", 8: "PausedEvent", 9: "UnpausedEvent"}
        for name in ("active", "inactive"):
            receipt = fixture["receipts"][name]
            expected = reference["receipts"][name]["events"]
            self.assertEqual(receipt["events"], expected, "receipt events")
            previous = 0
            self.assertEqual(len(fixture["indexerEvents"][name]), len(expected), "event count")
            for record, event in zip(fixture["indexerEvents"][name], expected, strict=True):
                self.assertGreater(record["id"], previous, "event id")
                previous = record["id"]
                tag = event["tag"]
                self.assertEqual(record["__typename"], kinds[tag], "event order")
                self.assertEqual(record["version"], 1, "event version")
                self.assertEqual(record["contractAddress"], address, "contract address")
                transaction = record["transaction"]
                self.assertEqual(transaction["hash"], receipt["transactionId"], "transaction hash")
                self.assertEqual(transaction["block"]["hash"], receipt["blockHash"], "block hash")
                self.assertEqual(transaction["block"]["height"], receipt["height"], "block height")
                self.assertEqual(transaction, {
                    "hash": receipt["transactionId"],
                    "block": {"hash": receipt["blockHash"], "height": receipt["height"]},
                }, "transaction fields")
                payload = bytes.fromhex(record.get("nullifier", ""))
                self.assertEqual(len(payload), event["payloadLength"], "payload length")
                self.assertEqual(hashlib.sha256(payload).hexdigest(), event["payloadSha256"], "payload digest")
                if tag == 0:
                    self.assertEqual(payload.hex(), NULLIFIER, "nullifier")
                cell = (bytes.fromhex("906001") + payload + bytes.fromhex("2001")
                        if tag == 0 else bytes.fromhex("084000"))
                wire = (b"midnight:event[v15]:" + bytes.fromhex("0800") + cell
                        + bytes.fromhex("04005d01" + receipt["transactionId"])
                        + bytes.fromhex("0000010003" + address + "38")
                        + b"logHelperSpend" + bytes([4, tag, event["version"]]))
                self.assertEqual(bytes.fromhex(record["raw"]), wire, "raw event bytes")

    def test_raw_helper_records_and_substitutions(self):
        fixture = read("standard-helper-event-indexer-evidence")
        self.check_indexer(fixture)
        for field, reason in (
            ("raw", "raw event bytes"), ("contractAddress", "contract address"),
            ("transaction", "transaction hash"), ("block", "block hash"), ("height", "block height"),
            ("nullifier", "payload digest"), ("order", "event order"),
        ):
            with self.subTest(field=field):
                changed = deepcopy(fixture)
                records = changed["indexerEvents"]["active"]
                spend = records[1]
                if field == "order":
                    records.reverse()
                elif field == "transaction":
                    spend["transaction"]["hash"] = "00" * 32
                elif field == "block":
                    spend["transaction"]["block"]["hash"] = "00" * 32
                elif field == "height":
                    spend["transaction"]["block"]["height"] += 1
                else:
                    spend[field] = "ff" + spend[field][2:]
                with self.assertRaisesRegex(AssertionError, f" : {reason}$"):
                    self.check_indexer(changed)

    @unittest.skipUnless(ARTIFACTS, "requires fresh ledger-only event artifacts")
    def test_current_source_plan_and_relation(self):
        directory = Path(ARTIFACTS)
        for name, operation in (
            ("standard-event-catalog-localnet", "logCatalog"),
            ("standard-helper-event-localnet", "logHelperSpend"),
            ("standard-helper-event-indexer", "logHelperSpend"),
        ):
            receipt = read(name + "-evidence")
            source = "examples/StandardEvents.lean"
            self.assertEqual(digest(source), receipt["sourceSha256"][source])
            stem = directory / "StandardEvents" / ("StandardEvents.Token." + operation)
            for suffix, key in ((".impact.json", "impactPlanSha256"), (".zkir", "circuitSha256")):
                self.assertEqual(digest(str(stem) + suffix), receipt["artifacts"][operation][key])
        flags = read("standard-event-flag-branches-localnet-evidence")["report"]
        entries = {entry["role"]: entry for entry in flags["artifactEntries"]}
        for role in ("source", "plan", "circuit"):
            entry = entries[role]
            base = ROOT if role == "source" else directory / "StandardEventFlagBranches"
            self.assertEqual(digest(base / entry["name"]), entry["sha256"])
        rollback = read("event-assertion-rollback-evidence")
        for name, expected in rollback["sourceSha256"].items():
            self.assertEqual(digest(name), expected)
        expected = rollback["artifacts"]["pauseThenAssert"]
        for suffix, key in (("impact.json", "impactPlanSha256"), ("zkir", "circuitSha256")):
            path = directory / "EventAssertionRollback" / f"EventAssertionRollback.pauseThenAssert.{suffix}"
            self.assertEqual(digest(path), expected[key])


if __name__ == "__main__":
    unittest.main()
