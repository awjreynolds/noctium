"""The helper event delivery names the compiler of the receipt that it copies."""
import hashlib
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
DELIVERY = runpy.run_path(str(ROOT / "scripts/check-standard-helper-event-delivery.py"))


def receipt():
    def outcome(height, tags):
        events = []
        for tag in tags:
            payload = bytes([tag, height])
            events.append({"version": 1, "tag": tag, "payloadHex": payload.hex(), "payloadLength": len(payload),
                           "payloadSha256": hashlib.sha256(payload).hexdigest()})
        return {"height": height, "blockHash": str(height) * 64, "transactionId": f"{height + 2}" * 64,
                "events": events}

    return {"artifacts": {"logHelperSpend": {"compilerDigest": "c" * 64}},
            "receipts": {"contractAddress": "a" * 64,
                         **{name: outcome(height, tags) for height, (name, tags) in enumerate(
                             DELIVERY["ORDER"].items(), start=1)}}}


class CompilerDigestTests(unittest.TestCase):
    def setUp(self):
        self.receipt = receipt()
        self.delivery = DELIVERY["delivered"](json.dumps(self.receipt).encode())
        DELIVERY["check_delivery"](self.receipt, self.delivery)

    def refused(self, delivery, reason, source=None):
        with self.assertRaises(DELIVERY["ReplayError"]) as error:
            DELIVERY["check_delivery"](source or self.receipt, delivery)
        self.assertEqual(str(error.exception), reason)

    def test_the_delivery_copies_the_compiler_of_the_receipt(self):
        self.assertEqual(self.delivery["compilerDigest"], "c" * 64)

    def test_a_missing_or_different_compiler_digest_is_refused(self):
        without = {key: value for key, value in self.delivery.items() if key != "compilerDigest"}
        self.refused(without, "the record names no compiler digest")
        self.refused({**self.delivery, "compilerDigest": "d" * 64},
                     "the record names another compiler digest than its bundles")

    def test_a_receipt_without_a_compiler_digest_is_refused(self):
        source = receipt()
        del source["artifacts"]["logHelperSpend"]["compilerDigest"]
        self.refused(self.delivery, "the record names no compiler digest", source)

    def test_every_listed_mutation_is_refused(self):
        DELIVERY["check_mutations"](self.receipt, self.delivery)


if __name__ == "__main__":
    unittest.main()
