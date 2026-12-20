"""A composed call has two state witnesses for one inclusion."""
import copy
import unittest

from tests.test_sdk_pair_finality import CHECK, digest, sample


class ComposedReceipt(unittest.TestCase):
    def setUp(self):
        self.report, self.source = sample()
        entries = self.report["deployments"]
        entries.pop(0)
        arguments, caller = (item["receipt"] for item in entries)
        self.report.update(
            call={**caller, "event": "Call", "transactionId": digest(201), "intentId": digest(202),
                  "blockHash": digest(203), "finalizedHash": digest(204), "height": "9",
                  "finalizedHeight": "10", "extrinsicHash": digest(205)},
            callee={"contractAddress": arguments["contractAddress"], "contractStateBytes": 1482,
                    "contractStateSha256": digest(206)},
            result={"total": "14", "route": arguments["contractAddress"]},
        )

    def validate(self, report):
        return CHECK["validate"](report, self.source, composed=True)

    def test_one_inclusion_two_addresses(self):
        first, second, primary, secondary = self.validate(self.report)
        self.assertEqual(primary, self.report["call"])
        self.assertEqual(secondary, {**primary, **self.report["callee"]})
        self.assertEqual((primary["contractAddress"], secondary["contractAddress"]),
                         (second["contractAddress"], first["contractAddress"]))
        with self.assertRaises(ValueError):
            CHECK["validate"](self.report, self.source)

    def test_crossed_calls(self):
        arguments, caller = (entry["receipt"] for entry in self.report["deployments"])
        for field, changes in (
            ("call", {"contractAddress": arguments["contractAddress"], "contractStateBytes": 1,
                      "contractStateSha256": digest(500), "event": "Deploy", "height": "8",
                      "transactionId": arguments["transactionId"], "intentId": caller["intentId"],
                      "extrinsicHash": caller["extrinsicHash"], "blockHash": caller["finalizedHash"]}),
            ("callee", {"contractAddress": caller["contractAddress"], "contractStateBytes": True,
                        "contractStateSha256": arguments["contractStateSha256"], "transactionId": digest(207)}),
            ("result", {"route": caller["contractAddress"], "total": "0"}),
        ):
            for key, value in changes.items():
                with self.subTest(field=field, key=key), self.assertRaises(ValueError):
                    changed = copy.deepcopy(self.report)
                    changed[field][key] = value
                    self.validate(changed)

    def test_incomplete_composition(self):
        for key in ("result", "call", "callee"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.validate({k: v for k, v in self.report.items() if k != key})
        self.report["deployments"].reverse()
        with self.assertRaises(ValueError):
            self.validate(self.report)
