"""Offline checks for ConstructorPreflight inspection finality."""
import hashlib
import json
import runpy
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-initializer-finality.py"))
INITIALIZER = runpy.run_path(str(ROOT / "tests/test_sdk_initializer_finality.py"))
SAMPLE = INITIALIZER["sample"]
RECEIPT = INITIALIZER["RECEIPT"]


def sample():
    report = SAMPLE()
    report["operation"] = "ConstructorPreflight.inspect"
    deployments = []
    for index, entry in enumerate(report["deployments"]):
        deploy = RECEIPT("Deploy", 1 + 6 * index, entry["receipt"]["contractAddress"])
        del deploy["intentId"]
        deploy["contractStateBytes"], deploy["contractStateSha256"] = CHECK["STATES"][entry["seedValue"]]
        call = RECEIPT("Call", 4 + 6 * index, deploy["contractAddress"])
        del call["intentId"]
        call["contractStateBytes"], call["contractStateSha256"] = CHECK["SPENT"][entry["seedValue"]]
        deployments.append({"seedValue": entry["seedValue"], "receipt": deploy, "call": call})
    report["deployments"] = deployments
    return report


class InspectionFinality(unittest.TestCase):
    def reject(self, change):
        report = sample()
        change(report)
        with self.assertRaises(ValueError):
            CHECK["validate"](report, inspect=True)

    def test_retained_inspections(self):
        raw = (ROOT / "docs/development/sdk-inspection-finality.json").read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), "3075d31309a7c2c6d7542d5e1bd9b858affa9eb4c8ebd705fd4ea1c3c31f12f4")
        report = json.loads(raw, object_pairs_hook=CHECK["AUDIT"]["unique"])
        self.assertEqual(len(CHECK["validate"](report, inspect=True)), 6)
        with self.assertRaises(ValueError):
            CHECK["validate"](report)

    def test_checked_actions(self):
        report = sample()
        rows = CHECK["validate"](report, inspect=True)
        self.assertEqual([(r["event"], r["height"]) for r in rows],
                         list(zip(["Deploy", "Call"] * 3, ("2", "5", "8", "11", "14", "17"), strict=True)))

    def test_exact_inventory_and_fields(self):
        self.reject(lambda r: r["deployments"].reverse())
        self.reject(lambda r: r["deployments"].pop())
        self.reject(lambda r: r["deployments"][0].update(extra=True))
        self.reject(lambda r: r["deployments"][0]["call"].update(extra=True))
        self.reject(lambda r: r["deployments"][0].update(seedValue=19))

    def test_state_and_identity_binding(self):
        self.reject(lambda r: r["deployments"][0]["call"].update(contractStateSha256="0" * 64))
        self.reject(lambda r: r["deployments"][0]["call"].update(contractStateBytes=1))
        self.reject(lambda r: r["deployments"][0]["call"].update(contractAddress="f" * 64))
        self.reject(lambda r: r["deployments"][0]["call"].update(height=r["deployments"][0]["receipt"]["height"]))
        self.reject(lambda r: r["deployments"][0]["call"].update(transactionId=r["deployments"][0]["receipt"]["transactionId"]))

    def test_inspection_requires_a_call_and_the_correct_mode(self):
        self.reject(lambda r: r["deployments"][0].pop("call"))
        self.reject(lambda r: r.update(operation="ConstructorPreflight.constructor"))
        self.reject(lambda r: r["deployments"][0]["call"].update(event="Deploy"))
        self.reject(lambda r: r["deployments"][0]["call"].update(contractStateBytes=1528.0))
        with self.assertRaises(ValueError):
            CHECK["validate"](sample())

    def test_call_must_finalize_before_next_deployment(self):
        self.reject(lambda r: r["deployments"][0]["call"].update(finalizedHeight="8"))
        self.reject(lambda r: r["deployments"][0]["call"].update(height="3"))

    def test_distinct_cross_seed_transactions(self):
        for field in ("transactionId", "extrinsicHash", "blockHash", "finalizedHash"):
            with self.subTest(field=field):
                self.reject(lambda r: r["deployments"][2]["call"].update(
                    {field: r["deployments"][0]["receipt"][field]}))

    def test_cross_seed_state(self):
        self.reject(lambda r: r["deployments"][1]["call"].update(
            contractStateSha256=CHECK["SPENT"]["0"][1]))


if __name__ == "__main__":
    unittest.main()
