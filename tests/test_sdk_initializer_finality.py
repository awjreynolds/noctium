"""Offline checks for funded ConstructorPreflight deployments."""
import hashlib
import json
from pathlib import Path
import subprocess
import runpy
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-initializer-finality.py"))
GENESIS = CHECK["AUDIT"]["GENESIS"]
RECEIPT = runpy.run_path(str(ROOT / "tests/test_private_counter_finality.py"))["receipt"]


def sample():
    rows = []
    for index, case in enumerate(CHECK["pinned_actions"]()["cases"]):
        seed = case["seedValue"]
        receipt = RECEIPT("Deploy", 3 * index + 1, case["contractAddress"])
        del receipt["intentId"]
        receipt["contractStateBytes"], receipt["contractStateSha256"] = CHECK["STATES"][seed]
        rows.append({"seedValue": seed, "receipt": receipt})
    return {"operation": "ConstructorPreflight.constructor", "deploymentEvidenceSha256": CHECK["DEPLOYMENT_PIN"],
            "genesis": GENESIS, "releaseCredit": False, "start": {"height": "0", "blockHash": GENESIS},
            "deployments": rows}


class InitializerFinality(unittest.TestCase):
    def reject(self, change):
        report = sample()
        change(report)
        with self.assertRaises(ValueError):
            CHECK["validate"](report)

    def test_checked_actions(self):
        report = sample()
        rows = CHECK["validate"](report)
        self.assertEqual(rows, [entry["receipt"] for entry in report["deployments"]])
        self.assertEqual([row["seedValue"] for row in report["deployments"]], ["0", "19", "65535"])

    def test_retained_deployments(self):
        path = ROOT / "docs/development/sdk-initializer-finality.json"
        raw = path.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), "842ed0c95e24887103d156d1ebff17088c054503dd2c50fce668998781d31399")
        report = json.loads(raw, object_pairs_hook=CHECK["AUDIT"]["unique"])
        self.assertEqual(len(CHECK["validate"](report)), 3)

    def test_exact_rust_selection(self):
        name = "sdk_initializer_action_preflight"
        result = subprocess.CompletedProcess([], 0, stdout=f"test {name} ... ok\n")
        with patch.object(subprocess, "run", return_value=result):
            CHECK["run_test"](name, {})
            for output in ("running 0 tests", "test another ... ok", f"test {name} ... ignored"):
                result.stdout = output
                with self.subTest(output=output), self.assertRaises(ValueError):
                    CHECK["run_test"](name, {})

    def test_policy(self):
        for key, value in (("releaseCredit", True), ("releaseCredit", 0), ("operation", "ConstructorPreflight.inspect"),
                           ("deploymentEvidenceSha256", "0" * 64), ("genesis", "1" * 64), ("journal", {})):
            with self.subTest(key=key, value=value):
                self.reject(lambda report: report.update({key: value}))

    def test_exact_inventory(self):
        self.reject(lambda r: r.update(deployments={}))
        self.reject(lambda r: r["deployments"].pop())
        self.reject(lambda r: r["deployments"].append(r["deployments"][0]))
        self.reject(lambda r: r["deployments"].reverse())
        self.reject(lambda r: r["deployments"][0].update(seedValue=0))
        self.reject(lambda r: r["deployments"][1].update(seedValue="019"))
        self.reject(lambda r: r["deployments"][2].update(wallet="private"))

    def test_receipt_binding(self):
        for key, value in (("contractAddress", "f" * 64), ("event", "Call"),
                           ("contractStateSha256", CHECK["STATES"]["0"][1]),
                           ("contractStateBytes", 1520), ("contractStateBytes", 1528.0),
                           ("height", "3"), ("height", "05"), ("extrinsicIndex", False), ("body", [])):
            with self.subTest(key=key, value=value):
                self.reject(lambda r: r["deployments"][1]["receipt"].update({key: value}))

    def test_no_reused_identity(self):
        for key in ("transactionId", "extrinsicHash", "blockHash", "finalizedHash"):
            with self.subTest(key=key):
                self.reject(lambda r: r["deployments"][2]["receipt"].update(
                    {key: r["deployments"][0]["receipt"][key]}))

    def test_start(self):
        self.reject(lambda r: r.update(start={"height": "2", "blockHash": "a" * 64}))
        self.reject(lambda r: r["start"].update(blockHash="b" * 64))
        self.reject(lambda r: r.update(start={"height": "1", "blockHash": r["deployments"][2]["receipt"]["blockHash"]}))


if __name__ == "__main__":
    unittest.main()
