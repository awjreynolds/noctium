"""Offline checks for the SDK private counter finality report."""
import hashlib
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-counter-finality.py"))


def sample(browser=False):
    retained = runpy.run_path(str(ROOT / "tests/test_private_counter_finality.py"))["sample"]()

    def public_receipt(row):
        return {key: value for key, value in row.items()
                if key in CHECK["AUDIT"]["FIELDS"] | {"contractStateBytes"}}

    report = {"deployment": public_receipt(retained["deployment"]),
              "calls": [public_receipt(call["receipt"]) for call in retained["calls"]],
              "broadcasts": 2, "recoveries": 2}
    if browser:
        report.update(passed=True, workerRestarted=True)
    return report


class SdkCounterFinalityTest(unittest.TestCase):
    def assert_rejected(self, mutate, browser=False):
        report = sample(browser)
        mutate(report)
        with self.assertRaises(ValueError):
            CHECK["validate"](report, browser=browser)

    def test_retained_pair(self):
        path = ROOT / "docs/development/sdk-counter-finality.json"
        raw = path.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), "418c7a2bb03bd3987d1e48c2225c93d595735d18c9ef9e4427a49de5a1dd694b")
        report = json.loads(raw, object_pairs_hook=CHECK["AUDIT"]["unique"])
        CHECK["validate_pair"](report)
        # These historical receipts predate the addition of the map adapters.
        self.assertEqual(report["nodeDriverSha256"], "7b101ba0be07bdbdc1f66fba457d122fadc14eb4cb62627451edb501c6d3b0ee")
        self.assertEqual(report["browserDriverSha256"], "9224e561fda36038318b624b8baa3111c5fcbaccbd159887e2fe8917b8c5b87b")
        self.assertEqual(report["configSha256"], hashlib.sha256(
            (ROOT / "sdk/typescript/test/proof/counter-config.mjs").read_bytes()).hexdigest())
        with self.assertRaises(ValueError):
            CHECK["validate_pair"](report, mapped=True)

    def test_map_stage_binds_source_verifier_and_srs(self):
        from tempfile import TemporaryDirectory
        from unittest.mock import patch
        fixture = CHECK["MAP_FIXTURE"]
        build = {key: fixture[key] for key in ("k", "verifierSha256", "parametersSha256")}
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "tests/MapCounter.lean"
            source.parent.mkdir()
            source.write_bytes((ROOT / "tests/MapCounter.lean").read_bytes())
            compiled = root / "counter-compiled"
            plan = compiled / (CHECK["COUNTER"]["PINS"]["entrypoint"] + ".impact.json")
            def digest(path):
                if path == plan:
                    return fixture["planSha256"]
                return hashlib.sha256(path.read_bytes()).hexdigest()
            validate = CHECK["validate_map_inputs"]
            with patch.dict(validate.__globals__, ROOT=root, digest=digest):
                validate(build, compiled)
                for field in build:
                    with self.subTest(field=field), self.assertRaises(ValueError):
                        validate({**build, field: 7 if field == "k" else "0" * 64}, compiled)
                source.write_bytes(b"other counter")
                with self.assertRaises(ValueError):
                    validate(build, compiled)

    def test_retained_map_pair(self):
        raw = (ROOT / "docs/development/sdk-map-counter-finality.json").read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), "27311590344456dbaa685dd1f3e6800bfcc0d0c278d599568af09c10cb65d1ae")
        report = json.loads(raw, object_pairs_hook=CHECK["AUDIT"]["unique"])
        CHECK["validate_pair"](report, mapped=True)
        for field, source in (("nodeDriverSha256", "sdk/node/tests/private-counter-replay.mjs"),
                              ("browserDriverSha256", "sdk/web/tests/private-counter-replay.mjs")):
            self.assertEqual(hashlib.sha256((ROOT / source).read_bytes()).hexdigest(), report[field])
        self.assertEqual(hashlib.sha256((ROOT / "tests/MapCounter.lean").read_bytes()).hexdigest(),
                         report["mapFixture"]["sourceSha256"])
        with self.assertRaises(ValueError):
            CHECK["validate_pair"](report)
        for change in ({"releaseCredit": 0}, {"k": 7}, {"k": 8.0}, {"planSha256": "0" * 64},
                       {"verifierSha256": "0" * 64}, {"sourceSha256": "0" * 64}, {"unreviewed": True}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                CHECK["validate_pair"]({**report, "mapFixture": {**report["mapFixture"], **change}}, mapped=True)
        for name in ("node", "browser"):
            host = report[name]
            with self.assertRaises(ValueError):
                CHECK["validate_pair"]({**report, name: {**host, "recoveries": 1}}, mapped=True)

    def test_map_snapshots_are_distinct_and_exact(self):
        for browser in (False, True):
            report = sample(browser)
            rows = [report["deployment"], *report["calls"]]
            for row, (pin, length) in zip(rows, CHECK["MAP_STATES"], strict=True):
                row.update(contractStateSha256=pin, contractStateBytes=length)
            self.assertEqual(CHECK["validate"](report, browser, mapped=True), rows)
            with self.assertRaises(ValueError):
                CHECK["validate"](report, browser)
            for i, row in enumerate(rows):
                for key in ("contractStateSha256", "contractStateBytes"):
                    saved = row[key]
                    row[key] = rows[i - 1][key]
                    with self.subTest(i=i, key=key), self.assertRaises(ValueError):
                        CHECK["validate"](report, browser, mapped=True)
                    row[key] = saved
                size = row.pop("contractStateBytes")
                with self.assertRaises(ValueError):
                    CHECK["validate"](report, browser, mapped=True)
                row["contractStateBytes"] = size

    def test_rejects_reused_deployment_or_transaction_across_hosts(self):
        path = ROOT / "docs/development/sdk-counter-finality.json"
        for key in ("contractAddress", "transactionId", "extrinsicHash"):
            report = json.loads(path.read_bytes())
            with self.subTest(key=key), self.assertRaises(ValueError):
                browser = report["browser"]
                rows = [browser["deployment"], *browser["calls"]]
                for row in rows if key == "contractAddress" else rows[:1]:
                    row[key] = report["node"]["deployment"][key]
                CHECK["validate_pair"](report)

    def test_accepts_ordered_node_receipts(self):
        report = sample()
        rows = CHECK["validate"](report)
        self.assertEqual(rows, [report["deployment"], *report["calls"]])

    def test_accepts_browser_receipts_only_with_restart_verdict(self):
        report = sample(browser=True)
        self.assertEqual(CHECK["validate"](report, browser=True),
                         [report["deployment"], *report["calls"]])

    def test_accepts_receipts_without_optional_state_size(self):
        report = sample()
        for row in [report["deployment"], *report["calls"]]:
            row.pop("contractStateBytes")
        self.assertEqual(CHECK["validate"](report), [report["deployment"], *report["calls"]])
        with self.assertRaises(ValueError):
            CHECK["validate"](sample(), browser=True)

    def test_rejects_wrong_counts_and_boolean_counts(self):
        for key, value in (("broadcasts", 1), ("recoveries", 1),
                           ("broadcasts", True), ("recoveries", False)):
            self.assert_rejected(lambda report, key=key, value=value: report.__setitem__(key, value))

    def test_rejects_receipt_order_identity_and_state_changes(self):
        self.assert_rejected(lambda report: report["calls"].reverse())
        self.assert_rejected(lambda report: report["calls"][1].__setitem__("contractAddress", "f" * 64))
        self.assert_rejected(lambda report: report["calls"][1].__setitem__(
            "transactionId", report["calls"][0]["transactionId"]))
        self.assert_rejected(lambda report: report["calls"][1].__setitem__(
            "contractStateSha256", report["calls"][0]["contractStateSha256"]))
        self.assert_rejected(lambda report: report["calls"][1].__setitem__("height", "5"))

    def test_rejects_malformed_receipt_shapes_and_counts(self):
        self.assert_rejected(lambda report: report["calls"][0].update(witness="secret"))
        self.assert_rejected(lambda report: report["calls"][0].pop("transactionId"))
        self.assert_rejected(lambda report: report["calls"][0].__setitem__("contractStateBytes", 1483))
        self.assert_rejected(lambda report: report["calls"][0].__setitem__("extrinsicIndex", True))
        self.assert_rejected(lambda report: report.__setitem__("privateJournal", {"secret": 1}))

    def test_rejects_extra_fields_and_invalid_browser_flags(self):
        self.assert_rejected(lambda report: report.__setitem__("entrypoint", "Other.advance"))
        self.assert_rejected(lambda report: report.__setitem__("manifestSha256", "0" * 64))
        self.assert_rejected(lambda report: report.update(passed=False), browser=True)
        self.assert_rejected(lambda report: report.update(workerRestarted=1), browser=True)
        self.assert_rejected(lambda report: report.update(callbacks=[]), browser=True)


if __name__ == "__main__":
    unittest.main()
