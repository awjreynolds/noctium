"""Check the closed public shape of named result host evidence."""
from pathlib import Path
import runpy
import json
from hashlib import sha256
from itertools import combinations
import sys
import unittest

from tests.test_sdk_pair_host_evidence import START, host_report

HERE = Path(__file__).resolve().parents[1] / "sdk/typescript/test"
sys.path.insert(0, str(HERE))
try:
    CHECK = runpy.run_path(str(HERE / "replay_pair_results.py"))
finally:
    sys.path.pop(0)


def sample(browser=False):
    report = host_report(100, browser)
    report.pop("recoveries")
    report.update(commits=1, resultChecked=True)
    if browser:
        report["workerRestarted"] = False
    for key, event in (("deployment", "Deploy"), ("call", "Call")):
        report[key]["contractStateSha256"] = CHECK["STATES"][event]
    return report


class NamedResults(unittest.TestCase):
    def test_valid_public_rows(self):
        for browser in (False, True):
            pair = CHECK["validate"](sample(browser), browser, START)
            self.assertEqual(set(pair["call"]), CHECK["AUDIT"]["FIELDS"])

    def test_single_commit_and_broadcast(self):
        for key in ("broadcasts", "commits"):
            for value in (True, 0, 2, "1"):
                with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                    CHECK["validate"](dict(sample(), **{key: value}), False, START)

    def test_result_required_and_private(self):
        for changes in ({"resultChecked": False}, {"resultChecked": 1}, {"result": {"amount": "14"}},
                        {"workerRestarted": True}, {"passed": 1}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                CHECK["validate"](dict(sample(True), **changes), True, START)

    def test_state_and_receipt_identity(self):
        for key, value in (("contractStateBytes", 1481), ("contractAddress", "e" * 64),
                           ("contractStateSha256", CHECK["STATES"]["Deploy"]),
                           ("privateResult", "14"), ("height", "1"),
                           ("transactionId", sample()["deployment"]["transactionId"])):
            report = sample()
            report["call"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                CHECK["validate"](report, False, START)

    def test_launcher_requires_uninterrupted_success(self):
        from unittest.mock import patch
        launch = runpy.run_path
        path = HERE.parents[1] / "web/tests/run-pair-result.py"
        for passed, restarted in ((True, False), (True, True), (False, False), (1, False), (True, 0)):
            result = {"passed": passed, "workerRestarted": restarted}
            with self.subTest(result=result), patch.object(sys, "argv", ["runner", "web", "provider", "endpoint",
                                                                         "parameters", "chrome"]), \
                    patch.object(runpy, "run_path", return_value={"qualify": lambda *args: result}), \
                    patch("builtins.print") as output:
                if passed is True and restarted is False:
                    launch(str(path), run_name="__main__")
                    output.assert_called_once()
                else:
                    with self.assertRaises(SystemExit):
                        launch(str(path), run_name="__main__")
                    output.assert_not_called()

    def test_retained_named_call(self):
        raw = (CHECK["ROOT"] / "docs/development/sdk-pair-results.json").read_bytes()
        self.assertEqual(sha256(raw).hexdigest(), "9062bc71a2f76bbfc909b805e2dd8c88884b7a28f8611efe668de3b81fae429d")
        record = json.loads(raw)
        self.assertIs(record["releaseCredit"], False)
        self.assertEqual(record["archiveSha256"], "13dec02e4a8d2db594d51184e1d692c0aed828787a98f86d476852daa0f0c20f")
        self.assertEqual(record["clientSha256"], "dca88ac833df87de73f2b266b46e8adc8dc44b34749791ada2a882cfc0978931")
        self.assertEqual(record["manifestSha256"], CHECK["MANIFEST"])
        self.assertEqual(record["bindingSha256"], CHECK["BINDING_SHA"])
        self.assertEqual(record["drivers"], {name: sha256(path.read_bytes()).hexdigest()
                                             for name, path in CHECK["DRIVERS"].items()})
        rows = []
        for name in ("node", "browser"):
            row = record[name]
            pair = CHECK["validate"](row["report"], name == "browser", row["start"])
            rows.extend(pair.values())
        self.assertNotEqual(rows[0]["contractAddress"], rows[2]["contractAddress"])
        for left, right in combinations(rows, 2):
            CHECK["AUDIT"]["distinct_receipts"](left, right)

    def test_recovery_requires_host_specific_restart_and_counts(self):
        for browser in (False, True):
            report = sample(browser)
            report.pop("commits")
            report["recoveries"] = 1 if browser else 2
            if browser:
                report["workerRestarted"] = True
            CHECK["validate"](report, browser, START, recovery=True)
            with self.assertRaises(ValueError):
                CHECK["validate"](report, browser, START)
            for changes in ({"recoveries": True}, {"recoveries": 2 if browser else 1},
                            {"workerRestarted": False}, {"broadcasts": 2}, {"commits": 1},
                            {"result": {"amount": "14"}}, {"resultChecked": False}):
                with self.subTest(browser=browser, changes=changes), self.assertRaises(ValueError):
                    CHECK["validate"](dict(report, **changes), browser, START, recovery=True)

    def test_retained_recovery_and_control(self):
        raw = (CHECK["ROOT"] / "docs/development/sdk-pair-result-recovery.json").read_bytes()
        self.assertEqual(sha256(raw).hexdigest(), "d46c3f3fca04fe5b37edcf22292720b9bde5b4f11a3e4acaec043676d1a3a748")
        records = json.loads(raw)
        self.assertEqual(set(records), {"uninterrupted", "recovery"})
        addresses, rows = set(), []
        for mode, record in records.items():
            recovery = mode == "recovery"
            if recovery:
                self.assertEqual(record["scenario"], "lost-submit-acknowledgement")
            else:
                self.assertNotIn("scenario", record)
            self.assertIs(record["releaseCredit"], False)
            self.assertEqual(record["archiveSha256"], "473f3e630e5d819748a069c552403c58a97f9801cb1ee1e77ecbb8ebd3427edb")
            self.assertEqual(record["manifestSha256"], CHECK["MANIFEST"])
            self.assertEqual(record["bindingSha256"], CHECK["BINDING_SHA"])
            sources = CHECK["RECOVERY_DRIVERS" if recovery else "DRIVERS"]
            self.assertEqual(record["drivers"], {name: sha256(path.read_bytes()).hexdigest()
                                                 for name, path in sources.items()})
            for host in ("node", "browser"):
                row = record[host]
                self.assertEqual(set(row), {"start", "report"})
                pair = CHECK["validate"](row["report"], host == "browser", row["start"], recovery=recovery)
                addresses.add(pair["deployment"]["contractAddress"])
                rows.extend(pair.values())
        self.assertEqual(len(addresses), 4)
        for left, right in combinations(rows, 2):
            CHECK["AUDIT"]["distinct_receipts"](left, right)
