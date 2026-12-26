"""Check the closed public shape of named result host evidence."""
from pathlib import Path
import runpy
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


if __name__ == "__main__":
    unittest.main()
