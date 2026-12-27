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
        report = sample()
        CHECK["validate"](report, False, START)
        for key in ("broadcasts", "commits"):
            for value in (True, 0, 2, "1"):
                with self.subTest(key=key, value=value), self.assertRaisesRegex(ValueError, f"^wrong {key}$"):
                    CHECK["validate"](dict(report, **{key: value}), False, START)

    def test_result_required_and_private(self):
        report = sample(True)
        CHECK["validate"](report, True, START)
        for changes, reason in (({"resultChecked": False}, "unchecked named result"),
                                ({"resultChecked": 1}, "unchecked named result"),
                                ({"result": {"amount": "14"}}, "wrong result report"),
                                ({"workerRestarted": True}, "unexpected restart"),
                                ({"passed": 1}, "unexpected restart")):
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, f"^{reason}$"):
                CHECK["validate"](dict(report, **changes), True, START)

    def test_state_and_receipt_identity(self):
        for key, value, reason in (
            ("contractStateBytes", 1481, "state length"),
            ("contractAddress", "e" * 64, "call order"),
            ("contractStateSha256", CHECK["STATES"]["Deploy"], "invalid ScalarWitness finality evidence: state digest"),
            ("privateResult", "14", "receipt fields"),
            ("height", "1", "invalid ScalarWitness finality evidence: finalized block hash"),
            ("height", "18446744073709551615", "invalid ScalarWitness finality evidence: finalized block order"),
            ("transactionId", sample()["deployment"]["transactionId"], "invalid ScalarWitness finality evidence: reused transaction"),
        ):
            report = sample()
            CHECK["validate"](report, False, START)
            report["call"][key] = value
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, f"^{reason}$"):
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
                    with self.assertRaises(SystemExit) as stopped:
                        launch(str(path), run_name="__main__")
                    self.assertEqual(stopped.exception.code, "browser_worker_failed")
                    output.assert_not_called()

    def test_recovery_requires_host_specific_restart_and_counts(self):
        for browser in (False, True):
            report = sample(browser)
            report.pop("commits")
            report["recoveries"] = 1 if browser else 2
            if browser:
                report["workerRestarted"] = True
            CHECK["validate"](report, browser, START, recovery=True)
            CHECK["validate"](sample(browser), browser, START)
            with self.assertRaisesRegex(ValueError, "^wrong result report$"):
                CHECK["validate"](report, browser, START)
            for changes, reason in (
                ({"recoveries": True}, "wrong recoveries"),
                ({"recoveries": 2 if browser else 1}, "wrong recoveries"),
                ({"workerRestarted": False}, "unexpected restart" if browser else "wrong result report"),
                ({"broadcasts": 2}, "wrong broadcasts"), ({"commits": 1}, "wrong result report"),
                ({"result": {"amount": "14"}}, "wrong result report"),
                ({"resultChecked": False}, "unchecked named result"),
            ):
                with self.subTest(browser=browser, changes=changes), self.assertRaisesRegex(ValueError, f"^{reason}$"):
                    CHECK["validate"](dict(report, **changes), browser, START, recovery=True)


if __name__ == "__main__":
    unittest.main()
