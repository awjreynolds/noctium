"""Check the browser process report on synthetic receipts, without a ledger."""
import runpy
import unittest
from unittest.mock import patch

import replay_browser_process as process
import replay_browser_interruption as worker

RUNS = runpy.run_path(str(worker.ROOT / "tests/synthetic_scalar_runs.py"))
BUILD = {"buildSha256": {"archive": "a" * 64}, "toolVersions": {"chrome": "1.2.3.4"}}


class ProcessReport(unittest.TestCase):
    def setUp(self):
        self.rows, self.start = RUNS["continuation"]("process"), RUNS["start"]("process")

    def test_the_report_names_its_build_and_drivers(self):
        report = process.report(self.start, self.rows, worker.harness(), process.drivers(), BUILD)
        self.assertEqual({key: report[key] for key in BUILD}, BUILD)
        self.assertEqual((report["harnessSha256"], report["driverSha256"]), (worker.harness(), process.drivers()))
        self.assertIs(report["releaseApproved"], False)

    def test_receipts_before_the_start_are_refused(self):
        late = {"height": self.rows["deployment"]["height"], "blockHash": "1" * 64}
        with self.assertRaisesRegex(ValueError, "invalid ScalarWitness finality evidence: deployment before or at start$"):
            process.report(late, self.rows, {}, {}, BUILD)

    def test_flags_required_before_live_audit(self):
        rows = self.rows
        host = dict.fromkeys(process.FLAGS, True)
        host["followupReceipt"] = rows["secondCall"]
        pair = {key: rows[key] for key in ("deployment", "call")}
        with patch.object(process, "check_live_host", return_value=pair) as live:
            self.assertEqual(process.projection(b"op", host, {}), rows)
            live.assert_called_once_with(b"op", "browser", host, True, {}, worker.FINALITY["validate"])
            for key in process.FLAGS:
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "missing Chrome"):
                    process.projection(b"op", {**host, key: 1}, {})


if __name__ == "__main__":
    unittest.main()
