"""Check public counterexample selection without running either compiler."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import subprocess
import unittest
from unittest.mock import patch

CHECK = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                          "scripts/proofs/check-mint-sequence.py"))


class MintSequenceTest(unittest.TestCase):
    def setUp(self):
        self.rows = json.loads(CHECK["POLICY"].read_bytes())["steps"]
        self.source = deepcopy(self.rows)
        self.native = deepcopy(self.rows)

    def failure(self):
        with self.assertRaises(CHECK["Failure"]) as error:
            CHECK["compare_traces"](self.rows, self.source, self.native)
        return error.exception.report

    def test_earliest_call_precedes_boundary_order(self):
        for field, value in (("accepted", not self.rows[-1]["accepted"]), ("supply", "19")):
            with self.subTest(field=field):
                self.source[-1] = {**self.rows[-1], field: value}
                report = self.failure()
                self.assertEqual((report["boundary"], report["step"], report["field"]),
                                 ("source", 5, field))
        self.native[1]["accepted"] = True
        report = self.failure()
        self.assertEqual((report["boundary"], report["step"]), ("native", 2))
        self.assertEqual(report["expectedPrefix"], self.rows[:2])
        self.source[1]["epoch"] = 2
        self.assertEqual(self.failure()["boundary"], "source")

    def test_later_trace_length_does_not_mask_earlier_divergence(self):
        self.source.pop()
        self.native[1]["amount"] = "unapproved input"
        self.assertEqual(self.failure(), {
            "status": "failed", "classification": "input-order", "boundary": "native",
            "step": 2, "field": "amount", "expectedPrefix": self.rows[:2],
        })

        self.source[0]["supply"] = "unapproved observation"
        self.assertEqual(self.failure(), {
            "status": "failed", "classification": "observation", "boundary": "source",
            "step": 1, "field": "supply", "expectedPrefix": self.rows[:1],
        })

    def test_length_failure_reports_first_unmatched_step(self):
        for trace, step in ((self.rows[:-1], len(self.rows)),
                            (self.rows + ["unapproved extra row"], len(self.rows) + 1)):
            with self.subTest(step=step):
                self.native = trace
                self.assertEqual(self.failure(), {
                    "status": "failed", "classification": "infrastructure", "boundary": "native",
                    "step": step, "field": "traceLength",
                })

    def test_failed_subprocess_redacts_command_and_streams(self):
        failure = subprocess.CalledProcessError(
            1, ["unapproved argument"], output="unapproved stdout", stderr="unapproved stderr",
        )
        with patch.object(subprocess, "run", side_effect=failure):
            with self.assertRaises(CHECK["Failure"]) as error:
                CHECK["run"]("native", failure.cmd, {"ENV": "unapproved setting"})
        self.assertEqual(error.exception.report, {
            "status": "failed", "classification": "infrastructure", "boundary": "native",
        })

    def test_rejection_before_first_write(self):
        self.native[0].update(accepted=False, supply="0", epoch=None, memos=None)
        report = self.failure()
        self.assertEqual((report["classification"], report["field"], report["step"]),
                         ("observation", "accepted", 1))

    def test_no_provider_data_in_reports(self):
        self.native[0]["unapproved"] = "private payload"
        report = self.failure()
        self.assertEqual(report["field"], "schema")
        self.assertNotIn("private payload", json.dumps(report))
        self.native[0] = dict(self.rows[0], amount="private payload")
        report = self.failure()
        self.assertEqual(report["classification"], "input-order")
        self.assertNotIn("private payload", json.dumps(report))

    def test_missing_call_and_malformed_flag(self):
        self.native.pop()
        self.assertEqual(self.failure()["field"], "traceLength")
        self.native = deepcopy(self.rows)
        self.native[0]["accepted"] = 1
        self.assertEqual(self.failure()["classification"], "infrastructure")


if __name__ == "__main__":
    unittest.main()
