"""Test the session record checker. Every value here is invented for the test."""

import copy
from pathlib import Path
import runpy
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
RESULTS = runpy.run_path(str(HERE / "results.py"))
TEMPLATE = HERE.parents[1] / "docs/guide/exercises/results-template.json"
DIGEST = "0" * 64


def session():
    completed = {
        "exercise": "claim-property",
        "participant": "A",
        "peopleOnAttempt": 1,
        "outsideCompilerTeam": True,
        "leanExperience": "some",
        "outcome": "completed",
        "stopReason": None,
        "organiserHints": 0,
        "engineeringMinutes": 90,
        "coldCheckSeconds": 100.5,
        "incrementalCheckSeconds": 2.5,
        "coldReplayPassed": True,
        "diagnosis": "test text",
        "artifactSha256": None,
        "diagnosticsSeen": 1,
        "unusableDiagnostics": [
            {"command": "test text", "diagnostic": "test text", "problem": "test text"}
        ],
    }
    contract = completed | {
        "exercise": "voucher-operation",
        "diagnosis": None,
        "artifactSha256": {"Voucher.redeem.zkir": DIGEST, "Voucher.redeem.impact.json": DIGEST},
    }
    stopped = completed | {
        "exercise": "registry-property",
        "participant": "B",
        "outcome": "stopped",
        "stopReason": "test text",
        "coldCheckSeconds": None,
        "incrementalCheckSeconds": None,
        "coldReplayPassed": None,
        "diagnosis": None,
    }
    return {
        "schemaVersion": 1,
        "date": "2026-01-01",
        "commit": "0" * 40,
        "attemptsStarted": 3,
        "attempts": [completed, contract, stopped],
    }


class ResultsTest(unittest.TestCase):
    def rejects(self, expected, change):
        record = copy.deepcopy(session())
        change(record)
        with self.assertRaisesRegex(ValueError, expected):
            RESULTS["validate"](record)

    def test_accepts_completed_and_stopped_attempts(self):
        RESULTS["validate"](session())

    def test_unfilled_template_is_not_a_record(self):
        run = subprocess.run(
            [sys.executable, "-B", str(HERE / "results.py"), str(TEMPLATE)],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("session.date: expected the session date", run.stderr)

    def test_template_has_the_checked_fields(self):
        template = RESULTS["strict_json"](TEMPLATE.read_bytes(), "template")
        self.assertEqual(template.keys(), RESULTS["SESSION"].keys())
        self.assertEqual(template["attempts"][0].keys(), RESULTS["ATTEMPT"].keys())

    def test_every_started_attempt_is_recorded(self):
        self.rejects("record every attempt", lambda record: record["attempts"].pop())

    def test_completed_attempt_needs_a_passing_cold_replay(self):
        for value, expected in ((None, "needs this"), (False, "failed cold replay")):
            self.rejects(
                expected, lambda record, v=value: record["attempts"][0].update(coldReplayPassed=v)
            )

    def test_completed_attempt_needs_its_measurements(self):
        for name in ("coldCheckSeconds", "incrementalCheckSeconds"):
            self.rejects(
                f"{name}: a completed",
                lambda record, n=name: record["attempts"][0].update({n: None}),
            )

    def test_property_exercise_needs_a_diagnosis(self):
        self.rejects("needs one", lambda record: record["attempts"][0].update(diagnosis=None))

    def test_contract_exercise_needs_both_digests(self):
        self.rejects(
            "Voucher.redeem.impact.json",
            lambda record: record["attempts"][1]["artifactSha256"].pop(
                "Voucher.redeem.impact.json"
            ),
        )

    def test_stopped_attempt_needs_a_reason(self):
        self.rejects("say why", lambda record: record["attempts"][2].update(stopReason=None))

    def test_names_and_other_fields_are_refused(self):
        self.rejects("never a name", lambda record: record["attempts"][0].update(participant="Ann"))
        self.rejects("expected exactly", lambda record: record["attempts"][0].update(email="x"))

    def test_malformed_values_are_refused(self):
        for name, value in (
            ("engineeringMinutes", True),
            ("engineeringMinutes", 0),
            ("organiserHints", -1),
            ("exercise", "other"),
            ("unusableDiagnostics", [{}]),
        ):
            self.rejects(name, lambda record, n=name, v=value: record["attempts"][0].update({n: v}))
        self.rejects("session.date", lambda record: record.update(date="2999-01-01"))
        self.rejects(
            "more unusable", lambda record: record["attempts"][0].update(diagnosticsSeen=0)
        )
        self.rejects(
            "two records",
            lambda record: record["attempts"][2].update(exercise="claim-property", participant="A"),
        )


if __name__ == "__main__":
    unittest.main()
