"""Check the linked escrow comparison without building or running either producer."""

from copy import deepcopy
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/proofs/check-linked-escrow-sequence.py"
CHECK = runpy.run_path(str(SCRIPT))


class LinkedEscrowSequenceTest(unittest.TestCase):
    def setUp(self):
        fixture = CHECK["FIXTURE"]
        self.rows = json.loads(fixture.read_bytes())["steps"]
        self.fixture = fixture
        parent = SCRIPT.parents[2] / "build/experiments"
        parent.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="linked-escrow-sequence.", dir=parent)
        self.addCleanup(directory.cleanup)
        self.paths = {name: Path(directory.name) / f"{name}.json" for name in
                      ("source", "decoded", "reduced-source", "reduced-decoded")}
        for name in self.paths:
            self.write(name, self.rows[1:] if name.startswith("reduced-") else self.rows)

    def write(self, name, rows):
        self.paths[name].write_text(json.dumps(rows))

    def review(self):
        return CHECK["review"](
            self.fixture,
            tuple((name, self.paths[name]) for name in ("source", "decoded")),
            tuple((name, self.paths[name]) for name in ("reduced-source", "reduced-decoded")),
        )

    def failure(self):
        with self.assertRaises(CHECK["Failure"]) as error:
            self.review()
        return error.exception.report

    def test_reproduces_the_reduced_retry_counterexample(self):
        report = self.review()
        self.assertEqual(report["status"], "passed")
        self.assertEqual((report["checkedSteps"], report["checkedReducedSteps"]), (3, 2))
        self.assertEqual(report["fixtureSha256"], CHECK["PIN"])
        self.assertEqual(report["retryControl"], {
            "case": "accept-retry", "firstStep": 3, "field": "accepted",
            "reducedFirstStep": 2, "reducedExpectedPrefix": self.rows[1:],
        })

        decoded = deepcopy(self.rows)
        decoded[2]["credited"] = 84
        self.write("decoded", decoded)
        self.assertEqual(self.failure(), {
            "status": "failed", "classification": "observation", "boundary": "decoded",
            "step": 3, "field": "credited", "expectedPrefix": self.rows,
        })

    def test_earlier_mismatch_takes_precedence_over_later_missing_row(self):
        self.write("source", self.rows[:2])
        decoded = deepcopy(self.rows)
        decoded[1]["payee"] = 999999
        self.write("decoded", decoded)
        self.assertEqual(self.failure(), {
            "status": "failed", "classification": "observation", "boundary": "decoded",
            "step": 2, "field": "payee", "expectedPrefix": self.rows[:2],
        })
        self.write("decoded", self.rows)
        self.assertEqual(self.failure(), {
            "status": "failed", "classification": "infrastructure", "boundary": "source",
            "step": 3, "field": "traceLength",
        })

    def test_rejects_malformed_traces_without_producer_values(self):
        for field, value, failure_field in (
            ("accepted", 1, "accepted"),
            ("credited", -1, "credited"),
            ("privateTrace", "unapproved payload", "schema"),
        ):
            with self.subTest(field=field):
                rows = deepcopy(self.rows)
                rows[0][field] = value
                self.write("decoded", rows)
                self.assertEqual(self.failure(), {
                    "status": "failed", "classification": "infrastructure", "boundary": "decoded",
                    "step": 1, "field": failure_field,
                })
        for malformed in (b'[{"accepted":"unapproved payload","accepted":false}]', b"[" * 1500, b"\xff"):
            self.paths["decoded"].write_bytes(malformed)
            self.assertEqual(self.failure(), {
                "status": "failed", "classification": "infrastructure", "boundary": "decoded",
            })

    def test_requires_a_separate_two_step_projection(self):
        self.write("reduced-source", self.rows)
        self.assertEqual(self.failure(), {
            "status": "failed", "classification": "observation", "boundary": "reduced-source",
            "step": 1, "field": "accepted", "expectedPrefix": self.rows[1:2],
        })

    def test_fixture_bytes_are_independently_pinned(self):
        self.fixture = self.paths["source"].with_name("changed-fixture.json")
        self.fixture.write_bytes(CHECK["FIXTURE"].read_bytes() + b"\n")
        self.assertEqual(self.failure(), {
            "status": "failed", "classification": "policy-change", "boundary": "fixture",
        })

    def test_cli_flags_accepting_a_retry_on_the_reduced_sequence(self):
        reduced = deepcopy(self.rows[1:])
        reduced[-1]["accepted"] = True
        self.write("reduced-decoded", reduced)
        args = [sys.executable, "-B", str(SCRIPT)]
        for name, path in self.paths.items():
            args.extend((f"--{name}-trace", str(path)))
        result = subprocess.run(args, capture_output=True, text=True)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stderr, "")
        self.assertEqual(json.loads(result.stdout), {
            "status": "failed", "classification": "observation", "boundary": "reduced-decoded",
            "step": 2, "field": "accepted", "expectedPrefix": self.rows[1:],
        })


if __name__ == "__main__":
    unittest.main()
