import json
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import random_contracts as random


class FailureKinds(unittest.TestCase):
    def test_same_kind_with_other_numbers_and_entries(self):
        first = "call 1 Subject.e0: outputs"
        second = "call 12 Subject.e1: outputs"
        self.assertEqual(random.kind_of(first), random.kind_of(second))
        self.assertNotEqual(random.kind_of(first), random.kind_of("call 1 Subject.e0: refusal"))

    def test_position_of_a_compiler_message_is_left_out(self):
        self.assertEqual(
            random.kind_of("Subject.lean:5:1: held"), random.kind_of("Subject.lean:44:3: held")
        )

    def test_each_stage(self):
        invariant = "Subject.lean:1:2: native producer invariant: output 3 differs"
        limit = (
            "Subject.lean:1:2: native producer invariant: native producer resource limit exceeded"
        )
        cases = [
            ({"stage": "crash", "messages": ["Lean ended with exit code -11"]}, "crash: "),
            ({"stage": "harness", "messages": ["no record"]}, "harness: "),
            ({"stage": "backend", "messages": [invariant]}, "own check: "),
            ({"stage": "backend", "messages": [limit]}, None),
            ({"stage": "frontend", "messages": ["unknown name"]}, None),
            ({"stage": "judge", "verdict": "differ", "kind": "outputs"}, "judge: outputs"),
            ({"stage": "judge", "verdict": "agree"}, None),
            ({"stage": "judge", "verdict": "no accepted call"}, None),
        ]
        for result, start in cases:
            with self.subTest(result=result):
                found = random.failure(result)
                self.assertTrue(found is None if start is None else found.startswith(start))


class Judge(unittest.TestCase):
    REPORT = """PASS compiled circuit replay (3 calls). No proof or ledger run.
Changed values, as a dishonest prover could send them:
  Subject.e0: 80 different changes to 1 accepted calls, 61 refused by the circuit (90 trials)
    accepted by the circuit, refused by the ledger: a0 (3), f0 (4, with others 2)
"""

    def test_counts_of_changes(self):
        self.assertEqual(
            random.changes(self.REPORT),
            {"tried": 80, "refused": 61, "accepted by the circuit, refused by the ledger": 7},
        )

    def judged(self, answers, refused):
        with (
            patch.object(random, "products", return_value=({}, {})),
            patch.object(random, "replay", side_effect=answers),
            patch.object(Path, "read_text", side_effect=['[{"n": 1}]', json.dumps(refused)]),
        ):
            return random.judge({"stage": "judge"}, Path("nowhere"))

    def test_refusal_in_the_host_agrees_and_acceptance_differs(self):
        host = (["call 1 Subject.e0: preparation failed: unsigned subtraction underflow."], {})
        accepted = (["call 1 Subject.e0: refusal"], {})
        self.assertEqual(self.judged([([], {}), host], [{}])["verdict"], "agree")
        self.assertEqual(self.judged([([], {}), accepted], [{}])["verdict"], "differ")
        early = (["call 1 Subject.e0: inputs"], {})
        self.assertEqual(self.judged([([], {}), early], [{}])["verdict"], "agree")
        self.assertEqual(self.judged([early], [])["verdict"], "differ")
        self.assertEqual(
            self.judged([([], {}), ([], {})], [{}])["direct"], {"circuit": 1, "host": 0}
        )

    def test_preparation_failure_of_an_accepted_call_differs(self):
        host = (["call 1 Subject.e0: preparation failed: unsigned subtraction underflow."], {})
        self.assertEqual(self.judged([host], [])["verdict"], "differ")


class Shrinking(unittest.TestCase):
    def test_finds_the_smallest_choices_that_still_fail(self):
        def run_jobs(env, jobs, workers, size, fault):
            return [
                {
                    "stage": "judge",
                    "choices": job["choices"],
                    "kind": "outputs",
                    "verdict": "differ"
                    if 7 in job["choices"] and sum(job["choices"]) > 9
                    else "agree",
                }
                for job in jobs
            ]

        start = {
            "stage": "judge",
            "verdict": "differ",
            "kind": "outputs",
            "choices": [4, 9, 7, 0, 3, 8, 8, 1],
        }
        with patch.object(random, "run_jobs", side_effect=run_jobs):
            self.assertEqual(random.shrink({}, start), [3, 7])

    def test_other_failures_are_no_progress(self):
        def run_jobs(env, jobs, workers, size, fault):
            return [
                {"stage": "judge", "choices": job["choices"], "kind": "state", "verdict": "differ"}
                for job in jobs
            ]

        start = {"stage": "judge", "verdict": "differ", "kind": "outputs", "choices": [2, 5]}
        with patch.object(random, "run_jobs", side_effect=run_jobs):
            self.assertEqual(random.shrink({}, start), [2, 5])


class Crashes(unittest.TestCase):
    def test_a_crash_belongs_to_the_job_without_a_result(self):
        import tempfile

        jobs = [{"name": name} for name in ("a", "b", "c")]
        runs = []

        def command(env, module, text):
            directory = Path(json.loads(text.split(" ", 2)[2]))
            names = [job["name"] for job in json.loads((directory / "jobs.json").read_text())]
            runs.append(names)
            done = [name for name in names if name != "b"] if "b" not in names else ["a"]
            (directory / "results.jsonl").write_text(
                "".join(json.dumps({"name": name, "stage": "judge"}) + "\n" for name in done)
            )
            return type(
                "Run", (), {"returncode": -11 if "b" in names else 0, "stdout": "", "stderr": ""}
            )

        with (
            tempfile.TemporaryDirectory() as root,
            patch.object(random, "command", side_effect=command),
        ):
            results = random.compile_jobs({}, jobs, Path(root) / "part")
        self.assertEqual([row["stage"] for row in results], ["judge", "crash", "judge"])
        self.assertEqual(runs, [["a", "b", "c"], ["c"]])


if __name__ == "__main__":
    unittest.main()
