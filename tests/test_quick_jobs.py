"""Check that the required job of a pull request stands for every part of it."""
import io
import json
import os
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ".github/workflows/ci.yml"
QUERY = "puts JSON.generate(YAML.safe_load(File.read(ARGV[0]), aliases: true).fetch('jobs'))"
TIME = runpy.run_path(str(ROOT / "scripts/job_time.py"))


class QuickJobs(unittest.TestCase):
    def setUp(self):
        self.jobs = json.loads(subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e", QUERY, WORKFLOW], cwd=ROOT))
        self.last = self.jobs["quick"]

    def test_the_required_name_waits_for_every_job_of_a_pull_request(self):
        others = {name for name, job in self.jobs.items()
                  if job.get("if") != "github.event_name == 'workflow_dispatch'"} - {"quick"}
        self.assertEqual(set(self.last["needs"]), others)
        self.assertEqual(self.last["name"], "PR diff and retained evidence")
        self.assertEqual(self.last["if"], "${{ always() }}")
        for name in others:
            self.assertFalse({"if", "needs", "continue-on-error"} & self.jobs[name].keys(), name)
        self.assertFalse(any("continue-on-error" in step for name in (*others, "quick") for step in self.jobs[name]["steps"]))

    def test_only_success_of_every_part_passes(self):
        [step] = self.last["steps"]
        self.assertEqual(step["env"], {"RESULTS": "${{ join(needs.*.result, ' ') }}"})
        def last(results):
            return subprocess.run(["bash", "-e", "-c", step["run"]], env={**os.environ, "RESULTS": " ".join(results)}).returncode

        for results in product(("success", "failure", "skipped", "cancelled"), repeat=len(self.last["needs"])):
            self.assertEqual(last(results), 0 if set(results) == {"success"} else 1, results)
        self.assertEqual(last(()), 1)
        self.assertEqual(last(["success"] * (len(self.last["needs"]) - 1)), 1)

    def test_every_part_measures_its_time(self):
        for name in self.last["needs"]:
            steps = self.jobs[name]["steps"]
            self.assertEqual(steps[1], {"run": "python3 -B scripts/job_time.py start"}, name)
            self.assertEqual(steps[-1], {"if": "${{ !cancelled() }}", "run": "python3 -B scripts/job_time.py end"}, name)

    def test_more_than_seventy_percent_is_a_warning(self):
        self.assertFalse(TIME["report"]("a", 420, 600).startswith("::warning"))
        self.assertTrue(TIME["report"]("a", 421, 600).startswith("::warning"))

    def test_the_time_since_the_start_meets_the_limit_of_the_workflow(self):
        with tempfile.TemporaryDirectory() as folder:
            place = Path(folder) / "env"
            outer = {"GITHUB_ENV": str(place), "GITHUB_JOB": "quick-rules", "GITHUB_WORKFLOW_REF": f"a/b/{WORKFLOW}@refs/pull/1/merge"}
            clock, output = TIME["main"].__globals__["time"], io.StringIO()
            with patch.dict(os.environ, outer), redirect_stdout(output):
                with patch.object(clock, "time", return_value=1000):
                    TIME["main"]("start")
                name, _, value = place.read_text().strip().partition("=")
                limit = 60 * self.jobs["quick-rules"]["timeout-minutes"]
                with patch.dict(os.environ, {name: value}), patch.object(clock, "time", return_value=1000 + limit - 1):
                    TIME["main"]("end")
        self.assertRegex(output.getvalue(), rf"^::warning .*::quick-rules used {limit - 1} s of {limit} s")

    def test_away_from_github_nothing_is_measured(self):
        output = io.StringIO()
        with patch.dict(os.environ), redirect_stdout(output):
            os.environ.pop("GITHUB_ENV", None)
            TIME["main"]("end")
        self.assertIn("nothing to measure", output.getvalue())


if __name__ == "__main__":
    unittest.main()
