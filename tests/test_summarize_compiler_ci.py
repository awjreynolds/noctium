import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/summarize-compiler-ci.py"
MODULE = runpy.run_path(str(SCRIPT))
analyze = MODULE["analyze"]
render = MODULE["render"]
STEPS = MODULE["STEPS"]
JOB_NAME = MODULE["COMPILER_JOB_NAME"]
WORKFLOW_NAME = MODULE["WORKFLOW_NAME"]


def run(run_id=1, event="push", branch="main", status="completed", conclusion="success"):
    return {
        "id": run_id,
        "name": WORKFLOW_NAME,
        "event": event,
        "status": status,
        "conclusion": conclusion,
        "head_branch": branch,
        "run_attempt": 1,
        "created_at": "2026-12-03T12:00:00Z",
    }


def step(name, seconds=1, conclusion="success"):
    return {
        "name": name,
        "status": "completed",
        "conclusion": conclusion,
        "started_at": "2026-12-03T12:00:01Z",
        "completed_at": f"2026-12-03T12:00:{1 + seconds:02d}Z",
    }


def job(run_id=1, conclusion="success", status="completed", started=True, finished=True,
        step_overrides=None):
    steps = {name: step(name) for name in STEPS}
    for name, value in (step_overrides or {}).items():
        if value is None:
            steps.pop(name, None)
        else:
            steps[name] = value
    return {
        "run_id": run_id,
        "name": JOB_NAME,
        "status": status,
        "conclusion": conclusion,
        "run_attempt": 1,
        "started_at": "2026-12-03T12:00:02Z" if started else None,
        "completed_at": "2026-12-03T12:10:02Z" if finished else None,
        "steps": list(steps.values()),
    }


def summarize(runs, jobs):
    return render(analyze(runs, {run_id: [value] for run_id, value in jobs.items()}))


class SummarizeCompilerCiTests(unittest.TestCase):
    def test_rerun_start_delay_is_separate_from_first_attempt_queue_wait(self):
        rerun = run(2) | {
            "run_attempt": 2,
            "created_at": "2026-12-02T18:15:28Z",
            "run_started_at": "2026-12-02T20:51:05Z",
        }
        rerun_job = job(2) | {
            "run_attempt": 2,
            "started_at": "2026-12-02T20:51:12Z",
            "completed_at": "2026-12-02T21:11:17Z",
        }
        report = summarize([run(), rerun], {1: job(), 2: rerun_job})
        self.assertIn("Queue wait: median 2.0s, mean 2.0s (measured 1/1)", report)
        self.assertIn("Rerun attempt-start delay: median 7.0s, mean 7.0s (measured 1/1)", report)
        self.assertIn("attempt 2 start delay 7.0s, runner 1205.0s", report)
        self.assertNotIn("9344.0s", report)

    def test_rerun_delay_is_unknown_without_a_trustworthy_attempt_start(self):
        for timestamp in (None, "invalid", "2026-12-03T11:59:59Z",
                          "2026-12-03T12:00:00Z", "2026-12-03T12:00:03Z"):
            with self.subTest(timestamp=timestamp):
                rerun = run() | {"run_attempt": 2, "run_started_at": timestamp}
                report = summarize([rerun], {1: job() | {"run_attempt": 2}})
                self.assertIn("attempt 2 start delay unknown, runner 600.0s", report)
                self.assertIn("Rerun attempt-start delay: missing (measured 0/1)", report)
                self.assertIn("Queue wait: missing (measured 0/0)", report)

    def test_missing_attempt_identity_keeps_runner_time_but_not_start_timing(self):
        rerun = run() | {"run_attempt": 2, "run_started_at": "2026-12-03T12:00:01Z"}
        unidentified_job = job()
        del unidentified_job["run_attempt"]
        report = summarize([rerun], {1: unidentified_job})
        self.assertIn("attempt 2 start delay unknown, runner 600.0s", report)

        unidentified_run = run()
        del unidentified_run["run_attempt"]
        report = summarize([unidentified_run], {1: unidentified_job})
        self.assertIn("start timing unknown (run attempt unavailable), runner 600.0s", report)

    def test_mismatched_saved_attempts_are_omitted_with_an_explicit_reason(self):
        report = summarize([run() | {"run_attempt": 2}], {1: job()})
        self.assertIn("Comparable completed runs: 0", report)
        self.assertIn("runs with mismatched compiler job attempts: 1 "
                      "(run 1: run attempt 2, job attempt 1)", report)
        self.assertIn("Completed runner time: missing (measured 0/0)", report)

    def test_warm_cache_preserves_zero_and_skipped_steps(self):
        warm_steps = {
            "Import Lake compiler snapshot": step("Import Lake compiler snapshot", seconds=0),
            "Stage Lake compiler snapshot": step("Stage Lake compiler snapshot", conclusion="skipped"),
            "Save Lake compiler snapshot": step("Save Lake compiler snapshot", conclusion="skipped"),
        }
        report = summarize([run()], {1: job(step_overrides=warm_steps)})
        self.assertIn("Comparable completed runs: 1", report)
        self.assertIn("Import Lake compiler snapshot: median 0.0s (measured 1, skipped 0, missing 0)", report)
        self.assertIn("Stage Lake compiler snapshot: no measured duration (measured 0, skipped 1, missing 0)", report)
        self.assertIn("Lake: exact cache hit 1", report)
        self.assertIn("zero seconds stays measured as 0.0s", report)

    def test_cold_cache_measures_stage_and_save_and_marks_import_skipped(self):
        cold_steps = {
            "Import Lake compiler snapshot": step("Import Lake compiler snapshot", conclusion="skipped"),
            "Stage Lake compiler snapshot": step("Stage Lake compiler snapshot", seconds=5),
            "Save Lake compiler snapshot": step("Save Lake compiler snapshot", seconds=2),
        }
        report = summarize([run()], {1: job(step_overrides=cold_steps)})
        self.assertIn("Import Lake compiler snapshot: no measured duration (measured 0, skipped 1, missing 0)", report)
        self.assertIn("Stage Lake compiler snapshot: median 5.0s", report)
        self.assertIn("Save Lake compiler snapshot: median 2.0s", report)
        self.assertIn("Lake: exact cache hit 0, matched prefix, exact miss 0, no matching cache 1", report)

    def test_started_cancellation_is_separate_from_completed_runner_time(self):
        cancelled_run = run(conclusion="cancelled")
        cancelled_job = job(conclusion="cancelled")
        report = summarize([cancelled_run], {1: cancelled_job})
        self.assertIn("Comparable completed runs: 0", report)
        self.assertIn("Started cancellations: 1", report)
        self.assertIn("partial runner time: median 600.0s", report)

    def test_started_rerun_cancellation_keeps_attempt_delay_separate(self):
        cancelled_run = run(conclusion="cancelled") | {
            "run_attempt": 2, "run_started_at": "2026-12-03T12:00:01Z",
        }
        cancelled_job = job(conclusion="cancelled") | {"run_attempt": 2}
        report = summarize([cancelled_run], {1: cancelled_job})
        self.assertIn("Comparable completed runs: 0", report)
        self.assertIn("Started cancellations: 1", report)
        self.assertIn("attempt 2 start delay 1.0s, partial runner 600.0s", report)

    def test_cancellation_with_an_empty_jobs_response_is_unstarted(self):
        report = render(analyze([run(conclusion="cancelled")], {1: []}))
        self.assertIn("Started cancellations: 0", report)
        self.assertIn("Cancellations without a started job: 1", report)

    def test_incomplete_job_is_omitted_from_completed_runner_time(self):
        incomplete_run = run(status="in_progress", conclusion=None)
        incomplete_job = job(status="in_progress", finished=False)
        report = summarize([incomplete_run], {1: incomplete_job})
        self.assertIn("Comparable completed runs: 0", report)
        self.assertIn("incomplete runs or jobs: 1", report)
        self.assertIn("Completed runner time: missing (measured 0/0)", report)

    def test_missing_step_evidence_is_distinct_from_skipped_and_zero(self):
        values = {
            "Restore Lake compiler snapshot": step("Restore Lake compiler snapshot", seconds=0),
            "Import Lake compiler snapshot": step("Import Lake compiler snapshot", conclusion="skipped"),
            "Build the POC compiler": None,
        }
        report = summarize([run()], {1: job(step_overrides=values)})
        self.assertIn("Restore Lake compiler snapshot: median 0.0s (measured 1, skipped 0, missing 0)", report)
        self.assertIn("Import Lake compiler snapshot: no measured duration (measured 0, skipped 1, missing 0)", report)
        self.assertIn("Build the POC compiler: no measured duration (measured 0, skipped 0, missing 1)", report)

    def test_cli_rejects_malformed_run_json(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            runs_path = root / "runs.json"
            jobs_dir = root / "jobs"
            jobs_dir.mkdir()
            runs_path.write_text("{", encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--runs", str(runs_path), "--jobs", str(jobs_dir)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(result.returncode, 1)
            self.assertIn("invalid JSON", result.stderr)

    def test_cli_reads_saved_github_run_and_job_responses(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            runs_path = root / "runs.json"
            jobs_dir = root / "jobs"
            jobs_dir.mkdir()
            runs_path.write_text(json.dumps({"workflow_runs": [run()]}), encoding="utf-8")
            (jobs_dir / "1.json").write_text(
                json.dumps({"total_count": 1, "jobs": [job()]}), encoding="utf-8",
            )
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--runs", str(runs_path), "--jobs", str(jobs_dir)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Comparable completed runs: 1", result.stdout)
            self.assertIn("Queue wait: median 2.0s", result.stdout)
            self.assertIn("Completed runner time: median 600.0s", result.stdout)


if __name__ == "__main__":
    unittest.main()
