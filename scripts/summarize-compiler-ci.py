#!/usr/bin/env python3
"""Summarize saved GitHub Actions run and job JSON for Noctium compiler CI.

The tool is offline. Pass a GitHub Actions runs response (or a list of run
objects) with --runs and either a directory of per-run jobs responses or one
jobs response with --jobs. Job JSON exposes step status and timing, but not
cache action outputs such as cache-hit, cache-matched-key, or the cache key.
"""

import argparse
from collections import Counter, defaultdict
from datetime import datetime
import json
from pathlib import Path
import statistics
import sys


WORKFLOW_NAME = "POC compiler checks"
COMPILER_JOB_NAME = "Lean compiler and contract examples"
GROUPS = ("main", "PR")
STEPS = (
    "Restore Lake compiler snapshot",
    "Import Lake compiler snapshot",
    "Build the POC compiler",
    "Stage Lake compiler snapshot",
    "Save Lake compiler snapshot",
    "Identify the hosted image for the Cargo cache",
    "Look up the exact Cargo dependency cache",
    "Restore the Cargo dependency cache",
    "Discard an incomplete Cargo dependency restore",
    "Prepare the Cargo dependency cache",
    "Save the Cargo dependency cache",
)


class SummaryError(ValueError):
    """Raised when a saved capture is not valid JSON input."""


def read_json(path):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except OSError as error:
        raise SummaryError(f"{path}: {error}") from error
    except (UnicodeError, json.JSONDecodeError) as error:
        raise SummaryError(f"{path}: invalid JSON: {error}") from error


def records(payload, collection_key, label):
    if isinstance(payload, list):
        values = payload
    elif isinstance(payload, dict) and isinstance(payload.get(collection_key), list):
        values = payload[collection_key]
    else:
        raise SummaryError(f"{label}: expected a list or an object with {collection_key!r}")
    if any(not isinstance(value, dict) for value in values):
        raise SummaryError(f"{label}: every {collection_key} entry must be an object")
    return values


def run_group(run):
    if run.get("event") == "push" and run.get("head_branch") == "main":
        return "main"
    if run.get("event") == "pull_request":
        return "PR"
    return None


def instant(value):
    if not isinstance(value, str):
        return None
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        return None
    if parsed.tzinfo is None:
        return None
    return parsed


def seconds_between(start, end):
    start_time = instant(start)
    end_time = instant(end)
    if start_time is None or end_time is None:
        return None
    seconds = (end_time - start_time).total_seconds()
    return seconds if seconds >= 0 else None


def attempt_number(value):
    return value if type(value) is int and value > 0 else None


def start_timings(run, job, run_attempt, job_attempt):
    if run_attempt is None or run_attempt != job_attempt:
        return None, None
    if run_attempt == 1:
        return seconds_between(run.get("created_at"), job.get("started_at")), None

    attempt_started = run.get("run_started_at")
    since_creation = seconds_between(run.get("created_at"), attempt_started)
    if since_creation is None or since_creation == 0:
        return None, None
    return None, seconds_between(attempt_started, job.get("started_at"))


def observation(step_matches):
    if len(step_matches) != 1:
        return {"state": "missing", "seconds": None, "status": None, "conclusion": None}
    step = step_matches[0]
    if step.get("status") == "skipped" or step.get("conclusion") == "skipped":
        return {"state": "skipped", "seconds": None,
                "status": step.get("status"), "conclusion": step.get("conclusion")}
    if step.get("status") != "completed":
        return {"state": "missing", "seconds": None,
                "status": step.get("status"), "conclusion": step.get("conclusion")}
    seconds = seconds_between(step.get("started_at"), step.get("completed_at"))
    if seconds is None:
        return {"state": "missing", "seconds": None,
                "status": step.get("status"), "conclusion": step.get("conclusion")}
    return {"state": "measured", "seconds": seconds,
            "status": step.get("status"), "conclusion": step.get("conclusion")}


def load_jobs(path):
    files = sorted(path.glob("*.json")) if path.is_dir() else [path]
    if not files:
        raise SummaryError(f"{path}: no jobs JSON files found")

    jobs_by_run = defaultdict(list)
    notes = []
    for file_path in files:
        payload = read_json(file_path)
        fallback_id = int(file_path.stem) if file_path.stem.isdigit() else None
        if isinstance(payload, dict) and isinstance(payload.get("jobs"), list):
            jobs = records(payload, "jobs", str(file_path))
            total = payload.get("total_count")
            if type(total) is int and total > len(jobs):
                notes.append(f"{file_path.name} contains {len(jobs)} of {total} jobs")
        elif isinstance(payload, list):
            jobs = records(payload, "jobs", str(file_path))
        elif isinstance(payload, dict) and "run_id" in payload:
            jobs = [payload]
        else:
            raise SummaryError(f"{file_path}: expected a jobs response, list, or job object")

        if not jobs and fallback_id is None:
            raise SummaryError(f"{file_path}: empty jobs response needs a numeric filename")
        for job in jobs:
            run_id = job.get("run_id", fallback_id)
            if type(run_id) is not int:
                raise SummaryError(f"{file_path}: job is missing an integer run_id")
            jobs_by_run[run_id].append(job)
        if not jobs:
            jobs_by_run[fallback_id] = []

    return jobs_by_run, notes


def analyze(run_payload, jobs_by_run):
    runs = records(run_payload, "workflow_runs", "runs JSON")
    capture_notes = []
    if isinstance(run_payload, dict):
        total = run_payload.get("total_count")
        if type(total) is int and total > len(runs):
            capture_notes.append(f"runs input contains {len(runs)} of {total} listed runs")

    report = {
        "completed": [],
        "started_cancellations": [],
        "unstarted_cancellations": [],
        "incomplete": [],
        "missing_jobs": [],
        "ambiguous_jobs": [],
        "mismatched_attempts": [],
        "other_workflows": 0,
        "unsupported": 0,
        "malformed_runs": 0,
        "duplicate_runs": 0,
        "unmatched_jobs": 0,
        "capture_notes": capture_notes,
        "selection_note": run_payload.get("capture_note")
        if isinstance(run_payload, dict) and isinstance(run_payload.get("capture_note"), str) else None,
    }
    seen = set()
    known_run_ids = set()

    for run in runs:
        run_id = run.get("id")
        if type(run_id) is not int:
            report["malformed_runs"] += 1
            continue
        known_run_ids.add(run_id)
        if run_id in seen:
            report["duplicate_runs"] += 1
            continue
        seen.add(run_id)

        if run.get("name") != WORKFLOW_NAME:
            report["other_workflows"] += 1
            continue
        group = run_group(run)
        if group is None:
            report["unsupported"] += 1
            continue

        compiler_jobs = [job for job in jobs_by_run.get(run_id, [])
                         if job.get("name") == COMPILER_JOB_NAME]
        if not compiler_jobs:
            if (run.get("conclusion") == "cancelled" and run_id in jobs_by_run
                    and not jobs_by_run[run_id]):
                report["unstarted_cancellations"].append({
                    "run_id": run_id,
                    "group": group,
                    "date": run.get("created_at", "")[:10]
                    if isinstance(run.get("created_at"), str) else "missing",
                    "queue_seconds": None,
                    "runner_seconds": None,
                })
                continue
            report["missing_jobs"].append(run_id)
            continue
        if len(compiler_jobs) != 1:
            report["ambiguous_jobs"].append(run_id)
            continue

        job = compiler_jobs[0]
        run_attempt = attempt_number(run.get("run_attempt"))
        job_attempt = attempt_number(job.get("run_attempt"))
        if run_attempt is not None and job_attempt is not None and run_attempt != job_attempt:
            report["mismatched_attempts"].append((run_id, run_attempt, job_attempt))
            continue
        queue_seconds, attempt_start_seconds = start_timings(run, job, run_attempt, job_attempt)
        run_conclusion = run.get("conclusion")
        job_conclusion = job.get("conclusion")
        row = {
            "run_id": run_id,
            "run_attempt": run_attempt,
            "group": group,
            "date": run.get("created_at", "")[:10]
            if isinstance(run.get("created_at"), str) else "missing",
            "event": run.get("event", "missing"),
            "conclusion": run_conclusion if isinstance(run_conclusion, str) else "missing",
            "queue_seconds": queue_seconds,
            "attempt_start_seconds": attempt_start_seconds,
            "runner_seconds": seconds_between(job.get("started_at"), job.get("completed_at")),
            "steps": {},
        }
        job_steps = job.get("steps")
        if isinstance(job_steps, list) and all(isinstance(step, dict) for step in job_steps):
            for name in STEPS:
                row["steps"][name] = observation([step for step in job_steps if step.get("name") == name])
        else:
            for name in STEPS:
                row["steps"][name] = {
                    "state": "missing", "seconds": None, "status": None, "conclusion": None,
                }

        cancelled = run_conclusion == "cancelled" or job_conclusion == "cancelled"
        started = instant(job.get("started_at")) is not None
        if cancelled:
            if started:
                report["started_cancellations"].append(row)
            else:
                report["unstarted_cancellations"].append(row)
            continue

        if (run.get("status") != "completed" or job.get("status") != "completed"
                or row["runner_seconds"] is None):
            report["incomplete"].append(row)
            continue
        report["completed"].append(row)

    report["unmatched_jobs"] = sum(
        len(jobs) for run_id, jobs in jobs_by_run.items() if run_id not in known_run_ids
    )
    return report


def metric(values):
    measured = [value for value in values if value is not None]
    if not measured:
        return f"missing (measured 0/{len(values)})"
    return (f"median {statistics.median(measured):.1f}s, mean {statistics.fmean(measured):.1f}s "
            f"(measured {len(measured)}/{len(values)})")


def step_metric(rows, name):
    values = [row["steps"][name] for row in rows]
    measured = [value["seconds"] for value in values if value["state"] == "measured"]
    skipped = sum(value["state"] == "skipped" for value in values)
    missing = sum(value["state"] == "missing" for value in values)
    if measured:
        summary = f"median {statistics.median(measured):.1f}s"
    else:
        summary = "no measured duration"
    return f"{summary} (measured {len(measured)}, skipped {skipped}, missing {missing})"


def row_time(value):
    return "missing" if value is None else f"{value:.1f}s"


def start_metrics(rows):
    queue = metric([row["queue_seconds"] for row in rows if row["run_attempt"] == 1])
    rerun = metric([row["attempt_start_seconds"] for row in rows
                    if row["run_attempt"] is not None and row["run_attempt"] > 1])
    return queue, rerun


def row_start_time(row):
    attempt = row["run_attempt"]
    if attempt == 1:
        return f"queue {row_time(row['queue_seconds'])}"
    if attempt is None:
        return "start timing unknown (run attempt unavailable)"
    delay = row["attempt_start_seconds"]
    return f"attempt {attempt} start delay {'unknown' if delay is None else row_time(delay)}"


def run_ids(rows):
    ids = sorted(row["run_id"] for row in rows)
    return ", ".join(str(run_id) for run_id in ids) if ids else "none"


def step_outcome(row, name):
    return row["steps"][name].get("conclusion")


def lake_cache_signal(row):
    if row["conclusion"] != "success":
        return "inconclusive"
    import_outcome = step_outcome(row, "Import Lake compiler snapshot")
    stage_outcome = step_outcome(row, "Stage Lake compiler snapshot")
    save_outcome = step_outcome(row, "Save Lake compiler snapshot")
    if "failure" in (import_outcome, stage_outcome, save_outcome):
        return "inconclusive"
    if import_outcome == "success" and stage_outcome == "skipped" and save_outcome == "skipped":
        return "exact cache hit"
    if import_outcome == "success" and stage_outcome == "success" and save_outcome == "success":
        return "matched prefix, exact miss"
    if import_outcome == "skipped" and stage_outcome == "success" and save_outcome == "success":
        return "no matching cache"
    return "inconclusive"


def cargo_cache_signal(row):
    if row["conclusion"] != "success":
        return "inconclusive"
    lookup = step_outcome(row, "Look up the exact Cargo dependency cache")
    restore = step_outcome(row, "Restore the Cargo dependency cache")
    discard = step_outcome(row, "Discard an incomplete Cargo dependency restore")
    if lookup != "success":
        return "lookup unavailable"
    if restore == "success" and discard == "skipped":
        return "exact restore hit"
    if restore == "success" and discard == "success":
        return "incomplete restore discarded"
    if restore == "skipped":
        return "lookup ran, restore skipped"
    return "inconclusive"


def render(report, extra_capture_notes=()):
    rows = report["completed"]
    dates = sorted({row["date"] for row in rows if row["date"] != "missing"})
    groups = {group: [row for row in rows if row["group"] == group] for group in GROUPS}
    lines = [
        "Compiler CI cache summary",
        f"Workflow/job: {WORKFLOW_NAME} / {COMPILER_JOB_NAME}",
        f"Comparable completed runs: {len(rows)}; run dates (UTC): "
        f"{', '.join(dates) if dates else 'missing'}",
        "Metric definitions: queue wait uses job started_at minus run created_at for attempt 1. "
        "Rerun attempt-start delay uses job started_at minus the matched run_started_at, "
        "which must follow the original run creation. Both require matching run and job attempts. "
        "Runner time uses job completed_at minus job started_at.",
    ]
    if extra_capture_notes or report["capture_notes"]:
        for note in [*report["capture_notes"], *extra_capture_notes]:
            lines.append(f"Input coverage: {note}")
    if report["selection_note"]:
        lines.append(f"Capture selection: {report['selection_note']}")

    for group in GROUPS:
        sample = groups[group]
        queue, rerun = start_metrics(sample)
        if group == "main":
            label = "main push"
        else:
            label = "pull request"
        lines.append(f"{label}: {len(sample)} completed runs")
        lines.append(f"  Queue wait: {queue}")
        lines.append(f"  Rerun attempt-start delay: {rerun}")
        lines.append(f"  Completed runner time: {metric([row['runner_seconds'] for row in sample])}")
        if sample:
            lines.append("  Named cache and build steps:")
            for name in STEPS:
                lines.append(f"    {name}: {step_metric(sample, name)}")

    if rows:
        lines.append("Completed run records:")
        for row in sorted(rows, key=lambda item: (item["date"], item["group"], item["run_id"])):
            outcome = row["conclusion"]
            lines.append(
                f"  {row['date']} {row['group']} run {row['run_id']} ({outcome}): "
                f"{row_start_time(row)}, runner {row_time(row['runner_seconds'])}"
            )

    started = report["started_cancellations"]
    if started:
        queue, rerun = start_metrics(started)
        lines.append(
            f"Started cancellations: {len(started)}; partial runner time: "
            f"{metric([row['runner_seconds'] for row in started])}; queue wait: {queue}; "
            f"rerun attempt-start delay: {rerun}"
        )
        for row in sorted(started, key=lambda item: (item["date"], item["run_id"])):
            lines.append(
                f"  {row['date']} {row['group']} run {row['run_id']}: "
                f"{row_start_time(row)}, partial runner {row_time(row['runner_seconds'])}"
            )
    else:
        lines.append("Started cancellations: 0")
    unstarted = report["unstarted_cancellations"]
    lines.append(
        f"Cancellations without a started job: {len(unstarted)} "
        f"(run IDs: {run_ids(unstarted)})"
    )

    lines.append("Omitted from completed-run timings:")
    lines.append(
        f"  incomplete runs or jobs: {len(report['incomplete'])} "
        f"(run IDs: {run_ids(report['incomplete'])})"
    )
    lines.append(
        f"  runs without the compiler job: {len(report['missing_jobs'])} "
        f"(run IDs: {', '.join(map(str, sorted(report['missing_jobs']))) or 'none'})"
    )
    lines.append(
        f"  runs with ambiguous compiler jobs: {len(report['ambiguous_jobs'])} "
        f"(run IDs: {', '.join(map(str, sorted(report['ambiguous_jobs']))) or 'none'})"
    )
    mismatches = report["mismatched_attempts"]
    attempt_details = ", ".join(
        f"run {run_id}: run attempt {run_attempt}, job attempt {job_attempt}"
        for run_id, run_attempt, job_attempt in sorted(mismatches)
    )
    lines.append(
        f"  runs with mismatched compiler job attempts: {len(mismatches)} "
        f"({attempt_details or 'none'})"
    )
    lines.append(f"  unsupported workflow events or branches: {report['unsupported']}")
    lines.append(f"  other workflows: {report['other_workflows']}")
    lines.append(f"  malformed run records: {report['malformed_runs']}")
    lines.append(f"  duplicate run records: {report['duplicate_runs']}")
    lines.append(f"  job records without a run: {report['unmatched_jobs']}")

    lines.append("Cache signals available:")
    lines.append(
        "  Job JSON records named step outcomes and timings. Lake Import plus Stage/Save "
        "statuses indicate the workflow's matched-cache and exact-hit branches."
    )
    lines.append(
        "  Cargo lookup, restore, discard, prepare, and save statuses show the executed "
        "path. JSON omits cache-hit/cache-matched-key outputs, cache keys, and archive sizes."
    )
    if rows:
        lines.append("  Observed path counts (inferred from successful step outcomes):")
        for group in GROUPS:
            sample = groups[group]
            if sample:
                lake = Counter(lake_cache_signal(row) for row in sample)
                cargo = Counter(cargo_cache_signal(row) for row in sample)
                lake_labels = (
                    "exact cache hit", "matched prefix, exact miss", "no matching cache", "inconclusive",
                )
                cargo_labels = (
                    "exact restore hit", "incomplete restore discarded", "lookup ran, restore skipped",
                    "lookup unavailable", "inconclusive",
                )
                lines.append(f"    {group} Lake: " + ", ".join(
                    f"{name} {lake[name]}" for name in lake_labels
                ))
                lines.append(f"    {group} Cargo: " + ", ".join(
                    f"{name} {cargo[name]}" for name in cargo_labels
                ))
    lines.append("Missing steps or timestamps are reported as missing; skipped steps stay skipped; zero seconds stays measured as 0.0s.")
    return "\n".join(lines) + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=Path, required=True,
                        help="saved GitHub Actions workflow-runs JSON")
    parser.add_argument("--jobs", type=Path, required=True,
                        help="saved jobs JSON file or directory of per-run jobs JSON files")
    args = parser.parse_args(argv)

    try:
        run_payload = read_json(args.runs)
        jobs_by_run, job_notes = load_jobs(args.jobs)
        report = analyze(run_payload, jobs_by_run)
        sys.stdout.write(render(report, job_notes))
    except SummaryError as error:
        print(str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
