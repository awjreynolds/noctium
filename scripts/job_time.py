"""Warn on GitHub when a job used more than 70 percent of its time limit.

`start` stands behind the checkout and `end` is the last step. The limit comes from the workflow file.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
SHARE = 70
QUERY = "puts JSON.generate(YAML.safe_load(File.read(ARGV[0]), aliases: true).fetch('jobs').fetch(ARGV[1]).fetch('timeout-minutes'))"


def limit(workflow, job):
    """Return the limit of a job in seconds."""
    return 60 * json.loads(subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e", QUERY, workflow, job]))


def report(job, used, allowed):
    """Return the line about the time of a job. More than the share is a warning."""
    text = f"{job} used {used:.0f} s of {allowed} s"
    if 100 * used > SHARE * allowed:
        return f"::warning title=Close to its time limit::{text}. Divide it before the limit stops it."
    return text


def main(action):
    if "GITHUB_ENV" not in os.environ:
        print("Not on GitHub, nothing to measure")
    elif action == "start":
        with open(os.environ["GITHUB_ENV"], "a") as output:
            output.write(f"JOB_STARTED={time.time():.0f}\n")
    elif action == "end":
        workflow = os.environ["GITHUB_WORKFLOW_REF"].split("@")[0].split("/", 2)[2]
        job = os.environ["GITHUB_JOB"]
        print(report(job, time.time() - int(os.environ["JOB_STARTED"]), limit(ROOT / workflow, job)))
    else:
        raise ValueError(f"unknown action {action}")


if __name__ == "__main__":
    main(*sys.argv[1:])
