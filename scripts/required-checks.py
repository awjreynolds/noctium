#!/usr/bin/env python3
"""Run what the two required checks of a pull request run. Needs Git and Python only.

  required-checks.py [links] [pins] [--base REV]

`links` and `pins` are the jobs of links.yml and evidence-pins.yml, and both workflows only call
this program. Without a job it runs both against origin/next, as before a push or a delivery.
A test file joins `links` with the line EVERY_PULL_REQUEST = True and needs no other change.
Exit status 0: everything passed. 1: a check failed. 2: nothing failed, but a part did not run.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ("scripts/check-markdown-links.py", "scripts/check-reader-pages.py")
MARK = re.compile(r"^EVERY_PULL_REQUEST = True$", re.M)
NEAR_MARK = re.compile(r"^\s*EVERY_PULL_REQUEST\b", re.M)
WORKERS = 4


def git(root, *arguments):
    return subprocess.run(["git", *arguments], cwd=root, capture_output=True, text=True, check=False)


def marked_tests(root=ROOT):
    """Return the test files with the mark. An empty list or a mark in another form is refused."""
    listed = git(root, "ls-files", "-z", "--", "test_*.py", "*/test_*.py")
    if listed.returncode:
        raise ValueError(f"git cannot list the tests: {listed.stderr.strip()}")
    texts = {name: (root / name).read_text() for name in listed.stdout.split("\0")
             if name and (root / name).is_file()}
    wrong = [name for name, text in texts.items()
             if len(NEAR_MARK.findall(text)) != len(MARK.findall(text)) or len(MARK.findall(text)) > 1]
    if wrong:
        raise ValueError(f"write the mark once, as EVERY_PULL_REQUEST = True: {', '.join(wrong)}")
    found = sorted(name for name, text in texts.items() if MARK.search(text))
    if not found:
        raise ValueError("no test file has the mark EVERY_PULL_REQUEST = True")
    return found


def lost_tests(root, base, marked):
    """Return the test files that had the mark on the base and still exist without it."""
    listed = git(root, "grep", "-lE", "^EVERY_PULL_REQUEST = True$", base, "--", "*.py")
    if listed.returncode > 1:
        raise ValueError(f"git cannot read {base}: {listed.stderr.strip()}")
    before = [line.partition(":")[2] for line in listed.stdout.splitlines()]
    return [name for name in before if (root / name).is_file() and name not in marked]


def run_script(root, *command):
    done = subprocess.run([sys.executable, "-B", *command], cwd=root, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, check=False)
    return ("FAIL" if done.returncode else "PASS"), " ".join(command), done.stdout


def run_test(root, name):
    runner = runpy.run_path(str(root / "scripts/run-python-tests.py"))
    counts, output = runner["run_file"](root / name, [])
    if found := runner["problem"](counts, False):
        return "FAIL", f"{name} {found}", output
    return "PASS", f"{name}: {counts['passed']} passed, {counts['skipped']} skipped", output


def links(root, base):
    """Return the work of the job `links`: the page scripts and every marked test."""
    marked = marked_tests(root)
    lost = lost_tests(root, base, marked) if base else []
    refused = [lambda name=name: ("FAIL", f"{name} lost its mark EVERY_PULL_REQUEST", "") for name in lost]
    return refused + [lambda name=name: run_script(root, name) for name in SCRIPTS] + [
        lambda name=name: run_test(root, name) for name in marked]


def pins(root, base):
    """Return the work of the job `pins`: every pin against its file and against the base."""
    return [lambda: run_script(root, "scripts/pending_evidence.py", *(["--base", base] if base else []))]


JOBS = {"links": links, "pins": pins}


def obstacle(root, base):
    """Say why the result here would not be the result on GitHub, or return None."""
    if git(root, "rev-parse", "--is-shallow-repository").stdout.strip() != "false":
        return "the full history is missing. Run: git fetch --unshallow"
    if changed := git(root, "status", "--porcelain").stdout.strip():
        return f"commit or remove these changes first:\n{changed}"
    if base and git(root, "rev-parse", "--verify", "--quiet", f"{base}^{{commit}}").returncode:
        return f"the base {base} is missing. Fetch it first"
    if base and git(root, "merge-base", "--is-ancestor", base, "HEAD").returncode:
        return f"HEAD does not hold the newest {base}. Merge it first"
    return None


def run(root, jobs, base):
    """Run the jobs, print one line for each part and return the exit status."""
    reason = obstacle(root, base)
    if reason:
        print("".join(f"NOT RUN {job}: {reason}\n" for job in jobs), end="")
        print("REQUIRED CHECKS NOT GREEN")
        return 2
    try:
        work = [part for job in jobs for part in JOBS[job](root, base)]
    except ValueError as error:
        print(f"FAIL {error}\nREQUIRED CHECKS NOT GREEN")
        return 1
    with ThreadPoolExecutor(WORKERS) as pool:
        outcomes = list(pool.map(lambda part: part(), work))
    for state, label, output in outcomes:
        print(state, label)
        if state != "PASS":
            print(output, end="")
    left = [job for job in JOBS if job not in jobs]
    print("".join(f"NOT RUN {job}: not asked for\n" for job in left), end="")
    if any(state != "PASS" for state, _, _ in outcomes):
        print("REQUIRED CHECKS NOT GREEN")
        return 1
    head = git(root, "rev-parse", "HEAD").stdout.strip()
    print(f"{' and '.join(jobs)} passed" if left else f"REQUIRED CHECKS GREEN {head}")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("jobs", nargs="*", metavar="JOB", help="links or pins, without a name both")
    parser.add_argument("--base", metavar="REV", help="the branch that the pull request goes into")
    arguments = parser.parse_args()
    if unknown := set(arguments.jobs) - set(JOBS):
        parser.error(f"unknown job {', '.join(sorted(unknown))}")
    base = arguments.base or (None if arguments.jobs else "origin/next")
    return run(ROOT, arguments.jobs or list(JOBS), base)


if __name__ == "__main__":
    sys.exit(main())
