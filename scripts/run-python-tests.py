#!/usr/bin/env python3
"""Run Python test files, each in its own process, and fail when a file tests nothing.

  run-python-tests.py FILE...

`python3 FILE` exits 0 when the file never starts its tests. This program loads the tests itself.
A file fails unless at least one of its tests passes. NOT_RUN names the exceptions.
"""
import json
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BUNDLES = "Needs local bundles that are not in the repository, so it skips every test here."
# The tests of a file that do not run, with the reason. "*" stands for all of its tests.
NOT_RUN = {
    "sdk/typescript/test/test_browser_exchanged.py": {
        "test_recovery": "Fails until the live drivers fit the current browser worker. See "
                         "docs/development/typescript-sdk-replay.md.",
    },
    "tests/test_private_pair_caller_bundle.py": {"*": BUNDLES},
    "tests/test_sdk_pair_deployments.py": {"*": BUNDLES},
}


class Result(unittest.TextTestResult):
    """A result that also counts the tests that passed."""

    passed = 0

    def addSuccess(self, test):
        super().addSuccess(test)
        self.passed += 1


def cases(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from cases(item)
        else:
            yield item


def run_child(file, report, left_out):
    """Run the tests of one file in this process and write the counts to report.

    SIGTERM ends it like Ctrl-C, so that Python still removes the temporary folders.
    """
    signal.signal(signal.SIGTERM, signal.default_int_handler)
    path = Path(file).resolve()
    sys.path.insert(0, str(ROOT))
    loaded = unittest.TestLoader().discover(str(path.parent), path.name)
    names = [case.id().rpartition(".")[2] for case in cases(loaded)]
    if missing := set(left_out) - {*names}:
        raise SystemExit(f"{file} has no test {min(missing)}. Remove it from NOT_RUN.")
    chosen = unittest.TestSuite(
        case for case, name in zip(cases(loaded), names) if name not in left_out)
    result = unittest.TextTestRunner(resultclass=Result).run(chosen)
    Path(report).write_text(json.dumps({
        "loaded": len(names), "passed": result.passed, "skipped": len(result.skipped),
        "ok": result.wasSuccessful()}))


def run_file(path, left_out, env=None):
    """Return the counts of one file, or None when its process ended early, and its output."""
    with tempfile.TemporaryDirectory() as directory:
        report = Path(directory) / "report.json"
        done = subprocess.run(
            [sys.executable, "-B", __file__, "--child", str(path), str(report), *left_out],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, cwd=ROOT, env=env)
        complete = done.returncode == 0 and report.is_file()
        return (json.loads(report.read_text()) if complete else None), done.stdout


def problem(counts, all_skipped):
    """Say what is wrong with the outcome of a file, or return None."""
    if counts is None:
        return "ended before it reported a result"
    if not counts["loaded"]:
        return "has no tests"
    if not counts["ok"]:
        return "failed"
    if all_skipped and counts["passed"]:
        return "now runs tests. Remove it from NOT_RUN and name it in the step"
    if not all_skipped and not counts["passed"]:
        return "skipped every test. Give it its inputs, or add it to NOT_RUN with a reason"
    return None


def check(files, not_run):
    """Run the files and those that skip everything. Return the problems."""
    problems = []
    idle = [name for name, tests in not_run.items() if "*" in tests]
    for name in [*files, *(name for name in idle if name not in files)]:
        reasons = not_run.get(name, {})
        counts, output = run_file(ROOT / name, [test for test in reasons if test != "*"])
        if found := problem(counts, "*" in reasons):
            problems.append(f"{name} {found}")
            print(output, end="")
        else:
            print(f"{name}: {counts['passed']} passed, {counts['skipped']} skipped")
        for test, reason in reasons.items():
            print(f"  not run: {test}. {reason}")
    return problems


def main():
    files = sys.argv[1:]
    if not files:
        raise SystemExit("name the test files to run")
    if problems := check(files, NOT_RUN):
        raise SystemExit("\n".join(problems))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--child"]:
        run_child(sys.argv[2], sys.argv[3], sys.argv[4:])
    else:
        main()
