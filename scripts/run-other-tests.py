"""Run every Python and Node test file that no other step of a pull request runs.

  run-other-tests.py [--base REV] [--list] [--built]

The files are the test files of the repository without those that a pull request step or a script behind
it names. A new test file joins by itself. With a base, a red file runs on the base too, and only a test
that fails here and not there is a fault of this change. The rest is named as RED BEFORE.

Files in tests/needs-build.json cannot run in a checkout without a build. They are NOT RUN, and --built runs only them.
Each names the file that uses the build. A test refuses an entry that uses none.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fnmatch import fnmatch
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import time

from code_rules.paused_workflow_gaps import load as paused_gaps
import paused_hosts
import pull_request_steps

ROOT = Path(__file__).resolve().parents[1]
LISTER = runpy.run_path(str(ROOT / "scripts/list-unrun-tests.py"))
KINDS = ("python", "node")
SDK = "sdk/typescript"
PREPARE = (("npm", "ci", "--prefix", SDK, "--ignore-scripts", "--no-audit", "--no-fund"),
           (f"{SDK}/node_modules/.bin/tsc", "-p", f"{SDK}/tsconfig.json"))
FAILED = re.compile(r"^(?:FAIL|ERROR): (.*?\))|^\s*not ok \d+ - (.*)$", re.MULTILINE)
WHOLE = "the whole file"
SECONDS = 120
UNFINISHED = "not finished in time"
NEEDS_BUILD = json.loads((ROOT / "tests/needs-build.json").read_text())
USES_BUILD = re.compile(r'ROOT / "\.lake/build|"lake", "(?:env|build)"|build/experiments/check-in')
SUITE = "tests-with-a-build"
BUILT_SECONDS = 1500


def chosen(root=ROOT):
    """Return the test files that no pull request step names."""
    steps = [(step.job, "\n".join(step.blocks)) for step in pull_request_steps.read(root, []).every]
    scripts = LISTER["SUITES"]["called_scripts"](root, steps)
    texts = [("", text) for _, text in steps]
    texts += [("", (root / name).read_text()) for name in scripts if name.endswith(".sh")]
    patterns = LISTER["named_patterns"](texts)
    paused = set(paused_gaps(root)["files"])
    found = [name for kind in KINDS for name in LISTER["tracked_files"](root)
             if re.search(LISTER["KINDS"][kind], name) and name not in paused and not paused_hosts.paused(name)
             and not any(fnmatch(name, pattern) for pattern in patterns)]
    if not found:
        raise ValueError("every test file has a step. Remove this program and its step")
    return found


def not_run(root, name):
    """Say why a file cannot run here, or return None. A file without tests needs a script that starts it."""
    if name in NEEDS_BUILD:
        return f"needs a build. The suite {SUITE} of long-checks.yml runs it"
    if name.endswith(".py") and not re.search(r"^\s+def test", (root / name).read_text(), re.MULTILINE):
        call = re.compile(rf"(?:python3 (?:-B )?|executable, (?:\"-B\", )?\"){re.escape(name)}\b")
        starters = [file for file in LISTER["tracked_files"](root) if file.startswith("scripts/") and file.endswith((".py", ".sh"))
                    and call.search((root / file).read_text())]
        return f"holds no test, {', '.join(starters)} starts it with arguments" if starters else None
    return None


def prepare(root):
    """Compile the SDK that the Node tests import. The base needs the same, or its tests would all be red."""
    for command in PREPARE:
        done = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
        if done.returncode:
            raise ValueError(f"{' '.join(command)} failed\n{done.stdout[-2000:]}")


def limited(process):
    """Wait for a process and return its exit code, or None at the limit."""
    try:
        return process.wait(SECONDS)
    except subprocess.TimeoutExpired:
        return None


def finished(command, root):
    """Run a command with a limit. Return its exit code, or None at the limit, and its output.

    Everything that it started ends with it. A build that lives on would write into a folder that is removed.
    """
    with tempfile.TemporaryFile("w+") as log:
        process = subprocess.Popen(command, cwd=root, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        code = limited(process)
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        process.wait()
        log.seek(0)
        return code, log.read()


def python_command(root, name, report):
    """Return the command for a Python file, and what says whether its result is a fault."""
    runner = runpy.run_path(str(root / "scripts/run-python-tests.py"))
    reasons = runner["NOT_RUN"].get(name, {})
    left_out = [test for test in reasons if test != "*"]

    def fault(code):
        counts = json.loads(report.read_text()) if not code and report.is_file() else None
        return runner["problem"](counts, "*" in reasons)

    return [sys.executable, "-B", "scripts/run-python-tests.py", "--child", name, str(report), *left_out], fault


def failures(root, name):
    """Run one file and return the names of its failed tests, with its output."""
    with tempfile.TemporaryDirectory() as folder:
        command, fault = python_command(root, name, Path(folder) / "report.json") if name.endswith(".py") else (
            ["node", "--test", "--test-reporter=tap", name], lambda code: WHOLE if code else None)
        code, output = finished(command, root)
        if code is None:
            return {UNFINISHED}, output
        if not (found := fault(code)):
            return set(), output
    return {python or node for python, node in FAILED.findall(output)} or {found}, output


def each(root, names):
    """Run the files side by side, name the slowest and return the outcome of each."""
    def timed(name):
        started = time.monotonic()
        outcome = failures(root, name)
        return outcome, time.monotonic() - started

    started = time.monotonic()
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        found = dict(zip(names, pool.map(timed, names), strict=True))
    slowest = sorted(names, key=lambda name: -found[name][1])[:5]
    print(f"{len(names)} files in {time.monotonic() - started:.0f} s in {root.name}. Slowest:",
          *(f"{name} {found[name][1]:.0f} s" for name in slowest), sep="\n  ", flush=True)
    return {name: outcome for name, (outcome, _) in found.items()}


def on_base(root, base, names):
    """Return what fails in these files on the base. A file that the base lacks has no failures there."""
    with tempfile.TemporaryDirectory() as folder:
        copy = Path(folder) / "base"
        subprocess.run(["git", "worktree", "add", "--quiet", "--detach", str(copy), base], cwd=root, check=True)
        try:
            present = [name for name in names if (copy / name).is_file()]
            prepare(copy)
            return {name: failed for name, (failed, _) in each(copy, present).items()}
        finally:
            subprocess.run(["git", "worktree", "remove", "--force", str(copy)], cwd=root, check=True)


def new_failures(here, there):
    """Return the failures that the base does not have. A red file that ended at the limit cannot be compared."""
    return set() if here and there and UNFINISHED in here | there else here - there


def light(root, names, base):
    """Run the files that need no build, and name each other one with its reason."""
    left_out = {name: reason for name in names if (reason := not_run(root, name))}
    print("".join(f"NOT RUN {name}: {reason}\n" for name, reason in left_out.items()), end="")
    return run(root, [name for name in names if name not in left_out], base)


def run(root, names, base):
    """Run the files, print one line for each and return whether this change broke none."""
    prepare(root)
    here = each(root, names)
    red = [name for name, (failed, _) in here.items() if failed]
    there = on_base(root, base, red) if base and red else {}
    broken = {name: new_failures(here[name][0], there.get(name, set())) for name in red}
    for name in names:
        if name not in red:
            print(f"PASS {name}")
        elif not broken[name]:
            limit = UNFINISHED in here[name][0] | there[name]
            print(f"RED BEFORE {name}: {UNFINISHED if limit else f'{len(here[name][0])} failures, none is new'}")
    for name, tests in broken.items():
        if tests:
            print(f"FAIL {name}", *sorted(tests), sep="\n  ")
            print(here[name][1][-4000:])
    new = [name for name, tests in broken.items() if tests]
    print(f"{len(names)} files: {len(names) - len(red)} passed, {len(red) - len(new)} red before, {len(new)} broken here")
    return not new


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", metavar="REV", help="compare each red file with this revision")
    parser.add_argument("--list", action="store_true", help="print the files and stop")
    parser.add_argument("--built", action="store_true", help="run the files that need a build, after the build")
    arguments = parser.parse_args()
    if arguments.built:
        global SECONDS
        SECONDS = BUILT_SECONDS
        if chrome := shutil.which("google-chrome"):
            os.environ.setdefault("CHROME", chrome)
        return 0 if run(ROOT, list(NEEDS_BUILD), None) else 1
    names = chosen()
    if arguments.list:
        print(*names, sep="\n")
        return 0
    return 0 if light(ROOT, names, arguments.base) else 1


if __name__ == "__main__":
    sys.exit(main())
