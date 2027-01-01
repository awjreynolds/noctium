#!/usr/bin/env python3
"""Run the checks of a pull request with Git, Python and Node. Changed SDK bundle inputs also need npm.

  required-checks.py [links] [pins] [quick] [--base REV]

`links` and `pins` are the jobs of links.yml and evidence-pins.yml, and both workflows only call
this program. `quick` reads its commands from the jobs quick* of ci.yml. It names each command that
stays out, with the reason. With a base it also names each test that a join of this branch lost, runs
the Node commands and the slow tests, and runs every test file without a step of its own in a clean
clone, which has no build. What needs npm packages runs in a second clean clone, which installs them.
Named quick without --base runs changed and related files with one 90-second budget.
Without a job it runs all three against origin/next, as before a push.
A test file joins `links` with the line EVERY_PULL_REQUEST = True and needs no other change.
It takes Rust from this project's own toolchain when no other is here. Without the code rules the last
line says so, because then "Changed lines and code rules" can still be red on GitHub.
Exit status 0: everything passed. 1: a check failed. 2: nothing failed, but a part did not run.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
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

import quick_commands

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ("scripts/check-markdown-links.py", "scripts/check-reader-pages.py")
NOTES = ("scripts/proofs/stop-trace.py", "stale")
MARK = re.compile(r"^EVERY_PULL_REQUEST = True$", re.M)
NEAR_MARK = re.compile(r"^\s*EVERY_PULL_REQUEST\b", re.M)
RULES = "scripts/check-code-rules.py"
TOOLCHAIN = "scripts/noctium-dev-env.sh"
GUIDE = "scripts/build-site.py"
BUNDLE_CHECK = "sdk/typescript/test/check-bundle-pins.py"
BUNDLE_INPUTS = (
    BUNDLE_CHECK, "sdk/typescript/src", "sdk/typescript/package.json", "sdk/typescript/package-lock.json",
    "sdk/typescript/tsconfig.json", "sdk/typescript/test/generated/TypedWitness.ScalarWitness.claim.ts",
    "sdk/typescript/test/proof/app.ts", "sdk/typescript/test/proof/recover.ts", "sdk/typescript/test/proof/scalar-fixture.mjs",
    "sdk/typescript/test/replay_graph.py", "sdk/typescript/test/replay_corpus.py", "sdk/typescript/test/replay_evidence.py",
    "sdk/typescript/test/shared-client.mjs", "sdk/node/transaction.mjs", "sdk/node/tests/localnet-replay.mjs",
    "sdk/node/tests/replay-worker.mjs", "sdk/web/transaction.mjs", "sdk/web/tests/witness-smoke.html",
    "sdk/web/tests/run-localnet.py", "sdk/web/tests/transaction-replay.mjs",
)
WORKFLOW_TESTS = (
    ("tests/test_rehearse_quick.py", "Reading.test_every_run_of_a_pull_request_job_is_a_step",
     "Reading.test_the_vocabulary_holds_nothing_that_no_workflow_uses",
     "Reading.test_a_filter_decides_as_on_the_hosted_computer",
     "Reading.test_example_replay_follows_the_sources_and_script", "Reading.test_the_last_job_requires_every_part",
     "Reading.test_a_slow_command_runs_for_a_file_behind_its_scripts"),
    ("tests/test_workflow_files.py",),
    ("tests/test_quick_jobs.py",),
    ("tests/test_paused_hosts.py", "PausedHosts.test_workflow_check_matches_current_paused_names",
     "PausedHosts.test_workflows_keep_node_and_exclude_package_commands"),
    ("tests/test_localnet10_images.py",),
    ("tests/test_library_builds.py", "EncodingBuildTests"),
    ("tests/test_sdk_qualification_stages.py", "QualificationStages.test_indexer_step_installs_the_block_reader_before_recording",
     "QualificationStages.test_hosted_job_uploads_only_the_public_records",
     "QualificationStages.test_workflow_requires_preflight_in_the_selected_policy_before_ledger",
     "QualificationStages.test_workflow_requires_browser_maintenance_after_the_ledger_replay",
     "QualificationStages.test_the_node_writer_is_terminated_only_on_request",
     "QualificationStages.test_ledger_replay_step_keeps_the_failure_and_the_summary"),
    ("tests/test_receipt_selection.py", "Selection.test_hosted_ignored_test_requires_its_pass"),
    ("tests/test_random_contracts.py", "Workflow"),
    ("tests/test_check_literals.py", "Literals.test_a_job_runs_every_replayed_checker"),
)
JOIN = "scripts/join-next.py"
OTHERS = "scripts/run-other-tests.py"
OWN_BUILD = ("LAKE_", "NOCTIUM_", "CARGO_TARGET_DIR", "ELAN_TOOLCHAIN", "PYTHONPATH", "NODE_PATH")
UNSETTLED = ("NOT ", "RED BEFORE")
BROKEN = ("FAIL ", "NO JOB ")
WORKERS = 6
NODE_LIMIT = 600
SHOWN = 25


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


def run_script(root, *command, env=None):
    done = subprocess.run([sys.executable, "-B", *command], cwd=root, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, check=False, env=env)
    return ("FAIL" if done.returncode else "PASS"), " ".join(command), done.stdout


def run_notes(root):
    """Run the program whose output asks for work before the step to main. A note is not red."""
    state, label, output = run_script(root, *NOTES)
    return ("NOTE" if state == "PASS" and output else state), label, output


def run_git(root, *command):
    done = git(root, *command)
    return ("FAIL" if done.returncode else "PASS"), f"git {' '.join(command)}", done.stdout + done.stderr


def run_test(root, name, env=None):
    runner = runpy.run_path(str(root / "scripts/run-python-tests.py"))
    reasons = runner["NOT_RUN"].get(name, {})
    counts, output = runner["run_file"](root / name, [test for test in reasons if test != "*"], env)
    if found := runner["problem"](counts, "*" in reasons):
        return "FAIL", f"{name} {found}", output
    return "PASS", f"{name}: {counts['passed']} passed, {counts['skipped']} skipped", output


def run_uv(root, command, env=None):
    done = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                          check=False, env=(env or os.environ) | {"UV_LOCKED": "true", "PYTHONDONTWRITEBYTECODE": "1"})
    return ("FAIL" if done.returncode else "PASS"), " ".join(command), done.stdout


def run_node(root, command, env=None):
    """Run a command of Node or npm. At the limit stop it with every process that it started."""
    label = " ".join(command)
    with subprocess.Popen(command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env,
                          start_new_session=True) as process:
        try:
            output, _ = process.communicate(timeout=NODE_LIMIT)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            return "FAIL", f"{label}: stopped after {NODE_LIMIT} s", process.communicate()[0]
    return ("FAIL" if process.returncode else "PASS"), label, output


def run_command(root, command, env=None):
    if command[0] == "node":
        outcome = run_node(root, command, env)
    elif command[0] == quick_commands.RUNNER:
        outcome = run_test(root, command[1], env)
    elif command[0] == "uv":
        outcome = run_uv(root, command, env)
    else:
        outcome = run_script(root, *command, env=env)
    if outcome[0] == "FAIL" and (tool := quick_commands.absent_tool(outcome[2])):
        file = quick_commands.file_of(command)
        return "NOT RUN", f"{file}: needs {tool}. Add it to NEEDS in scripts/quick_commands.py", ""
    return outcome


def bundle_pins(root):
    """Install missing SDK tools in a fresh checkout and check the rebuilt bundles against open evidence."""
    if not (root / quick_commands.PACKAGES).exists():
        command = ["npm", "ci", "--prefix", "sdk/typescript", "--ignore-scripts", "--no-audit", "--no-fund"]
        if not shutil.which("npm"):
            return "NOT RUN", f"{BUNDLE_CHECK}: needs npm", ""
        done = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
        if done.returncode:
            return "FAIL", " ".join(command), done.stdout
    return run_script(root, BUNDLE_CHECK, "--report-pending")


def changed_paths(root, base, *paths):
    """Return changed paths since the base or all tracked inputs without a branch point."""
    base = base or git(root, "merge-base", "origin/next", "HEAD").stdout.strip()
    command = ("diff", "--no-renames", "--name-only", base, "HEAD") if base else ("ls-files",)
    changed = git(root, *command, "-z", "--", *paths)
    if changed.returncode:
        raise ValueError(f"cannot compare check inputs with {base}: {changed.stderr.strip()}")
    return changed.stdout.split("\0")[:-1]


def changed_checks(root, base, jobs):
    """Return the extra guide, workflow and bundle checks for the changed files."""
    work = []
    if "pins" in jobs and changed_paths(root, base, *BUNDLE_INPUTS):
        if "quick" not in jobs or not npm_here(base):
            work.append(lambda: bundle_pins(root))
    if "links" not in jobs:
        return work
    paths = changed_paths(root, base, "docs/guide", "site", ".github/workflows")
    if "quick" not in jobs and any(path.startswith(("docs/guide/", "site/")) for path in paths):
        work.append(lambda: guide(root))
    if any(path.startswith(".github/workflows/") for path in paths):
        work.extend(lambda command=command: run_script(root, *command) for command in WORKFLOW_TESTS)
    return work


def links(root, base):
    """Return the work of the job `links`: the page scripts, the notes and every marked test."""
    marked = marked_tests(root)
    lost = lost_tests(root, base, marked) if base else []
    refused = [lambda name=name: ("FAIL", f"{name} lost its mark EVERY_PULL_REQUEST", "") for name in lost]
    return refused + [lambda name=name: run_script(root, name) for name in SCRIPTS] + [
        lambda: run_notes(root)] + [
        lambda name=name: run_test(root, name) for name in marked]


def pins(root, base):
    """Return the work of the job `pins`: every pin against its file and against the base."""
    return [lambda: run_script(root, "scripts/pending_evidence.py", *(["--base", base] if base else []))]


def guide(root):
    """Make the pages of the guide and compare each with its reviewed digest, as pages.yml does."""
    if shutil.which("pandoc") is None:
        return "LEFT OUT", f"{GUIDE}: needs pandoc", ""
    outcome = run_script(root, GUIDE)
    if wrong := re.search(r"expected (pandoc [\d.]+)", outcome[2]):
        return "LEFT OUT", f"{GUIDE}: needs {wrong[1]}", ""
    return outcome


def lost_in_joins(root, base):
    """Run the program that names each test that a join of this branch lost."""
    return run_script(root, JOIN, "--lost", "HEAD", "--since", base)


def clean_environment(root):
    """Return the environment without shared caches and without paths into this checkout, except its toolchain."""
    tools = tuple(f"{os.environ[name]}/" for name in ("CARGO_HOME", "RUSTUP_HOME") if os.environ.get(name))

    def outside(part):
        real = f"{Path(part).resolve()}/" if part.startswith("/") else ""
        return f"{part}/".startswith(tools) or not any(f"{root}/" in text for text in (f"{part}/", real))

    kept = {name: ":".join(filter(outside, value.split(":"))) for name, value in os.environ.items()
            if not name.startswith(OWN_BUILD)}
    return {name: value for name, value in kept.items() if value or not os.environ[name]}


@contextmanager
def clean_clone(root):
    """Give a new clone of the commit, without any build output, and what Git said if it failed."""
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as folder:
        copy = Path(folder).resolve() / "clone"
        cloned = git(root, "clone", "--quiet", "--shared", "--no-checkout", str(root), str(copy))
        checked = git(copy, "checkout", "--quiet", "--detach", git(root, "rev-parse", "HEAD").stdout.strip()
                      ) if not cloned.returncode else cloned
        yield copy, checked.stderr if checked.returncode else ""


def with_packages(root, commands):
    """Install the npm packages that these commands need in a clean clone and run the commands there."""
    folders = {quick_commands.LEFT_OUT[quick_commands.file_of(command)].removeprefix(quick_commands.NPM)
               for command in commands}
    env = clean_environment(root)
    with clean_clone(root) as (copy, wrong):
        if wrong:
            return "FAIL", "a clean clone for the npm packages", wrong
        for folder in sorted(folders):
            install = ("npm", "ci", "--prefix", folder, "--ignore-scripts", "--no-audit", "--no-fund", "--prefer-offline")
            state, label, output = run_node(copy, install, env)
            if state == "FAIL":
                return "NOT RUN", f"{label}\n{output}", ""
        outcomes = [run_command(copy, command, env) for command in commands]
    worst = next((state for state in ("FAIL", "NOT RUN") if any(state == one[0] for one in outcomes)), "PASS")
    chosen = [outcome for outcome in outcomes if outcome[0] == worst]
    return worst, "; ".join(label for _, label, _ in chosen), "".join(output for _, _, output in chosen)


def in_clean_clone(root, base):
    """Run every test file without a step of its own where no build output is, as a hosted job does."""
    command = [sys.executable, "-B", OTHERS, "--base", git(root, "rev-parse", base).stdout.strip()]
    state, _, names = run_script(root, *command[2:], "--list")
    label = f"{OTHERS} in a clean clone: {len(names.splitlines())} files"
    if state == "FAIL" or not names:
        return state, label, names
    with clean_clone(root) as (copy, wrong):
        if wrong:
            return "FAIL", label, wrong
        done = subprocess.run(command, cwd=copy, env=clean_environment(root), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, check=False)
    lines = done.stdout.splitlines(keepends=True)
    if done.returncode:
        return "FAIL", label, "".join([*lines, *(line for line in lines if line.startswith(BROKEN))])
    unsettled = [line for line in lines if line.startswith(UNSETTLED)]
    return ("NOTE" if unsettled else "PASS"), label, "".join(unsettled)


def npm_here(base):
    """Return whether this run has a base and this computer can install npm packages."""
    return bool(base and shutil.which("node") and shutil.which("npm"))


def referenced(text):
    """Return literal file names and module names in Python imports."""
    names = set(re.findall(r"[\w-]+(?:\.[\w-]+)*", text))
    for line in re.findall(r"^\s*(?:from|import)\s+((?:[^#;(\n]|\([^)]*\))+)", text, re.M):
        names.update(word + ".py" for word in re.findall(r"\w+", line))
    return names


def changed_tests(root, runner, paths, seconds=90):
    """Run the changed part of the other tests under one deadline."""
    if all(path.startswith("docs/") for path in paths):
        return []
    scripts = {path for path in paths if path.startswith("scripts/") and not path.endswith((".md", ".json"))}
    selected, matched = [], set()
    for name in runner["selection"](root)[0]:
        words = referenced((root / name).read_text()) if scripts else set()
        hits = {path for path in scripts if Path(path).name in words}
        matched.update(hits)
        if hits or name in paths:
            selected.append(name)

    known, _ = runner["excused"](root)
    named = runner["named_tests"](root)
    deadline = time.monotonic() + seconds

    def check(name):
        if time.monotonic() >= deadline:
            return "LEFT OUT", f"{name}: shared {seconds}s limit before start", ""
        if reason := runner["not_run"](root, name):
            return "LEFT OUT", f"{name}: {reason}", ""
        try:
            failed, output = runner["failures"](root, name, deadline)
        except FileNotFoundError as error:
            return "LEFT OUT", f"{name}: {error}", ""
        if runner["UNFINISHED"] in failed:
            return "LEFT OUT", f"{name}: shared {seconds}s limit", ""
        if failed:
            if missing := runner["unprepared"](root, output):
                return "LEFT OUT", f"{name}: {', '.join(missing)}", ""
            if name in known and not runner["beyond"](failed, named.get(name)):
                return "KNOWN RED", f"{name}: {known[name]}", ""
            return "FAIL", name, output
        if runner["idle"](root, name, output):
            return "LEFT OUT", f"{name}: no test passed", ""
        return "PASS", name, ""

    notes = [("NOTE", f"{path}: no test names this script", "") for path in sorted(scripts - matched)]
    with ThreadPoolExecutor(WORKERS) as pool:
        return notes + list(pool.map(check, selected))


def quick(root, base):
    """Return the work of the jobs quick* that this computer can do and no other job here does."""
    commands, other = quick_commands.read(root, base)
    if unknown := quick_commands.stale(commands):
        raise ValueError(f"no quick job of ci.yml runs {', '.join(unknown)}. Correct scripts/quick_commands.py")
    marked = {*marked_tests(root), "scripts/pending_evidence.py"}
    packaged, slow = [], []
    work = [lambda line=line: ("LEFT OUT", f"{line}: not one Python or Node command", "") for line in other]
    if base:
        work.append(lambda: run_git(root, "diff", "--check", base, "HEAD"))
    if base and (root / JOIN).is_file():
        work.append(lambda: lost_in_joins(root, base))
    if base and (root / OTHERS).is_file():
        slow.append(lambda: in_clean_clone(root, base))
    if (root / GUIDE).is_file():
        work.append(lambda: guide(root))
    for command in commands:
        if quick_commands.file_of(command) in marked:
            continue
        chosen, left = quick_commands.choose(command, base, npm_here(base))
        if left:
            work.append(lambda left=left: ("LEFT OUT", left, ""))
        why = quick_commands.LEFT_OUT.get(quick_commands.file_of(command), "")
        if chosen and why.startswith(quick_commands.NPM):
            packaged.append(chosen)
        elif chosen:
            (slow if why else work).append(lambda chosen=chosen: run_command(root, chosen))
    return slow + ([lambda: with_packages(root, packaged)] if packaged else []) + work


def use_toolchain(root):
    """Add the variables of this project's toolchain when no Rust is on the path."""
    if shutil.which("cargo") or not shutil.which("bash") or not (root / TOOLCHAIN).is_file():
        return
    done = subprocess.run(["bash", "-c", 'source "$1" >&2 && env -0', "bash", str(root / TOOLCHAIN)],
                          capture_output=True, text=True, check=False)
    os.environ.update(line.split("=", 1) for line in done.stdout.split("\0") if "=" in line)


JOBS = {"links": links, "pins": pins, "quick": quick}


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
        work = changed_checks(root, base, jobs) + [part for job in jobs for part in JOBS[job](root, base)]
    except ValueError as error:
        print(f"FAIL {error}\nREQUIRED CHECKS NOT GREEN")
        return 1
    with ThreadPoolExecutor(WORKERS) as pool:
        pending = pool.map(lambda part: part(), work)
        outcomes = []
        if "quick" in jobs and not base and (root / OTHERS).is_file():
            try:
                runner = runpy.run_path(str(root / OTHERS))
                outcomes = changed_tests(root, runner, changed_paths(root, base))
            except ValueError as error:
                outcomes.append(("FAIL", OTHERS, str(error)))
        outcomes.extend(pending)
    for state, label, output in outcomes:
        print(state, label)
        if state == "FAIL":
            print("".join(output.splitlines(keepends=True)[-SHOWN:]), end="")
        if state == "NOTE":
            print(output, end="")
    left = [job for job in JOBS if job not in jobs]
    print("".join(f"NOT RUN {job}: not asked for\n" for job in left), end="")
    if any(state == "FAIL" for state, _, _ in outcomes):
        print("REQUIRED CHECKS NOT GREEN")
        return 1
    if any(state == "NOT RUN" for state, _, _ in outcomes):
        print("REQUIRED CHECKS NOT GREEN")
        return 2
    head = git(root, "rev-parse", "HEAD").stdout.strip()
    out = sum(state == "LEFT OUT" for state, _, _ in outcomes)
    if out:
        print(f"{out} commands of ci.yml did not run here. GitHub runs them.")
    ruled = not any(label.startswith(f"{RULES}:") for _, label, _ in outcomes)
    print(f"{' and '.join(jobs)} passed" if left else
          f"REQUIRED CHECKS GREEN {head}{'' if ruled else ', but the code rules did not run'}")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("jobs", nargs="*", metavar="JOB", help="links, pins or quick, without a name all")
    parser.add_argument("--base", metavar="REV", help="the branch that the pull request goes into")
    arguments = parser.parse_args()
    if unknown := set(arguments.jobs) - set(JOBS):
        parser.error(f"unknown job {', '.join(sorted(unknown))}")
    use_toolchain(ROOT)
    base = arguments.base or (None if arguments.jobs else "origin/next")
    return run(ROOT, arguments.jobs or list(JOBS), base)


if __name__ == "__main__":
    sys.exit(main())
