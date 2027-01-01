"""Run every Python and Node test file that no other step of a pull request runs.

  run-other-tests.py [--base REV] [--list] [--built]

The files are the test files of the repository without those that a pull request step or a script behind
it names. A new *.test.mjs file joins by itself. Other node:test imports need a named suite command.
With a base, a red file runs on the base too, and only a test
that fails here and not there is a fault of this change. A file that ends at the limit runs again alone first. The rest is named as RED BEFORE. When a file lacks
its build on both sides, a test that the base does not have is NOT JUDGED, and so is a new file that a workflow job
runs by name. A file that ends at the limit while it waits for
a build, and that a workflow job runs by name, is NOT JUDGED and does not run again. A file that builds the whole
library itself is NOT RUN, because the limit is too short for that. A file that ends well without one passed
test is NOT RUN too.

After a build, --built runs all of them without a base. tests/known-red-tests.json names the files that may still
be red, with the reason. The list can only shrink: a file that is green must leave it, and a new entry is refused.
One new entry can pass: it names its `tests`, and a commit since the base has the line `Known-red: FILE TEST STEP`
for each of them, with the step of the entry. Write the test as CLASS.TEST. It excuses those tests and no other
failure of the file, with a base too.
A red file that lacks a build, a proving parameter or a commit of the history is NOT PREPARED, also when it is on
the list: its result says nothing about the code, and the run is not green.
An entry names the evidence step that it waits for. Once that step is no longer open, the entry excuses nothing.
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
BUILT_SECONDS = 1500
CLEANUP_SECONDS = 5
KNOWN = "tests/known-red-tests.json"
OPEN = "docs/compatibility/pending-evidence.json"
ANNOUNCED = re.compile(r"^Known-red: (\S+) (\S.*?) (\S+)\s*$", re.MULTILINE)
UNFINISHED = "not finished in time"
NO_JOB = "no job runs it"
ELSEWHERE = "runs it, not on a pull request"
SLOWEST = 10
REMOVALS = 20
PAUSE = 0.5
BUILDS_ALL = re.compile(r'"lake", "build", "noctium"(?!.*cwd=self\.root)')
UNBUILT = re.compile(r"/\.lake/build/\S+\W+of module \S+ does not exist|No such file or directory: \S*/\.lake/build/|"
                     r"unknown module prefix 'Noctium'|Cannot find module '\S*/build/|build the compiler with `lake build` first")

BUILDING = re.compile(r"\[\d+/\d+\] (?:Built|Building|Running) Noctium\b")
UNPREPARED = re.compile(rf"(?:{UNBUILT.pattern}|No such file or directory: \S*/target/(?:debug|release)/|"
                        r"spawn(?:Sync)? \S*/(?:\.lake/build|target/(?:debug|release))/\S+ ENOENT|"
                        r"ENOENT: no such file or directory, \w+ '\S*/(?:\.lake/build|target/(?:debug|release))/|"
                        r"missing \S+ \(\d+ bytes\), run curl)[^\s'\")]*")
ASKED = re.compile(r"Command '?\['git', (.*)\]'? returned non-zero exit status 128|^fatal: (.*)$", re.MULTILINE)
COMMIT_ID = re.compile(r"\b[0-9a-f]{40}\b")
NODE_IMPORT = re.compile(r"""\b(?:from\s*|import\s*|(?:require|import)\s*\(\s*)["']node:test["']""")
NODE_SOURCE = re.compile(r"\.(?:[cm]?[jt]s|[jt]sx)$")
SHELL_TEST = re.compile(r"(?:^|/)tests?/.*\.sh$")
SHELL_CALL = re.compile(
    r"""(?:^|[;&|(!{]|\b(?:then|do|else|if|while|time)\s)\s*(?:\w+=\S*\s+)*"""
    r"""(?:(?:bash|sh|source|\.)\s+(?:--\w+\s+|-(?!\w*n)\w+\s+(?:(?<=[oO]\s)(?!noexec\b)\w+\s+)?)*)?"""
    r"""["']?(?:\./|\$\{?\w+\}?/)?([\w./-]+\.sh)(?=["'\s;&|)]|$)""", re.MULTILINE)
SHELL_TEXT = re.compile(r"""(?<=\s)#.*|\\.|'[^']*'|"(?:\\.|[^"\\])*["]""")
UNCALLED = "tests/uncalled-shell-tests.json"


def suite_nodes(root, suites):
    """Return the Node test paths run directly by long suites or their shell scripts."""
    texts = [command for commands in suites.values() for command in commands]
    scripts = [words[1] for command in texts if (words := command.split())[:1] in (["bash"], ["sh"])
               and len(words) > 1 and words[1].endswith(".sh")]
    texts.extend((root / name).read_text() for name in scripts)
    found = set()
    for text in texts:
        for line in text.splitlines():
            words = line.partition("#")[0].split()
            if words[:2] == ["node", "--test"]:
                found.update(words[2:])
            elif words[:1] == ["node"]:
                found.update(words[1:2])
    return found


def check_node_routes(specialized, routed):
    """Refuse imports of node:test outside the automatic runner and named suite commands."""
    missing = sorted(set(specialized) - routed)
    if missing:
        raise ValueError("No runner for node:test. Use *.test.mjs or name a Node command in a long suite: "
                         + ", ".join(missing))


def without_text(match):
    """Return what can start a script: of quoted text only a word, the value of -c or a substitution in double quotes."""
    text = match[0]
    command = re.search(r"\s-\w*c\s+$", match.string[:match.start()])
    if text[0] == "#":
        return ""
    substitution = text[0] == '"' and "$(" in text
    return text if command or substitution or not re.search(r"\s", text) else "''"


def called_shell(root, texts):
    """Return the shell scripts that these commands start, directly or through another one; a here-document counts too."""
    files, found, waiting = set(LISTER["tracked_files"](root)), set(), list(texts)
    while waiting:
        text = LISTER["SUITES"]["unfolded"](LISTER["SUITES"]["joined"](waiting.pop()))
        for name in SHELL_CALL.findall(SHELL_TEXT.sub(without_text, text)):
            if name in files and name not in found:
                found.add(name)
                waiting.append((root / name).read_text())
    return found


def check_shell_routes(root, suites, listed):
    """Refuse a shell test below a folder test or tests that nothing calls and no list explains."""
    texts = ["\n".join(step.blocks) for step in pull_request_steps.read(root, []).every]
    called = called_shell(root, [*texts, *(command for commands in suites.values() for command in commands)])
    paused = " ".join(paused_hosts.GROUP["commands"]).split()
    tests = {name for name in LISTER["tracked_files"](root) if SHELL_TEST.search(name)
             and name not in paused and not paused_hosts.paused(name)}
    if missing := sorted(tests - called - listed.keys()):
        raise ValueError(f"No caller for shell tests. Call each from a suite of scripts/long-checks.py, or give {UNCALLED} "
                         f"the reason: {', '.join(missing)}")
    if stale := sorted(listed.keys() - (tests - called)):
        raise ValueError(f"Called, paused or gone. Take these off {UNCALLED}: {', '.join(stale)}")


def selection(root=ROOT):
    """Separate automatic tests from Node imports needing a suite command."""
    steps = [(step.job, "\n".join(step.blocks)) for step in pull_request_steps.read(root, []).every]
    scripts = LISTER["SUITES"]["called_scripts"](root, steps)
    texts = [("", text) for _, text in steps]
    texts += [("", (root / name).read_text()) for name in scripts if name.endswith(".sh")]
    patterns = LISTER["named_patterns"](texts, root)
    paused = set(paused_gaps(root)["files"])
    files = LISTER["tracked_files"](root)
    found = [name for kind in KINDS for name in files
             if re.search(LISTER["KINDS"][kind], name) and name not in paused and not paused_hosts.paused(name)
             and not any(fnmatch(name, pattern) for pattern in patterns)]
    routed = set(found)
    routed.update(name for name in files if re.search(LISTER["KINDS"]["node"], name)
                  and any(fnmatch(name, pattern) for pattern in patterns))
    if not found:
        raise ValueError("every test file has a step. Remove this program and its step")
    return found, node_imports(root, files, routed)


def node_imports(root, files, routed):
    """Find Node tests outside automatic discovery and pull request commands."""
    return [name for name in files if name not in routed and NODE_SOURCE.search(name)
            and NODE_IMPORT.search((root / name).read_text())]


def chosen(root=ROOT):
    """Return the tests run without suite-specific arguments."""
    return selection(root)[0]


def other_jobs(root, name):
    """Name the workflow jobs that run a file, for a file that this program cannot judge."""
    jobs = {job for job, text in LISTER["SUITES"]["workflow_steps"](root)
            if any(fnmatch(name, pattern) for pattern in LISTER["named_patterns"]([("", text)], root))}
    return f"{', '.join(sorted(jobs))} {ELSEWHERE}" if jobs else NO_JOB


def program(root, name):
    """Say which script starts a file without tests, or return None."""
    if not name.endswith(".py") or re.search(r"^\s+def test", (root / name).read_text(), re.MULTILINE):
        return None
    call = re.compile(rf"(?:python3 (?:-B )?|executable, (?:\"-B\", )?\"){re.escape(name)}\b")
    starters = [file for file in LISTER["tracked_files"](root) if file.startswith("scripts/") and file.endswith((".py", ".sh"))
                and call.search((root / file).read_text())]
    return f"holds no test, {', '.join(starters)} starts it with arguments" if starters else None


def not_run(root, name):
    """Say why a file cannot run here, or return None. A file without tests needs a script that starts it."""
    if BUILDS_ALL.search((root / name).read_text()):
        return f"builds the whole library itself, {other_jobs(root, name)}"
    return program(root, name)


def prepare(root):
    """Compile the SDK that the Node tests import. The base needs the same, or its tests would all be red."""
    for command in PREPARE:
        done = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
        if done.returncode:
            raise ValueError(f"{' '.join(command)} failed\n{done.stdout[-2000:]}")


def limited(process, deadline=None):
    """Wait for a process and return its exit code, or None at the limit."""
    try:
        return process.wait(SECONDS if deadline is None else max(0, deadline - time.monotonic()))
    except subprocess.TimeoutExpired:
        return None


def descendants(process):
    """Return every process below this one, also one that left its group."""
    words = subprocess.check_output(["ps", "-A", "-o", "pid=,ppid="], text=True).split()
    children = {}
    for child, parent in zip(words[::2], words[1::2], strict=True):
        children.setdefault(int(parent), []).append(int(child))
    found = [process]
    for parent in found:
        found += children.get(parent, [])
    return found[1:]


def send(number, group, apart):
    """Send a signal to a process group and to the processes that left it."""
    for stop, target in [(os.killpg, group), *((os.kill, child) for child in apart)]:
        try:
            stop(target, number)
        except (ProcessLookupError, PermissionError):
            pass


def finished(command, root, deadline=None):
    """Run a command with a limit. Return its exit code, or None at the limit, and its output.

    At the limit it first gets a short time to remove its temporary folders. What it prints then does not count.
    Everything that it started ends with it. A build that lives on would write into a folder that is removed.
    """
    with tempfile.TemporaryFile("w+", errors="replace") as log:
        process = subprocess.Popen(command, cwd=root, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        code = limited(process) if deadline is None else limited(process, deadline)
        printed = os.fstat(log.fileno()).st_size
        apart = descendants(process.pid) if code is None else []
        if code is None:
            send(signal.SIGTERM, process.pid, apart)
            if limited(process, time.monotonic() + CLEANUP_SECONDS) is None:
                apart += descendants(process.pid)
        send(signal.SIGKILL, process.pid, apart)
        process.wait()
        if code is None:
            os.truncate(log.fileno(), printed)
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


def failures(root, name, deadline=None):
    """Run one file and return the names of its failed tests, with its output."""
    with tempfile.TemporaryDirectory() as folder:
        command, fault = python_command(root, name, Path(folder) / "report.json") if name.endswith(".py") else (
            ["node", "--test", "--test-reporter=tap", name], lambda code: WHOLE if code else None)
        code, output = finished(command, root, deadline)
        if code is None:
            return {UNFINISHED}, output
        if not (found := fault(code)):
            return set(), output
    return {python or node for python, node in FAILED.findall(output)} or {found}, output


def idle(root, name, output):
    """Return whether no test passed in a file that ended well."""
    if name.endswith(".py"):
        return "*" in runpy.run_path(str(root / "scripts/run-python-tests.py"))["NOT_RUN"].get(name, {})
    passed = int(re.findall(r"^# pass (\d+)$", output, re.MULTILINE)[-1])
    return passed == len(re.findall(rf"^ok \d+ - {re.escape(name)}$", output, re.MULTILINE))


def ended_well(root, name, output):
    """Return the line for a file without a failure."""
    return f"NOT RUN {name}: no test passed" if idle(root, name, output) else f"PASS {name}"


def each(root, names):
    """Run the files side by side, name the slowest and return the outcome of each."""
    def timed(name):
        started = time.monotonic()
        outcome = failures(root, name)
        return outcome, time.monotonic() - started

    started = time.monotonic()
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        found = dict(zip(names, pool.map(timed, names), strict=True))
    slowest = sorted(names, key=lambda name: -found[name][1])[:SLOWEST]
    print(f"{len(names)} files in {time.monotonic() - started:.0f} s in {root.name}. Slowest:",
          *(f"{name} {found[name][1]:.0f} s" for name in slowest), sep="\n  ", flush=True)
    return {name: outcome for name, (outcome, _) in found.items()}


def stopped_builds(root, found):
    """Return each file that ended at the limit while it waited for a build, with the job that has the build."""
    return {name: job for name, (failed, output) in found.items() if UNFINISHED in failed
            and (BUILDING.search(output) or UNBUILT.search(output)) and (job := other_jobs(root, name)) != NO_JOB}


def each_again_alone(root, names):
    """Run the files side by side, and one that ended at the limit once more alone, unless it waited for a build."""
    found = each(root, names)
    waiting = stopped_builds(root, found)
    for name in [name for name, (failed, _) in found.items() if UNFINISHED in failed and name not in waiting]:
        print(f"{name} ended at the limit and runs again alone")
        found |= each(root, [name])
    return found


def remove_copy(root, folder):
    """Remove the copy of the base, and name the folder when it stays after a short time."""
    subprocess.run(["git", "worktree", "remove", "--force", str(folder / "base")], cwd=root, capture_output=True, check=False)
    for _ in range(REMOVALS):
        shutil.rmtree(folder, ignore_errors=True)
        if not folder.exists():
            subprocess.run(["git", "worktree", "prune"], cwd=root, check=True)
            return
        time.sleep(PAUSE)
    print(f"LEFT BEHIND {folder}: it could not be removed", flush=True)


def on_base(root, base, names):
    """Return what fails in these files on the base, with its output. A file that the base lacks is not there."""
    folder = Path(tempfile.mkdtemp())
    copy = folder / "base"
    try:
        subprocess.run(["git", "worktree", "add", "--quiet", "--detach", str(copy), base], cwd=root, check=True)
        present = [name for name in names if (copy / name).is_file()]
        prepare(copy)
        return each(copy, present)
    finally:
        remove_copy(root, folder)


def beyond(failed, tests):
    """Return the failures that an entry does not excuse. An entry without named tests excuses its whole file."""
    return {item for item in failed if tests and not any(item == test or item.endswith(f".{test})") for test in tests)}


def new_failures(here, there):
    """Return the failures that the base does not have. A red file that ended at the limit cannot be compared."""
    return set() if here and there and UNFINISHED in here | there else here - there


def not_judged(root, base, name, tests):
    """Return the tests that this change adds. A name that the file does not spell out may be on the base too."""
    here, there = ((root / name).read_text(), subprocess.check_output(["git", "show", f"{base}:{name}"], cwd=root, text=True))
    written = {test: test.partition(" (")[0] if name.endswith(".py") else test for test in tests}
    return {test for test, word in written.items()
            if (word.startswith("test") or not name.endswith(".py")) and word in here and word not in there}


def run(root, names, base, known=None):
    """Run the files, print one line for each and return whether this change broke none.

    Known maps a file to its named tests that may be red.
    """
    known = known or {}
    prepare(root)
    left_out = {name: reason for name in names if (reason := not_run(root, name))}
    print("".join(f"NOT RUN {name}: {reason}\n" for name, reason in left_out.items()), end="")
    names = [name for name in names if name not in left_out]
    here = each_again_alone(root, names)
    waited = stopped_builds(root, here)
    red = [name for name, (failed, _) in here.items() if failed and name not in waited]
    there = on_base(root, base, red) if base and red else {}
    broken = {name: new_failures(here[name][0], there.get(name, (set(), ""))[0]) for name in red}
    unbuilt = {name for name, (_, output) in there.items() if UNBUILT.search(output) and UNBUILT.search(here[name][1])}
    unjudged = {name: not_judged(root, base, name, broken[name]) for name in unbuilt if broken[name]}
    broken |= {name: broken[name] - tests for name, tests in unjudged.items()}
    added = {name: other_jobs(root, name) for name in red if base and name not in there and UNBUILT.search(here[name][1])}
    broken |= {name: set() for name, job in added.items() if job != NO_JOB}
    excuses = {name: tests for name in known.keys() & {*red} if (tests := broken[name] - beyond(broken[name], known[name]))}
    broken |= {name: broken[name] - tests for name, tests in excuses.items()}
    well = {name: ended_well(root, name, here[name][1]) for name in names if name not in red and name not in waited}
    for name in names:
        if name in waited:
            print(f"NOT JUDGED {name}: it ended at the limit while it waited for a build, {waited[name]}")
        elif name in added:
            print(f"{'NOT JUDGED' if not broken[name] else 'NO JOB'} {name}: the file is new and needs a build, {added[name]}")
        elif name not in red:
            print(well[name])
        elif name in excuses:
            print("\n".join(f"KNOWN RED {name}: {test}, on {KNOWN}" for test in sorted(excuses[name])))
        elif not broken[name]:
            limit = UNFINISHED in here[name][0] | there[name][0]
            reason = f", needs a build, {other_jobs(root, name)}" if UNBUILT.search(here[name][1]) else ""
            print(f"RED BEFORE {name}: {UNFINISHED if limit else f'{len(here[name][0] - unjudged.get(name, set()))} failures, none is new'}{reason}")
    for name, tests in unjudged.items():
        print("".join(f"NOT JUDGED {name}: {test} is new and the file needs a build, {other_jobs(root, name)}\n"
                      for test in sorted(tests)), end="")
    for name, tests in broken.items():
        if tests:
            print(f"FAIL {name}", *sorted(tests), sep="\n  ")
            print(here[name][1][-4000:])
    new = [name for name, tests in broken.items() if tests]
    print(f"{len(names)} files: {sum(line.startswith("PASS") for line in well.values())} passed, {len(red) + len(waited) - len(new)} red before or not judged, {len(new)} broken here")
    return not new


def listed(known):
    """Return each listed file with each of its named tests. A file without named tests stands with None."""
    return {(name, test) for name, entry in known.items() for test in ("tests" in entry and entry["tests"]) or [None]}


def grown(root, base):
    """Return the files with an entry that neither the base has nor a commit since then announces.

    A base without the list has no say. An entry for a whole file cannot be announced.
    """
    shown = git(root, "show", f"{base}:{KNOWN}")
    if shown.returncode:
        return []
    known, before = json.loads((root / KNOWN).read_text()), listed(json.loads(shown.stdout))
    lines = ANNOUNCED.findall(git(root, "log", "--format=%B", f"{base}..HEAD").stdout)
    announced = {(name, test) for name, test, step in lines if name in known and known[name].get("step") == step}
    return sorted({name for name, test in listed(known) - before - announced if (name, None) not in before})


def excused(root):
    """Return the entries of the red list, and those whose step is closed."""
    waiting = {item["step"] for item in json.loads((root / OPEN).read_text())["pending"]}
    known = json.loads((root / KNOWN).read_text())
    closed = {name for name, entry in known.items() if "step" in entry and entry["step"] not in waiting}
    return {name: " ".join(filter(None, (entry.get("step"), entry["reason"]))) for name, entry in known.items()
            if name not in closed}, closed


def git(root, *arguments):
    return subprocess.run(["git", *arguments], cwd=root, capture_output=True, text=True, check=False)


def unprepared(root, output):
    """Name what the machine lacks for a red file: a build, a parameter, or a commit that a shallow clone left out."""
    lacks = {" ".join(found[0].split()) for found in UNPREPARED.finditer(output)}
    if git(root, "rev-parse", "--is-shallow-repository").stdout.strip() == "true":
        asked = {commit for words in ASKED.findall(output) for commit in COMMIT_ID.findall(" ".join(words))}
        lacks |= {f"commit {commit} is not in this shallow clone" for commit in asked
                  if git(root, "cat-file", "-e", f"{commit}^{{commit}}").returncode}
    return sorted(lacks)


def named_tests(root):
    """Return the tests that the red list names, for each file with an entry that still excuses."""
    known = json.loads((root / KNOWN).read_text())
    return {name: known[name]["tests"] for name in excused(root)[0] if known[name].get("tests")}


def run_built(root, names, known, closed=frozenset(), named=None):
    """Run every file after a build. Only a file or a named test of the list may be red, and only while it is red."""
    named = named or {}
    prepare(root)
    programs = {name: reason for name in names if (reason := program(root, name))}
    print("".join(f"NOT RUN {name}: {reason}\n" for name, reason in programs.items()), end="")
    here = each(root, [name for name in names if name not in programs])
    wrong = [f"FAIL {name}: it is in {KNOWN} and no test file of this run" for name in sorted(known.keys() - here.keys())]
    lacking = {name: lacks for name, (failed, output) in here.items() if failed and (lacks := unprepared(root, output))}
    for name, (failed, output) in here.items():
        if name in lacking:
            wrong.append("\n  ".join([f"NOT PREPARED {name}: the preparation is not complete", *lacking[name]])
                         + f"\n{output[-4000:]}")
        elif failed and name in known and not (extra := beyond(failed, named.get(name))):
            green = [test for test in named.get(name, []) if beyond(failed, [test]) == failed]
            wrong += [f"FAIL {name}: {test} is green. Take it off {KNOWN}" for test in green]
            print(f"KNOWN RED {name}: {known[name]}")
        elif name in closed:
            wrong.append(f"FAIL {name}: its step is closed. " + ("Repair it" if failed else f"Take it off {KNOWN}"))
        elif failed:
            wrong.append("\n  ".join([f"FAIL {name}", *sorted(extra if name in known else failed)]) + f"\n{output[-4000:]}")
        elif name in known:
            wrong.append(f"FAIL {name}: it is green. Take it off {KNOWN}")
        else:
            print(ended_well(root, name, output))
    print(*wrong, f"{len(here)} files, {len(known)} known red, {len(wrong) - len(lacking)} wrong, "
          f"{len(lacking)} not prepared", sep="\n")
    return not wrong


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", metavar="REV", help="compare each red file with this revision")
    parser.add_argument("--list", action="store_true", help="print the files and stop")
    parser.add_argument("--built", action="store_true", help="after a build, run all files without a base")
    arguments = parser.parse_args()
    names, specialized = selection()
    if not arguments.list:
        for name in specialized:
            print(f"SUITE {name}")
    if arguments.list:
        print("".join(f"{name}\n" for name in names), end="")
        return 0
    if arguments.built:
        global SECONDS
        SECONDS = BUILT_SECONDS
        if chrome := shutil.which("google-chrome"):
            os.environ.setdefault("CHROME", chrome)
        return 0 if run_built(ROOT, names, *excused(ROOT), named_tests(ROOT)) else 1
    if added := grown(ROOT, arguments.base) if arguments.base else []:
        print(f"FAIL {KNOWN} may only shrink. New, without a line Known-red: {', '.join(added)}")
        return 1
    return 0 if run(ROOT, names, arguments.base, named_tests(ROOT)) else 1


if __name__ == "__main__":
    sys.exit(main())
