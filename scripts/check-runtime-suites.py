#!/usr/bin/env python3
"""Check that a workflow job runs every runtime test suite, or that the list says why not.

  check-runtime-suites.py            check the workflows against the suites that Cargo builds
  check-runtime-suites.py --list     also print each suite with the jobs and tests that run it, and
                                     the tests that more than one job, script or group runs
  check-runtime-suites.py --unrun    only print each test that no job runs, unless the list names
                                     the program that starts it

The check fails when no job runs a suite and docs/compatibility/runtime-suites.json gives no
reason and owner issue for it. It also fails when a job names a suite but its filters select no
test, or select only ignored tests without --ignored or --include-ignored. When jobs run only some
tests of a suite, each other test needs a group or its own reason and owner issue in the list.

A live test needs a node, so no job runs it. Its entry in the list names in "startedBy" the program
or the file of live recipes that starts it. The check fails when that file does not exist or does
not start the test. A name in a comment or in a skip list does not count. "startedBy" does not say
that a run passed. The receipt of a run says that.

A test that runs twice does not fail the check. Another platform or feature set can justify it, and
the check does not compare those. It does not see a test that one job repeats in the same way.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import runpy
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import rust_test_inventory as rust  # noqa: E402
from code_rules.paused_workflow_gaps import differences, load as load_paused_gaps
from code_rules.paused_workflow_gaps import paused_file

STARTED_BY = runpy.run_path(str(ROOT / "scripts/started_by.py"))
REGISTRY = "docs/compatibility/runtime-suites.json"
NATIVE_CHECKS = "scripts/run-native-checks.py"
CARGO_TEST = re.compile(r"""\bcargo\b(?:["',\s]+\+[\d.]+)?["',\s]+test\b""")
CALL = re.compile(
    r"""(?:^|[\s;&|("'])((?:\./)?(?:[\w.-]+/)+[\w.-]+\.(?:sh|py))(?=["'\s;&|)]|$)""", re.M)
OTHER_CRATES = {"scripts/localnet10/counter/Cargo.toml"}
VALUE_OPTIONS = {"--target-dir", "--message-format", "--jobs", "-j", "--color",
                 "--profile", "--package", "-p"}
FLAGS = {"--locked", "--offline", "--frozen", "--no-run", "--no-fail-fast", "--quiet",
         "-q", "--release"}
HARNESS_FLAGS = {"--exact", "--ignored", "--include-ignored", "--list", "--nocapture",
                 "--show-output", "-q"}
HARNESS_VALUES = {"--color", "--format", "--test-threads"}


class CheckError(Exception):
    """An input that this check cannot read."""


@dataclass
class Command:
    """What one cargo test command selects."""

    place: str
    manifest: str = ""
    suites: list = field(default_factory=list)
    features: set = field(default_factory=set)
    filters: list = field(default_factory=list)
    skips: list = field(default_factory=list)
    harness: set = field(default_factory=set)

    def matches(self, name, patterns):
        if "--exact" in self.harness:
            return name in patterns
        return any(pattern in name for pattern in patterns)

    def selected(self, tests):
        """Return the tests that pass the filters, whether or not they are ignored."""
        return [t for t in tests if t.exists(self.features)
                and (not self.filters or self.matches(t.name, self.filters))
                and not self.matches(t.name, self.skips)]

    def runs(self, tests):
        """Return the names of the tests that the command really runs."""
        found = self.selected(tests)
        if "--include-ignored" in self.harness:
            return [t.name for t in found]
        return [t.name for t in found if t.ignored == ("--ignored" in self.harness)]


def joined(text):
    """Join continued lines and drop comment lines."""
    return re.sub(r"(?m)^\s*#.*$", "", re.sub(r"\\\n\s*", " ", text))


def unfolded(text):
    """Write each word with a list in braces as the words that it stands for."""
    fold = re.compile(r"(\S*)\{([^\s{}]*,[^\s{}]*)\}(\S*)")
    while match := fold.search(text):
        words = " ".join(match[1] + part + match[3] for part in match[2].split(","))
        text = text[:match.start()] + words + text[match.end():]
    return text


def expanded(line, text):
    """Replace shell variables that the same text sets to a plain word."""
    values = dict(re.findall(r"(?m)^\s*(?:export\s+)?(\w+)=([\w:.-]+)\s*$", text))
    return re.sub(r"\$\{?(\w+)\}?", lambda v: values.get(v[1], v[0]), line)


def unrolled(text):
    """Repeat the body of a loop over plain words, with each word in place of its variable."""
    def body(loop):
        copies = []
        for word in loop[2].split():
            copy = loop[3].replace(f"${{{loop[1]}%:*}}", word.rpartition(":")[0] or word)
            copies.append(re.sub(rf"\$(?:{loop[1]}\b|{{{loop[1]}}})", lambda _: word, copy))
        return "\n".join(copies)
    return re.sub(r"(?ms)^\s*for (\w+) in ([\w: -]+);\s*do$(.*?)^\s*done\b", body, text)


def cargo_commands(place, text):
    """Return each cargo test command in a shell text."""
    text, found = unrolled(joined(text)), []
    for line in text.splitlines():
        for start in CARGO_TEST.finditer(line):
            lexer = shlex.shlex(expanded(line[start.end():], text), posix=True,
                                punctuation_chars=True)
            lexer.whitespace_split = True
            words = []
            for word in lexer:
                if re.fullmatch(r"[();<>|&]+", word):
                    break
                words.append(word)
            command = parse_cargo(place, words)
            if command:
                found.append(command)
    return found


def parse_cargo(place, words):
    """Read the words after cargo test. A build or another crate gives None."""
    split = words.index("--") if "--" in words else len(words)
    command = Command(place)
    parse_options(command, iter(words[:split]))
    if command.manifest == "runtime/web/Cargo.toml":
        command.suites = ["noctium-witness-web/" + name for name in command.suites]
    if command.manifest in OTHER_CRATES:
        return None
    parse_harness(command, iter(words[split + 1:]))
    unread = [w for w in (*command.suites, *command.filters, *command.skips) if "$" in w]
    if unread:
        raise CheckError(f"{place}: cannot read the value of {unread[0]}")
    if "--no-run" in words or "--list" in command.harness:
        return None
    if not command.suites:
        raise CheckError(f"{place}: name the suites that cargo test runs")
    return command


def parse_options(command, words):
    for word in words:
        if word == "--features":
            command.features |= set(re.split(r"[, ]", next(words)))
        elif word == "--manifest-path":
            command.manifest = next(words)
        elif word in ("--test", "--example", "--bin"):
            name = next(words)
            command.suites.append(name if word == "--test" else f"{word} {name}")
        elif word == "--lib":
            command.suites.append(word)
        elif word in VALUE_OPTIONS:
            next(words)
        elif not word.startswith("-"):
            command.filters.append(word)
        elif word not in FLAGS:
            raise CheckError(f"{command.place}: cannot read cargo test option {word}")


def parse_harness(command, words):
    for word in words:
        if word == "--skip":
            command.skips.append(next(words))
        elif word in HARNESS_VALUES:
            next(words)
        elif word in HARNESS_FLAGS:
            command.harness.add(word)
        elif word.startswith("--test-threads="):
            continue
        elif word.startswith("-"):
            raise CheckError(f"{command.place}: cannot read test option {word}")
        else:
            command.filters.append(word)


def workflow_steps(root):
    """Return the job name and shell text of each run step."""
    script = ("puts JSON.dump(ARGV.to_h { |f| "
              "[File.basename(f, '.yml'), YAML.safe_load(File.read(f), aliases: true)] })")
    files = sorted(map(str, (root / ".github/workflows").glob("*.yml")))
    text = subprocess.run(["ruby", "-ryaml", "-rjson", "-e", script, *files],
                          capture_output=True, text=True, check=True).stdout
    return [(f"{name}:{job}", step["run"]) for name, workflow in json.loads(text).items()
            for job, body in workflow["jobs"].items()
            for step in body.get("steps", []) if "run" in step]


def called_scripts(root, steps):
    """Map each script that a step runs, directly or through a shell script, to its jobs."""
    found, queue = defaultdict(set), list(steps)
    while queue:
        job, text = queue.pop()
        for name in CALL.findall(unfolded(joined(text))):
            name = name.removeprefix("./")
            if (root / name).is_file() and job not in found[name]:
                found[name].add(job)
                if name.endswith(".sh"):
                    queue.append((job, (root / name).read_text()))
    return {name: jobs for name, jobs in found.items() if jobs}


def script_runs(root, name, entry, suites):
    """Return the tests that a listed script runs, after checking that it names them."""
    text = (root / name).read_text()
    if not entry["runs"] and not entry.get("reason"):
        raise CheckError(f"{name}: give a reason why this script runs no test")
    found = {}
    for suite, patterns in entry["runs"].items():
        names = [t.name for t in suites.get(suite, [])]
        found[suite] = []
        for pattern in patterns:
            matches = [n for n in names if n == pattern
                       or pattern.endswith("*") and n.startswith(pattern[:-1])]
            stem = pattern.rstrip("*")
            named = suite if not stem else stem.split("::")[-1] or stem
            if not matches or named not in text:
                raise CheckError(f"{name}: {suite} {pattern} is not a test that the script names")
            found[suite] += matches
    return found


def native_checks(root, steps):
    """Return the tests that each call of the native check runner selects, and its groups."""
    found, groups, module = [], {}, None
    for job, text in steps:
        for line in joined(text).splitlines():
            # With --list or --update the runner runs no test.
            if NATIVE_CHECKS not in line or re.search(r"--(?:list|update)\b", line):
                continue
            module = module or runpy.run_path(str(root / NATIVE_CHECKS))
            group = re.search(r"--group[ =](\S+)", line)
            if group:
                groups[group[1]] = job
                continue
            rows = module["sort_checks"](module["replay"]["Inventory"]())[0]
            found.append((job, rows))
    return found, groups


class Coverage:
    """Collects which jobs run which tests, and what is wrong with them."""

    def __init__(self, suites, registry):
        self.suites, self.registry = suites, registry
        self.jobs, self.problems = defaultdict(lambda: defaultdict(set)), []
        self.started = defaultdict(set)

    def add_command(self, command):
        for suite in command.suites:
            if suite not in self.suites:
                self.problems.append(f"{command.place} names {suite}, which has no tests")
                continue
            tests = self.suites[suite]
            if not command.selected(tests):
                self.problems.append(f"{command.place} names {suite} but selects no test in it")
            elif not command.runs(tests):
                self.problems.append(f"{command.place} selects only tests of {suite} that its "
                                     "--ignored or --include-ignored setting leaves out")
            self.add(suite, command.place, command.runs(tests))

    def add(self, suite, job, names):
        if names:
            self.jobs[suite][job] |= set(names)

    def add_scripts(self, root, called):
        listed = self.registry["scripts"]
        for name in sorted(called.keys() | listed.keys()):
            if name not in called:
                self.problems.append(f"{name} is listed, but no job runs it")
            elif name in listed:
                for suite, names in script_runs(root, name, listed[name], self.suites).items():
                    for job in called[name]:
                        self.add(suite, f"{job} {name}", names)
            elif CARGO_TEST.search((root / name).read_text()):
                self.problems.append(f"{name} runs cargo test for {min(called[name])}. "
                                     f"List the tests it runs in {REGISTRY}.")

    def add_native(self, rows, groups):
        for job, checks in rows:
            for suite, tests in checks.items():
                names = {t.name.split("::")[-1]: t.name for t in self.suites.get(suite, [])}
                functions = {test.split("::")[-1] for test in tests}
                self.add(suite, f"{job} rows", [names[f] for f in functions & names.keys()])
        for name, job in groups.items():
            if name not in self.registry["groups"]:
                self.problems.append(f"{job} runs unknown group {name}")
        for suite in self.registry["suites"].keys() & self.suites.keys():
            for entry in self.entries(suite):
                if entry.get("group") in groups:
                    self.add(suite, f"{groups[entry['group']]} {entry['group']}",
                             self.group_tests(suite, entry))

    def entries(self, suite):
        """Return the entries of a listed suite. A suite in several groups has a list of them."""
        entry = self.registry["suites"].get(suite, [])
        return entry if isinstance(entry, list) else [entry]

    def check_list(self):
        """Compare the suites that no job runs with the list."""
        for suite in sorted(self.suites.keys() | self.registry["suites"].keys()):
            entries = self.entries(suite)
            if suite not in self.suites:
                self.problems.append(f"{suite} is listed, but Cargo has no such suite with tests")
            elif not entries and suite not in self.jobs:
                self.problems.append(f"no job runs {suite}. Add it to a job, or list it with a "
                                     f"reason and an owner issue in {REGISTRY}.")
            for entry in entries if suite in self.suites else []:
                self.check_entry(suite, entry)

    def check_entry(self, suite, entry):
        if "group" in entry:
            self.check_group(suite, entry)
        elif suite in self.jobs:
            self.problems.append(f"{suite} is listed as not run, but {min(self.jobs[suite])} "
                                 "runs it. Remove the entry.")
        elif not explained(entry):
            self.problems.append(f"{suite} needs a reason and an owner issue")

    def check_tests(self):
        """Require a group or a listed reason for each test that jobs leave out of a suite."""
        listed = self.registry["tests"]
        for suite in sorted(listed.keys() | self.jobs.keys()):
            left = {t.name for t in self.missed_tests(suite)}
            for entry in self.entries(suite):
                left -= {*self.group_tests(suite, entry), *entry.get("skip", {})}
            for note in listed.get(suite, []):
                if idle := set(note["names"]) - left:
                    self.problems.append(f"{suite} {min(idle)} is listed as not run, but a job or "
                                         "group runs it, or it is no such test. Remove it.")
                if not explained(note):
                    self.problems.append(f"{suite} {note['names'][0]} needs a reason and an owner "
                                         "issue")
                left -= set(note["names"])
            if left:
                self.problems.append(f"no job runs {len(left)} tests of {suite}, such as "
                                     f"{min(left)}. Add them to a job or group, or list them with "
                                     f"a reason and an owner issue in {REGISTRY}.")

    def noted_tests(self):
        """Return each listed entry that gives a reason, with its suite and tests."""
        found = []
        for suite in self.registry["suites"].keys() & self.suites.keys():
            for entry in self.entries(suite):
                if "group" not in entry:
                    found.append((suite, [t.name for t in self.suites[suite]], entry))
                found += [(suite, [test], note) for test, note in entry.get("skip", {}).items()]
        for suite, notes in self.registry["tests"].items():
            found += [(suite, note["names"], note) for note in notes]
        return found

    def check_started(self, root):
        """Require that each program in "startedBy" starts the tests of its entry."""
        for suite, names, note in self.noted_tests():
            for name in names if "startedBy" in note else []:
                if wrong := STARTED_BY["problem"](root, note["startedBy"], suite, name):
                    self.problems.append(f"{suite} {name} has a wrong startedBy: {wrong}")
                else:
                    self.started[suite].add(name)

    def missed_tests(self, suite):
        """Return the tests that no job runs, if some job runs a part of the suite."""
        jobs = self.jobs.get(suite, {}).values()
        return [t for t in self.suites.get(suite, []) if jobs
                and not any(t.name in names for names in jobs)]

    def unrun_tests(self):
        """Return each test that no job runs and no "startedBy" program starts, with its suite."""
        ran = {suite: set().union(*jobs.values()) for suite, jobs in self.jobs.items()}
        return [(suite, test) for suite, tests in self.suites.items() for test in tests
                if test.name not in ran.get(suite, ()) and test.name not in self.started[suite]]

    def repeated_tests(self):
        """Map each set of places that run the same tests to those tests."""
        found = defaultdict(list)
        for suite, jobs in sorted(self.jobs.items()):
            for test in self.suites[suite]:
                places = tuple(sorted(job for job, names in jobs.items() if test.name in names))
                if len(places) > 1:
                    found[places].append(f"{suite} {test.name}")
        return found

    def check_groups(self, groups):
        for name, group in self.registry["groups"].items():
            if name in groups and "pending" in group:
                self.problems.append(f"{groups[name]} runs group {name}. Remove its pending note.")
            elif name not in groups and not explained(group.get("pending", {})):
                self.problems.append(f"no job runs group {name}, and it gives no pending reason "
                                     "and owner issue")

    def group_tests(self, suite, entry):
        """Return the tests of a suite that its group runs."""
        group = self.registry["groups"].get(entry.get("group"), {})
        return [t.name for t in self.suites[suite] if t.exists({group.get("feature")})
                and t.name in entry.get("only", [t.name]) and t.name not in entry.get("skip", {})]

    def check_group(self, suite, entry):
        if entry["group"] not in self.registry["groups"]:
            self.problems.append(f"{suite} is in unknown group {entry['group']}")
        elif not (chosen := self.group_tests(suite, entry)):
            self.problems.append(f"group {entry['group']} selects no test in {suite}")
        elif unknown := set(entry.get("only", [])) - set(chosen):
            self.problems.append(f"group {entry['group']} names {min(unknown)}, which is no test "
                                 f"that it can run in {suite}")
        names = {t.name for t in self.suites[suite]}
        for test, note in entry.get("skip", {}).items():
            if test not in names or not explained(note):
                self.problems.append(f"{suite} skips {test}, which is no test or has no reason "
                                     "and owner issue")


def explained(entry):
    return bool(entry.get("reason", "").strip()) and isinstance(entry.get("issue"), int)


def audit(root=ROOT):
    """Return the coverage of every suite and the problems found."""
    suites = rust.inventory(rust.cargo_targets(root))
    registry = json.loads((root / REGISTRY).read_text())
    coverage, steps = Coverage(suites, registry), workflow_steps(root)
    for job, text in steps:
        for command in cargo_commands(job, text):
            coverage.add_command(command)
    coverage.add_scripts(root, called_scripts(root, steps))
    rows, groups = native_checks(root, steps)
    coverage.add_native(rows, groups)
    coverage.check_list()
    coverage.check_tests()
    coverage.check_started(root)
    coverage.check_groups(groups)
    coverage.problems.extend(paused_gap_problems(coverage, root))
    return coverage


def paused_gap_problems(coverage, root=ROOT):
    manifest = load_paused_gaps(root)
    paused_python = set(coverage.registry["groups"]["paused-hosts"].get("python", []))
    unrun_files = runpy.run_path(str(root / "scripts/list-unrun-tests.py"))["unrun_files"](root)
    known = json.loads((root / "scripts/code_rules/known-hits.json").read_bytes())
    actual_files = {name for names in unrun_files.values() for name in names
                    if paused_file(name, paused_python)
                    and not known.get(name, {}).get("unrun-test-file", 0)}
    listed_files = set(manifest["files"])
    problems = differences("test file", listed_files, actual_files)
    listed_tests = {
        f"{row['path']}::{row['suite']}::{row['name']}" for row in manifest["rustTests"]
    }
    actual_tests = set()
    for suite, test in coverage.unrun_tests():
        paused = any(entry.get("group") == "paused-hosts"
                     and test.name in coverage.group_tests(suite, entry)
                     for entry in coverage.entries(suite))
        if paused:
            path = str(test.path.resolve().relative_to(root.resolve()))
            actual_tests.add(f"{path}::{suite}::{test.name}")
    problems.extend(differences("Rust test", listed_tests, actual_tests))
    return problems


def print_suites(coverage):
    for suite, tests in sorted(coverage.suites.items()):
        run = set().union(*coverage.jobs[suite].values()) if suite in coverage.jobs else set()
        groups = [entry.get("group", "listed") for entry in coverage.entries(suite)]
        places = sorted(coverage.jobs[suite]) if run else [f"none: {', '.join(groups)}"]
        print(f"{suite}: {len(run)} of {len(tests)} tests in {', '.join(places)}")
    for places, names in coverage.repeated_tests().items():
        print("\n  ".join([f"repeated in {', '.join(places)}:", *names]))


def print_unrun(coverage, root=ROOT):
    for suite, test in coverage.unrun_tests():
        print(f"{test.path.resolve().relative_to(root.resolve())}:{test.line}: {suite} {test.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--unrun", action="store_true",
                        help="only print each test that no job runs and no listed program starts")
    arguments = parser.parse_args()
    try:
        coverage = audit()
    except (CheckError, rust.InventoryError) as error:
        sys.exit(str(error))
    if arguments.unrun:
        print_unrun(coverage)
        return
    if arguments.list:
        print_suites(coverage)
    if coverage.problems:
        sys.exit("\n".join(coverage.problems))
    run = len(coverage.jobs)
    missed = [test for suite in coverage.jobs for test in coverage.missed_tests(suite)]
    repeated = sum(map(len, coverage.repeated_tests().values()))
    print(f"jobs run {run} of {len(coverage.suites)} suites. "
          f"The list explains the other {len(coverage.suites) - run}.\n"
          f"In those {run} suites no job runs {len(missed)} tests, "
          f"{sum(bool(t.ignored) for t in missed)} of them ignored. --list counts them by suite.\n"
          f"More than one job, script or group runs {repeated} tests. --list names them.")


if __name__ == "__main__":
    main()
