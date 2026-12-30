"""Run the Rust checks of the native rows, or the test suites of one group.

With --group, every suite that docs/compatibility/runtime-suites.json puts in the group runs
whole, ignored tests included, with the inputs listed there. The run fails unless each suite
reports exactly the tests in its source, apart from the tests that the list skips. A suite that
executes no test is reported as NOT RUN, and the run fails.

Without --group, the named checks of the native rows run. A check is selected when compiler
output, and Compact 0.38.0 reference output where a recipe asks for it, supply every input. The
committed list names each selected check, and each other check with the reason to leave it out.
The run fails unless the rows still give that list and every selected test ran and passed.

The shards split either selection by test program.
"""
import argparse
from collections import defaultdict
import contextlib
from difflib import unified_diff
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import rust_test_inventory as rust  # noqa: E402

from paused_hosts import paused

SUITES = ROOT / "docs/compatibility/runtime-suites.json"
replay = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
COMPACT = {"COMPACTC", "COMPACT_RUNTIME"}
LIST = ROOT / "docs/compatibility/native-row-checks.txt"
RETAINED = {"assemble": "fresh proof keys", "keys": "fresh proof keys"}


def other_inputs(value):
    """Name the inputs of a recipe value that compiler and Compact output cannot supply."""
    if isinstance(value, list):
        return set().union(*map(other_inputs, value))
    if not isinstance(value, dict):
        return set()
    external = {value["external"]} - COMPACT if "external" in value else set()
    return {RETAINED[key] for key in RETAINED.keys() & value.keys()}.union(
        external, *map(other_inputs, value.values()))


def exclusion(inventory, name):
    """Say why a check is left out, or return None. Drop inputs that the check does not read."""
    recipes = inventory.recipes
    places = inventory.locations.get(name.split("::")[-1], [])
    if name in recipes["scripts"]:
        return "a script, not a Rust test"
    if len(places) != 1:
        return "no Rust test of this name" if not places else f"{len(places)} tests of this name"
    program, ignored, localnet = places[0]
    if localnet:
        return "needs a development ledger"
    recipe = recipes["tests"].get(name) or recipes["targets"].get(program, {})
    if ignored and not recipe:
        return "needs inputs that no recipe gives"
    needs = other_inputs(recipe)
    if needs and not ignored:
        # Other tests in the program need these inputs. This one runs without them.
        recipes["tests"][name] = {"env": {}}
        needs = set()
    return f"needs {', '.join(sorted(needs))}" if needs else None


def sort_checks(inventory):
    """Map each test program to its selected checks, and each other check to its reason."""
    found, excluded = defaultdict(list), {}
    for name in sorted({n for e in inventory.rows.values() for n in e["observation"]["checks"]}):
        if paused(name):
            excluded[name] = "paused-hosts"
        elif reason := exclusion(inventory, name):
            excluded[name] = reason
        else:
            found[inventory.locations[name.split("::")[-1]][0][0]].append(name)
    return dict(sorted(found.items())), excluded


def listing(checks, excluded):
    """Write the selection as text that shows a changed check as a changed line."""
    lines = [f"run {program} {name}" for program in checks for name in checks[program]]
    lines += [f"skip {name}: {reason}" for name, reason in sorted(excluded.items())]
    return "".join(f"{line}\n" for line in lines)


def shard_programs(checks, index, count):
    """Give each program to the shard with the fewest checks so far, largest program first."""
    shards = [[0, []] for _ in range(count)]
    for program in sorted(checks, key=lambda p: (-len(checks[p]), p)):
        shard = min(shards, key=lambda s: s[0])
        shard[0] += len(checks[program])
        shard[1].append(program)
    return sorted(shards[index - 1][1])


def build(programs, options):
    """Build the selected test programs a few at a time."""
    size = replay["BUILD_BATCH"]
    for start in range(0, len(programs), size):
        targets = []
        for program in programs[start:start + size]:
            targets += [program] if program == "--lib" else ["--test", program]
        replay["programs_for"](options, targets)


def check(runner, name):
    """Run one check. Return what went wrong, or None, and whether an earlier pass was reused."""
    try:
        _, step = runner.named_test(name)
    except replay["ReplayError"] as error:
        return str(error), False
    outcomes = [state for test, state in step["tests"].items()
                if test == name or test.rsplit("::", 1)[-1] == name]
    if step["ok"] and len(step["tests"]) == 1 and outcomes == ["ok"]:
        return None, step["reused"]
    log = (replay["STATE"] / step["log"]).read_text(errors="replace")
    return f"outcomes {outcomes}\n{log[-3000:]}", False


def run_checks(inventory, checks, programs):
    """Run every check of the given programs. Return the counts of new and reused passes."""
    replay["STATE"].mkdir(parents=True, exist_ok=True)
    ran, reused, failures = 0, 0, []
    with tempfile.TemporaryDirectory(dir=replay["STATE"], prefix="scratch-") as scratch:
        runner = replay["Runner"](inventory, Path(scratch))
        build(programs, replay["BUILD_OPTIONS"])
        for name in [name for program in programs for name in checks[program]]:
            problem, earlier = check(runner, name)
            if problem:
                print(f"FAILED {name}\n{problem}", flush=True)
                failures.append(name)
            else:
                ran, reused = ran + (not earlier), reused + earlier
                print(f"{'reused' if earlier else 'passed'} {name}", flush=True)
    return ran, reused, failures


@contextlib.contextmanager
def environment(inputs):
    """Set environment variables for one test program."""
    saved = {name: os.environ.get(name) for name in inputs}
    os.environ.update(inputs)
    try:
        yield
    finally:
        for name, value in saved.items():
            if value is None:
                del os.environ[name]
            else:
                os.environ[name] = value


def group_entries(registry, group):
    """Map each suite of a group to its entry there. A suite can be in more than one group."""
    return {suite: part for suite, entry in registry["suites"].items()
            for part in (entry if isinstance(entry, list) else [entry])
            if part.get("group") == group}


def group_checks(group):
    """Return the feature that a group builds with, and the tests that must pass.

    The feature is None for most groups. The tests are listed for each suite.
    """
    registry, sources, found = json.loads(SUITES.read_text()), rust.cargo_targets(), {}
    if group not in registry["groups"]:
        sys.exit(f"{SUITES.relative_to(ROOT)} has no group {group}")
    feature = registry["groups"][group].get("feature")
    for suite, entry in group_entries(registry, group).items():
        names = [test.name for test in rust.inventory({suite: sources[suite]})[suite]
                 if test.exists({feature})]
        if unknown := {*entry.get("only", []), *entry.get("skip", {})} - set(names):
            sys.exit(f"{suite} has no test {sorted(unknown)} that {group} builds")
        found[suite] = sorted(n for n in names if n in entry.get("only", names)
                              and n not in entry.get("skip", {}))
        if not found[suite]:
            sys.exit(f"group {group} runs no test of {suite}")
    return feature, found


def run_suite(runner, suite, entry, options):
    """Run one suite whole. Return its outcome, the seconds, its passed tests and its log."""
    chosen = [*entry.get("only", []),
              *(word for test in entry.get("skip", {}) for word in ("--skip", test))]
    recipes = runner.inventory.recipes["targets"]
    recipe = entry if "env" in entry else recipes.get(suite, {"env": {}})
    target = suite.split() if suite.startswith("--") else ["--test", suite]
    try:
        inputs = {name: runner.value(value, name) for name, value in recipe["env"].items()}
        with environment(inputs):
            step = replay["run_program"](suite, ["--include-ignored", "--exact", *chosen],
                                         options, target)
    except (replay["ReplayError"], OSError) as error:
        return "FAILED", 0, [], str(error)
    passed = sorted(name for name, state in step["tests"].items() if state == "ok")
    log = (replay["STATE"] / step["log"]).read_text(errors="replace")
    if replay["ran_nothing"](step):
        return "NOT RUN", step["seconds"], [], log
    return "passed" if step["ok"] else "FAILED", step["seconds"], passed, log


def run_group(inventory, group, feature, suites):
    """Run the given suites of a group. Return the names of those that failed or did not run."""
    listed = group_entries(json.loads(SUITES.read_text()), group)
    options = [*replay["BUILD_OPTIONS"], *(["--features", feature] if feature else [])]
    replay["STATE"].mkdir(parents=True, exist_ok=True)
    failures = []
    with tempfile.TemporaryDirectory(dir=replay["STATE"], prefix="scratch-") as scratch:
        selected = [listed[name] if "env" in listed[name] else inventory.recipes["targets"].get(name, {})
                    for name in suites]
        runner = replay["Runner"](inventory, Path(scratch), selected)
        build(list(suites), options)
        for suite, tests in suites.items():
            (runner.scratch / "journal").write_text("")
            outcome, seconds, passed, log = run_suite(runner, suite, listed[suite], options)
            if outcome == "passed" and passed != tests:
                outcome = "FAILED"
            print(f"{outcome} {suite}: {len(passed)} of {len(tests)} tests passed, {seconds} s",
                  flush=True)
            if outcome != "passed":
                print(f"passed {passed}, expected {tests}\n{log[-3000:]}", flush=True)
                failures.append(suite)
    return failures


def shard(text):
    index, count = map(int, text.split("/"))
    if not 1 <= index <= count:
        raise argparse.ArgumentTypeError(f"no shard {text}")
    return index, count


def run_group_shard(inventory, arguments):
    """Run or list one shard of a group."""
    feature, suites = group_checks(arguments.group)
    programs = shard_programs(suites, *arguments.shard)
    wanted = sum(len(suites[program]) for program in programs)
    print(f"{wanted} of {sum(map(len, suites.values()))} checks in {len(programs)} test programs",
          flush=True)
    if not wanted:
        sys.exit("nothing to run")
    if arguments.list:
        print("\n".join(name for program in programs for name in suites[program]))
        return
    chosen = {name: suites[name] for name in programs}
    if failures := run_group(inventory, arguments.group, feature, chosen):
        sys.exit(f"{len(failures)} suites failed or did not run: {failures}")


def run_rows(inventory, arguments):
    """Run one shard of the row checks, or list or rewrite the selection."""
    checks, excluded = sort_checks(inventory)
    current = listing(checks, excluded)
    if arguments.update:
        LIST.write_text(current)
    if arguments.list:
        print(current, end="")
    programs = shard_programs(checks, *arguments.shard)
    wanted = sum(len(checks[program]) for program in programs)
    print(f"{wanted} of {sum(map(len, checks.values()))} checks in {len(programs)} test programs; "
          f"{len(excluded)} other checks", flush=True)
    if difference := list(unified_diff(LIST.read_text().splitlines(), current.splitlines(),
                                       LIST.name, "current rows", lineterm="", n=0)):
        sys.exit("\n".join([*difference, "Review the changed checks, then run --update."]))
    if arguments.list or arguments.update:
        return
    if not wanted:
        sys.exit("nothing to run")
    ran, reused, failures = run_checks(inventory, checks, programs)
    print(f"{ran} of {wanted} checks ran and passed; {reused} reused an earlier pass")
    if ran + reused != wanted:
        sys.exit(f"{len(failures)} checks failed: {failures}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", help="group of whole suites to run instead of row checks")
    parser.add_argument("--shard", type=shard, default=(1, 1), metavar="K/N")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true", help="print the selection and stop")
    mode.add_argument("--update", action="store_true", help="rewrite the committed list")
    arguments = parser.parse_args()
    if arguments.group and arguments.update:
        parser.error("--update rewrites the list of row checks only")
    inventory = replay["Inventory"]()
    (run_group_shard if arguments.group else run_rows)(inventory, arguments)


if __name__ == "__main__":
    main()
