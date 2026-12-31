"""Run the planted faults that a change can lose, before the change is merged.

A fault is chosen when the change touches one of four things: its file in Noctium/, its test in
tests/, its answer in the fault tables, or the fault itself. Faults with a changed answer, a changed
check or a changed fault go first. Then those with a changed file and a changed test, then a changed
test, then a changed file. Within one such level the files take turns.

It does not see a fault that is lost through another file, such as a module between the two or the
programs that plant the fault. Only the long check `planted-faults` runs every fault.
Exit status 0: every fault that ran was caught. 1: a fault was not caught, or none could run.
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from itertools import zip_longest
from pathlib import Path
from typing import NamedTuple

from lean_mutation_result import location

ROOT = Path(__file__).resolve().parents[1]
PLANT = ("python3", "-B", "scripts/lean-mutations.py", "--reserve")
WORKERS = 2
FIRST_GUESS = 150
LEVELS = ("answer, check or fault changed", "file and test changed", "test changed", "file changed")
READ = """
import json, pathlib, runpy, sys
sys.path.insert(0, sys.argv[1])
table = runpy.run_path(str(pathlib.Path(sys.argv[1], "lean-mutations.py")))
suites = table["suites"] | table["frontend_suites"]
print(json.dumps({key: {
    "file": f"Noctium/{fault[0]}.lean", "test": f"tests/{suites[key]}.lean", "check": table["checks"][key][0],
    "content": [fault[1:], suites[key], table["checks"][key], sorted(table["secondary"][key].items()),
                table["library"].get(key), table["silent"].get(key)],
} for key, fault in table["faults"].items()}, default=str))
"""


class Choice(NamedTuple):
    key: str
    level: int
    file: str


def git(*arguments):
    return subprocess.run(["git", *arguments], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def catalogue(scripts):
    """Return the file, the test, the check and the content of every fault in a scripts folder."""
    run = subprocess.run([sys.executable, "-B", "-c", READ, str(scripts)], cwd=ROOT, capture_output=True, text=True, check=True)
    return json.loads(run.stdout)


def base_catalogue(base):
    """Return the faults of the base, or none when the base has no readable tables."""
    with tempfile.TemporaryDirectory() as folder:
        packed = subprocess.run(["git", "archive", base, "scripts"], cwd=ROOT, capture_output=True, check=True).stdout
        subprocess.run(["tar", "-x", "-C", folder], input=packed, check=True)
        try:
            return catalogue(Path(folder, "scripts"))
        except subprocess.CalledProcessError as error:
            print(f"The fault tables of the base cannot be read, so every fault counts as changed.\n{error.stderr}")
            return {}


def check_text(source, anchor):
    """Return the lines around a check up to the next empty ones, or None without exactly one such check."""
    try:
        line = location(source, anchor) - 1
    except ValueError:
        return None
    lines = source.splitlines()
    first = last = line
    while first and lines[first - 1].strip():
        first -= 1
    while last + 1 < len(lines) and lines[last + 1].strip():
        last += 1
    return "\n".join(lines[first:last + 1])


def choose(now, before, changed, new_text, old_text):
    """Return the faults that a change touches, the most exposed first."""
    contents = [fault["content"] for fault in before.values()]
    chosen = []
    for key, fault in now.items():
        file, test = fault["file"] in changed, fault["test"] in changed
        text = check_text(new_text(fault["test"]), fault["check"]) if test else ""
        if fault["content"] not in contents or text is None or text not in old_text(fault["test"]):
            level = 0
        elif file or test or before.get(key, fault)["file"] != fault["file"]:
            level = 1 if file and test else 2 if test else 3
        else:
            continue
        chosen.append(Choice(key, level, fault["file"]))
    return [choice for level in range(len(LEVELS)) for choice in in_turn([c for c in chosen if c.level == level])]


def in_turn(chosen):
    """Take one fault of each file, then the next of each."""
    files = {}
    for choice in chosen:
        files.setdefault(choice.file, []).append(choice)
    return [choice for row in zip_longest(*files.values()) for choice in row if choice]


def selection(base):
    """Return the chosen faults, the number of all faults and the names that the change took out."""
    changed = set(git("diff", "--no-renames", "--name-only", "-z", base, "HEAD").split("\0"))
    known = set(git("ls-tree", "-r", "--name-only", "-z", base, "tests").split("\0"))
    now, before = catalogue(ROOT / "scripts"), base_catalogue(base)
    old = {}

    def old_text(name):
        if name not in old:
            old[name] = git("show", f"{base}:{name}") if name in known else ""
        return old[name]

    chosen = choose(now, before, changed, lambda name: (ROOT / name).read_text(), old_text)
    return chosen, len(now), [key for key in before if key not in now]


def run_all(keys, library, reserve, deadline, plant=subprocess.run):
    """Run the faults in order until the next one would pass the deadline. Return what each gave."""
    longest = [FIRST_GUESS]
    measured = []

    def one(key):
        started = time.monotonic()
        if started + max(measured or longest) > deadline:
            return None
        result = plant([*PLANT, str(reserve), "--lib", str(library), key], cwd=ROOT, capture_output=True, text=True)
        measured.append(time.monotonic() - started)
        rows = [line for line in result.stdout.splitlines() if line.startswith(f"{key} ")]
        print("LOST  " if result.returncode else "CAUGHT", f"{measured[-1]:.0f}s", *(rows or [key]), flush=True)
        if result.returncode:
            print(result.stdout + result.stderr, flush=True)
        return not result.returncode

    with ThreadPoolExecutor(WORKERS) as pool:
        return dict(zip(keys, pool.map(one, keys), strict=True))


def verdict(chosen, results):
    """Print what ran and what did not, and return the exit status."""
    lost = [key for key, caught in results.items() if caught is False]
    left = [choice.key for choice in chosen if results.get(choice.key) is None]
    ran = len(chosen) - len(left)
    print(f"{ran} of {len(chosen)} chosen faults ran, {len(lost)} not caught")
    if left:
        text = f"{len(left)} chosen faults did not run here. The long check planted-faults must run them: {' '.join(left)}"
        print(f"::warning title=Planted faults left for the long check::{text}" if "GITHUB_ACTIONS" in os.environ else text)
    if lost:
        print("NOT CAUGHT:", *lost)
    return int(bool(lost) or not ran)


def main():
    started = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="origin/next", metavar="REV", help="what the change is compared with")
    parser.add_argument("--minutes", type=float, default=14, help="no fault starts that would end later")
    parser.add_argument("--reserve", type=int, default=5, metavar="GIB", help="free disk space below which nothing starts")
    parser.add_argument("--list", action="store_true", help="print the chosen faults and run none")
    arguments = parser.parse_args()
    chosen, total, gone = selection(git("merge-base", arguments.base, "HEAD").strip())
    print(f"{len(chosen)} of {total} planted faults have a file, test, check or table row that this change touches")
    for number, level in enumerate(LEVELS):
        if keys := [choice.key for choice in chosen if choice.level == number]:
            print(f"  {level}: {' '.join(keys)}")
    if gone:
        print("Names that this change took out:", *gone)
    print("A fault that is lost through any other file shows only in the long check planted-faults", flush=True)
    if arguments.list or not chosen:
        return 0
    keys = [choice.key for choice in chosen]
    (ROOT / "build/experiments").mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as folder:
        library = Path(folder, "library")
        subprocess.run([*PLANT, str(arguments.reserve), "--prepare", str(library), *keys], cwd=ROOT, check=True)
        print(f"Library compiled after {time.monotonic() - started:.0f}s", flush=True)
        return verdict(chosen, run_all(keys, library, arguments.reserve, started + 60 * arguments.minutes))


if __name__ == "__main__":
    sys.exit(main())
