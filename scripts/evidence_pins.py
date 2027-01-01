#!/usr/bin/env python3
"""Read every file digest that an evidence tool holds and compare it with the files of this checkout.

A digest is stale when it belongs to an earlier version of a file that has changed since, or of a file that is gone
while no other file has its bytes. A digest beside a path has to be the digest of that path. A pin table with a
malformed digest or with a path that never existed is broken and can never be open. A pin that changed since the base
stays unverified until docs/compatibility/pin-runs.json has a run of its step with exactly these pins. Digests that
never belonged to a tracked file, such as proof exports, emissions and packages, are counted but not compared.
"""
import argparse
import ast
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

import evidence_hosted
from evidence_overlap import CODE, Reads

ROOT = Path(__file__).resolve().parents[1]
GRAPH = "scripts/evidence-graph.json"
DRIVER = "scripts/evidence-steps.sh"
INPUTS = "scripts/proofs/reviewed-inputs.json"
EMISSIONS = "scripts/proofs/reviewed-emissions.json"
CORE = "docs/review/core/sources.json"
RECORDS = "scripts/record-pins/"
RUNS = "docs/compatibility/pin-runs.json"
REPLAY = "scripts/proofs/replay-sdk-scalar.sh"
CORE_STEP = "R6-core"
ABSENT = "0" * 64
READER = "R16-review"
READERS = 4
FOLDERS = {"scripts/proofs/run-native-assurance.py": "runtime/tests/"}
HISTORICAL = {"scripts/proofs/private-claim-host-conformance.py":
              "keep the digest, it names a historical publication input. Run python3 -B "
              "scripts/proofs/private-claim-host-conformance.py and review publicationInputMatches"}
PAIRS = {"RETAINED": "REPORT", "SOURCE": "SOURCE_SHA256", "FRAME": "FRAME_SHA256",
         "REPLAY_RECEIPT": "REPLAY_RECEIPT_SHA256"}
DIGEST = re.compile(r"(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])")
HEX = re.compile(r"[0-9a-f]{32,}")
NEARLY = re.compile(r"(?<![0-9a-zA-Z])(?=[0-9]*[a-f])[0-9a-f]{56,72}(?![0-9a-zA-Z])")
KEYED = re.compile(r"""["']([\w./-]+)["']\s*:\s*["']([0-9a-f]{64})["']""")
SUMMED = re.compile(r"""(?<![0-9a-f])([0-9a-f]{64})\s+["']?([\w./-]+)""")
PIN_NAME = re.compile(r"(?:SHA256|DIGEST|PIN)$")
CHECKER = re.compile(r"scripts/proofs/(?:check-[a-z-]+|sdk-operation-coverage)\.py")
SHELL = re.compile(r"scripts/proofs/[a-z-]+\.sh")
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (Noctium[\w.]*)", re.M)


@dataclass(frozen=True, order=True)
class Pin:
    """One pin that needs work, with the file it stands for and the step that renews it."""

    step: str
    path: str
    holder: str
    pinned: str
    actual: str
    renewal: str
    state: str = "stale"

    @property
    def record(self):
        return f"pin:{self.holder}#{self.path}@{self.pinned[:12]}"

    def __str__(self):
        if self.state == "broken":
            return f"{self.path}: {self.holder} is broken here, {self.actual}. Step {self.step} reads it: {self.renewal}"
        if self.state == "unverified":
            held = f"now pins {self.pinned}, but {RUNS} has no run of {self.step} with these pins"
        elif self.state == "removed":
            held = f"no longer pins it, and {RUNS} has no run of {self.step} without it"
        elif self.pinned == ABSENT:
            held = f"does not pin this file that a pinned source imports, the file has {self.actual}"
        else:
            held = f"pins {self.pinned}, the file has {self.actual}"
        return f"{self.path}: {self.holder} {held}. Step {self.step} renews it. After a review: {self.renewal}"


def renewal(step, node, holder=""):
    if holder in HISTORICAL:
        return HISTORICAL[holder]
    if step == READER:
        return "correct the digest in the file that holds it"
    if step in evidence_hosted.STEPS:
        suite = evidence_hosted.STEPS[step].suite
        return (f"correct the digest, push it, run gh workflow run long-checks.yml --ref BRANCH -f commit=FULL_ID "
                f"-f suite={suite} and record the run with python3 -B scripts/pending_evidence.py --renew {step} "
                "--run NUMBER")
    if node.get("port") or node.get("not_run"):
        return "python3 -B scripts/refresh-evidence.py --base REV, because the step needs the whole refresh"
    return (f"correct the digest, commit it, run python3 -B scripts/refresh-evidence.py --touched HEAD --step {step} "
            f"and record the run with python3 -B scripts/pending_evidence.py --renew {step}")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def repeated(names):
    return sorted(name for name, count in Counter(names).items() if name is not None and count > 1)


def unique(items):
    if found := repeated([name for name, _ in items]):
        raise ValueError(f"duplicate evidence field: {', '.join(found)}")
    return dict(items)


def parse(data):
    return json.loads(data, object_pairs_hook=unique)


def git(root, *args):
    return subprocess.run(["git", *args], cwd=root, capture_output=True, check=True).stdout


def contents(root, blobs, read=sha):
    """Return what read makes of each git blob, read as a stream. A missing blob is left out."""
    found = {}
    with tempfile.TemporaryFile() as wanted:
        wanted.write(("\n".join(blobs) + "\n").encode())
        wanted.seek(0)
        with subprocess.Popen(["git", "cat-file", "--batch"], cwd=root, stdin=wanted, stdout=subprocess.PIPE,
                              bufsize=1 << 20) as run:
            for blob in blobs:
                line = run.stdout.readline().decode().rstrip("\n")
                if line.endswith(" missing"):
                    continue
                _, kind, size = line.rsplit(" ", 2)
                data = run.stdout.read(int(size) + 1)[:-1]
                if kind == "blob":
                    found[blob] = read(data)
    if run.returncode:
        raise subprocess.CalledProcessError(run.returncode, run.args)
    return found


def earlier(root):
    """Return the paths that each file content of the history had, by its SHA-256 digest."""
    if git(root, "rev-parse", "--is-shallow-repository").strip() != b"false":
        raise ValueError("the pin check needs the full history: git fetch --unshallow")
    paths = defaultdict(set)
    log = git(root, "log", "-m", "--format=", "--raw", "--no-renames", "--no-abbrev", "-z", "HEAD").decode()
    fields = log.split("\0")
    for entry, path in zip(fields[::2], fields[1::2]):
        _, mode, _, blob, _ = entry.strip().split(" ")
        if blob.strip("0") and mode != "160000":
            paths[blob].add(path)
    blobs, found = sorted(paths), defaultdict(set)
    with ThreadPoolExecutor(READERS) as pool:
        for part in pool.map(lambda start: contents(root, blobs[start::READERS]), range(READERS)):
            for blob, digest in part.items():
                found[digest] |= paths[blob]
    return found


def text_of(node, names):
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    return names.get(node.id) if isinstance(node, ast.Name) else None


def assignments(tree):
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Tuple) and isinstance(node.value, ast.Tuple):
                    yield from zip(target.elts, node.value.elts)
                else:
                    yield target, node.value


def python_tables(text):
    """Yield the constants of a program, each table with its repeated keys and each group of keyword arguments.

    The second value tells whether it is a table with a digest under any of its keys, repeated ones too.
    """
    tree = ast.parse(text)
    names = {}
    for target, value in assignments(tree):
        if isinstance(target, ast.Name) and (word := text_of(value, {})) is not None:
            names.setdefault(target.id, word)
    yield names, False, []
    for node in ast.walk(tree):
        if isinstance(node, ast.Dict):
            rows = [(key, text_of(value, names)) for item, value in zip(node.keys, node.values)
                    if item is not None and (key := text_of(item, names))]
            yield dict(rows), any(value and HEX.fullmatch(value) for _, value in rows), repeated(key for key, _ in rows)
        elif isinstance(node, ast.Call):
            yield {item.arg: text_of(item.value, names) for item in node.keywords if item.arg}, False, []


class Reader:
    """The one reader of pins. It returns the pinned paths of a file and what is broken in its tables."""

    def __init__(self, root, files, known, graph):
        self.root, self.files, self.known, self.graph = root, files, known, graph
        self.folders = {name.split("/")[0] for name in files if "/" in name}
        self.evaluated = self.sdk_tables()

    def read(self, holder, text):
        """Return the (path, digest) pairs and the broken entries of one file."""
        if holder == CORE:
            return self.table(parse(text), "", True)
        if holder == INPUTS:
            return self.inputs(parse(text))
        if holder == EMISSIONS:
            return self.emissions(parse(text))
        if holder.endswith(".json"):
            parse(text)
        found = {(path, pin) for path, pin in KEYED.findall(text) if path in self.known}
        found |= {(path, pin) for pin, path in SUMMED.findall(text) if path in self.known}
        broken = [("table", f"{word} is not a SHA-256 digest") for word in NEARLY.findall(text) if len(word) != 64]
        if holder.endswith(".py"):
            pairs, faults = self.python(holder, text)
            found, broken = found | pairs, broken + faults
        return found | self.evaluated.get(holder, set()), broken if not holder.endswith((".rs", ".lean")) else []

    def python(self, holder, text):
        found, broken = set(), []
        for table, keyed, twice in python_tables(text):
            if keyed:
                pairs, faults = self.table(table, FOLDERS.get(holder, ""), False)
                found, broken = found | pairs, broken + faults
                broken += [(key, "the table has this key more than once") for key in twice]
            for path, pin in PAIRS.items():
                if table.get(path) in self.known and table.get(pin):
                    found |= {(table[path], table[pin])} if DIGEST.fullmatch(table[pin]) else set()
                    broken += [] if DIGEST.fullmatch(table[pin]) else [(table[path], f"{pin} is not a SHA-256 digest")]
            broken += [(name, f"{value} is not a SHA-256 digest") for name, value in table.items()
                       if PIN_NAME.search(name) and value and HEX.fullmatch(value) and len(value) not in (40, 64)]
        return found, broken

    def table(self, table, folder, strict):
        """Read one table of paths and digests. In a strict table every key is a path."""
        found, broken = set(), []
        for key, pin in table.items():
            path = folder + key
            if not (strict or folder or "/" in key and key.split("/")[0] in self.folders or path in self.known):
                continue
            if pin is None:
                continue
            if not isinstance(pin, str) or not DIGEST.fullmatch(pin):
                broken.append((path, f"{pin!r} is not a SHA-256 digest"))
            elif path not in self.known:
                broken.append((path, "no version of the repository ever had this file"))
            else:
                found.add((path, pin))
        return found, broken

    def inputs(self, rows):
        found, broken = set(), []
        for row in rows:
            if not (isinstance(row, list) and len(row) == 4 and all(isinstance(word, str) for word in row)):
                broken.append(("row", f"{row!r} is not a step, a path, a digest and a holder"))
                continue
            step, path, pin, holder = row
            broken += [(path, f"{step} is not a step")] if step not in self.graph else []
            broken += [(path, f"its holder {holder} is not in the repository")] if holder not in self.files else []
            pairs, faults = self.table({path: pin}, "", True)
            found, broken = found | pairs, broken + faults
        return found, broken

    def emissions(self, cases):
        broken = []
        for name, case in cases.items():
            broken += [(name, f"its source {case['source']} is gone")] if case["source"] not in self.files else []
            for output, row in case["pins"].items():
                broken += [] if DIGEST.fullmatch(row["sha256"]) else [(output, "its sha256 is not a digest")]
                broken += [(output, f"its holder {holder} is not in the repository")
                           for holder in row["holders"] if holder not in self.files]
        return set(), broken

    def sdk_tables(self):
        """Return the pins of the SDK checkers, which build some of their tables when they start."""
        if not (self.root / REPLAY).is_file():
            return {}
        scripts, checkers, found = [REPLAY], set(), defaultdict(set)
        for name in scripts:
            text = (self.root / name).read_text()
            checkers.update(CHECKER.findall(text))
            scripts.extend(sorted(set(SHELL.findall(text)) - set(scripts)))
        for name in sorted(checkers):
            self.evaluate(runpy.run_path(str(self.root / name)), set(), name, found)
        written = set().union(*({(path, pin) for path, pin in pairs if pin in (self.root / holder).read_text()}
                                for holder, pairs in found.items()))
        return {holder: {row for row in pairs if row not in written or row[1] in (self.root / holder).read_text()}
                for holder, pairs in found.items()}

    def evaluate(self, values, seen, holder, found):
        if id(values) in seen:
            return
        seen.add(id(values))
        if "__file__" in values:
            holder = Path(values["__file__"]).resolve().relative_to(self.root).as_posix()
        for key, value in values.items():
            if isinstance(value, dict):
                self.evaluate(value, seen, holder, found)
            elif isinstance(value, str) and DIGEST.fullmatch(value) and str(key).split("/")[0] in self.folders:
                found[holder].add((key, value))
        for path, pin in PAIRS.items():
            if isinstance(values.get(path), str) and isinstance(values.get(pin), str):
                found[holder].add((values[path], values[pin]))


class Steps:
    """The step that runs each evidence tool, from the declared graph and the commands of the driver."""

    def __init__(self, root, graph, files):
        self.graph, self.reads = graph, Reads(root, graph, (root / DRIVER).read_text(), files)
        self.declared, self.nearest = {}, {}
        for row in parse((root / INPUTS).read_bytes()):
            if len(row) == 4:
                self.declared.setdefault(row[3], row[0])
                self.declared.setdefault((row[3], row[1]), row[0])
        for step in graph:
            for file, depth in self.reads.depths(step).items():
                if depth < self.nearest.get(file, (depth + 1,))[0]:
                    self.nearest[file] = depth, step
        self.outputs = {path: step for step, node in graph.items() for path in node["outputs"]}

    def owner(self, holder, path=""):
        if holder == CORE:
            return CORE_STEP
        return (self.declared.get((holder, path)) or self.declared.get(holder) or self.outputs.get(holder)
                or self.nearest.get(holder, (0, READER))[1])

    def tools(self, files):
        return [name for name in files if name in self.nearest or name == CORE
                or name in (INPUTS, EMISSIONS) or name.startswith(RECORDS)
                or name.startswith("scripts/") and name.endswith(CODE)]


def uncovered_imports(root, files):
    """Name each library module that a pinned core source imports and the pins leave out."""
    pinned = parse((root / CORE).read_bytes())
    for name in sorted(pinned):
        if name.endswith(".lean") and name in files:
            for module in IMPORT.findall((root / name).read_text()):
                path = module.replace(".", "/") + ".lean"
                if path not in pinned and path in files:
                    yield path


def unlisted_holders(root):
    """Return each catalogue row whose holder does not have its digest."""
    for row in parse((root / INPUTS).read_bytes()):
        if len(row) == 4 and (root / row[3]).is_file() and row[2] not in (root / row[3]).read_text():
            yield row[3], row[1], row[2], row[0]
    for case in parse((root / EMISSIONS).read_bytes()).values():
        for name, row in case["pins"].items():
            for holder in row["holders"]:
                if (root / holder).is_file() and row["sha256"] not in (root / holder).read_text():
                    yield holder, name, row["sha256"], "R1"


def pass_receipt(step, commit, log):
    return {"step": step, "commit": commit, "log": log, "result": "PASS"}


def pass_path(root, step):
    return root / "docs/compatibility/pin-passes" / f"{step}.json"


class Pins:
    """All pins of one checkout, compared with its files and, when there is one, with its base."""

    def __init__(self, root):
        self.root = root
        names = [name for name in git(root, "ls-files", "-z").decode().split("\0") if name and (root / name).is_file()]
        self.files = {name: sha((root / name).read_bytes()) for name in names}
        self.graph = parse((root / GRAPH).read_bytes())
        with ThreadPoolExecutor() as pool:
            history = pool.submit(earlier, root)
            self.steps = Steps(root, self.graph, names)
            self.history = history.result()
        self.known = set(self.files).union(*self.history.values())
        self.wrong, self.bound, self.other, self.texts, self.hosted = {}, {}, 0, {}, {}
        self.compare(Reader(root, self.files, self.known, self.graph))

    def add(self, holder, path, pinned, *, step=None, state="stale", actual=None):
        step = step or self.steps.owner(holder, path)
        self.wrong[holder, path, pinned] = Pin(
            step, path, holder, pinned, actual or self.files.get(path, "gone"),
            renewal(step, self.graph.get(step, {}), holder), state)

    def compare(self, reader):
        current = set(self.files.values())
        for holder in self.steps.tools(self.files):
            text = self.texts[holder] = (self.root / holder).read_text(errors="replace")
            beside, broken = reader.read(holder, text)
            for path, why in broken:
                self.add(holder, path, ABSENT, state="broken", actual=why)
            if holder == INPUTS:
                rows = [row for row in parse(text) if len(row) == 4 and (row[1], row[2]) in beside]
            else:
                rows = [(None, path, pin, holder) for path, pin in beside]
            for step, path, pin, owner in rows:
                self.bind(owner, path, pin)
                if self.files.get(path) != pin:
                    self.add(owner, path, pin, step=step)
            for pin in set(DIGEST.findall(text)) - {pin for _, pin in beside} - self.listed(holder):
                for path in self.history.get(pin, ()):
                    if path in self.files or pin not in current:
                        self.bind(holder, path, pin)
                        if self.files.get(path) != pin:
                            self.add(holder, path, pin)
                self.other += pin not in self.history and pin not in current
        for path in uncovered_imports(self.root, self.files):
            self.add(CORE, path, ABSENT)
        for holder, path, pin, step in unlisted_holders(self.root):
            self.add(holder, path, pin, step=step)

    def listed(self, holder):
        """The rows of a catalogue count for the holders that they name."""
        return set(DIGEST.findall(self.texts[holder])) if holder in (INPUTS, EMISSIONS) else set()

    def bind(self, holder, path, pin):
        self.bound.setdefault((holder, path), set()).add(pin)

    def state(self, step):
        """Return the digest of all pins that a step renews. A recorded run has to have the same one."""
        rows = [[holder, path, sorted(pins)] for (holder, path), pins in self.bound.items()
                if self.steps.owner(holder, path) == step]
        return sha(json.dumps(sorted(rows)).encode())

    def unfit(self, step):
        """Return the text of each pin of a step that does not fit its file."""
        return [str(pin) for pin in self.wrong.values() if pin.step == step]

    def judged(self, step):
        """Return what is wrong with the recorded hosted run of a step. A step without one has nothing wrong."""
        if step not in self.hosted:
            row = evidence_hosted.row_of(self.root, step)
            self.hosted[step] = evidence_hosted.judge(self.root, step, row) if row else evidence_hosted.Judged()
        return self.hosted[step]

    def verified(self, step):
        path = self.root / RUNS
        try:
            runs = parse(path.read_bytes())
            row = runs[step]
            if "hosted" in row:
                return (row["pins"] == self.state(step) and self.judged(step) == evidence_hosted.Judged()
                        and self.matches(step, row["commit"]))
            if set(row) != {"pins", "commit", "log"} or row["pins"] != self.state(step):
                return False
            passed = parse(pass_path(self.root, step).read_bytes())
            return (DIGEST.fullmatch(row["log"]) is not None
                    and passed == pass_receipt(step, row["commit"], row["log"])
                    and self.matches(step, row["commit"]))
        except (OSError, TypeError, KeyError, ValueError):
            return False

    def matches(self, step, commit):
        if not isinstance(commit, str) or not re.fullmatch("[0-9a-f]{40}", commit):
            return False
        inputs = sorted(self.reads(step) - set(self.graph[step]["outputs"]))
        try:
            git(self.root, "merge-base", "--is-ancestor", commit, "HEAD")
            if inputs:
                git(self.root, "diff", "--quiet", commit, "--", *inputs)
            return True
        except subprocess.CalledProcessError:
            return False

    def since(self, base, opened):
        """Add each pin that changed since base, or was open there, and has no run of its step."""
        tree = {name for name in git(self.root, "ls-tree", "-rz", "--name-only", base).decode().split("\0") if name}
        gone = [name for name in tree - self.files.keys() if name.endswith((*CODE, ".json"))]
        before = contents(self.root, [f"{base}:{name}" for name in [*self.texts, *gone] if name in tree],
                          lambda data: set(DIGEST.findall(data.decode(errors="replace"))))
        moved = set().union(*(before.get(f"{base}:{name}", ()) for name in gone))
        everywhere = set().union(*before.values())
        waiting = {(holder, path) for holder, path, short in opened
                   if short not in {pin[:12] for pin in self.bound.get((holder, path), ())}}
        for (holder, path), pins in self.bound.items():
            old = before.get(f"{base}:{holder}", set()) | (moved if holder not in tree else set())
            for pin in pins:
                known = old if pin in self.texts.get(holder, "") else everywhere
                if pin not in known or (holder, path) in waiting or (holder, path, pin[:12]) in opened:
                    self.unverified(holder, path, pin, "unverified")
        for holder in self.texts:
            for pin in before.get(f"{base}:{holder}", set()) - set(DIGEST.findall(self.texts[holder])):
                for path in self.history.get(pin, ()):
                    if path in self.files or path in tree:
                        self.lost(holder, path)
        for holder, path, _ in opened:
            self.lost(holder, path)

    def lost(self, holder, path):
        if holder in self.files and (holder, path) not in self.bound:
            self.unverified(holder, path, ABSENT, "removed")

    def unverified(self, holder, path, pin, state):
        if not self.verified(self.steps.owner(holder, path)) and (holder, path, pin) not in self.wrong:
            self.add(holder, path, pin, state=state)

    def reads(self, step):
        """Return the holders and the pinned files of one step."""
        rows = [key for key in self.bound if self.steps.owner(*key) == step]
        return {name for row in rows for name in row}


def named(record):
    """Return the holder, the path and the first digits of the digest that the name of an open pin stands for."""
    holder, _, rest = record.removeprefix("pin:").partition("#")
    path, _, short = rest.rpartition("@")
    return holder, path, short


def scan(root, base=None, opened=()):
    pins = Pins(root)
    if base:
        pins.since(base, {named(record) for record in opened})
    return pins


def main():
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("--sdk", action="store_true", help="only the pins of the checkers that the SDK replay starts")
    args = parser.parse_args()
    pins = scan(ROOT)
    wrong = sorted(pins.wrong.values())
    if args.sdk:
        checkers = Reader(ROOT, pins.files, pins.known, pins.graph).evaluated
        wrong = [pin for pin in wrong if pin.holder in checkers]
    print(*wrong, sep="\n")
    print(f"{len(wrong)} pins do not fit. {pins.other} other digests stand for no tracked file.")
    return int(bool(wrong))


if __name__ == "__main__":
    sys.exit(main())
