#!/usr/bin/env python3
"""Compare every file digest that an evidence tool holds with the files of this checkout.

A digest is stale when it belongs to an earlier version of a file that has changed since, or of a file that is gone
while no other file has its bytes. A digest beside a path has to be the digest of that path. Digests that never belonged to a tracked file, such as proof exports,
emissions and packages, are counted but not compared. scripts/proofs/check-export-pins.py lists the exports.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from evidence_overlap import CODE, Reads

ROOT = Path(__file__).resolve().parents[1]
GRAPH = "scripts/evidence-graph.json"
DRIVER = "scripts/evidence-steps.sh"
INPUTS = "scripts/proofs/reviewed-inputs.json"
EMISSIONS = "scripts/proofs/reviewed-emissions.json"
CORE = "docs/review/core/sources.json"
CORE_STEP = "R6-core"
ABSENT = "0" * 64
READER = "R16-review"
READERS = 4
FOLDERS = {"scripts/proofs/run-native-assurance.py": "runtime/tests/"}
PAIRS = {"REPORT": "RETAINED", "SOURCE_SHA256": "SOURCE", "FRAME_SHA256": "FRAME",
         "REPLAY_RECEIPT_SHA256": "REPLAY_RECEIPT"}
DIGEST = re.compile(r"(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])")
KEYED = re.compile(r"""["']([\w./-]+)["']\s*:\s*["']([0-9a-f]{64})["']""")
SUMMED = re.compile(r"""(?<![0-9a-f])([0-9a-f]{64})\s+["']?([\w./-]+)""")
CONSTANT = re.compile(r"""^([A-Z][A-Z0-9_]*) = ["']([^"']+)["']$""", re.M)
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (Noctium[\w.]*)", re.M)


@dataclass(frozen=True, order=True)
class Pin:
    """One digest that does not fit, with the file it stands for and the step that renews it."""

    step: str
    path: str
    holder: str
    pinned: str
    actual: str
    renewal: str

    @property
    def record(self):
        return f"pin:{self.holder}#{self.path}@{self.pinned[:12]}"

    def __str__(self):
        held = "does not pin this file that a pinned source imports" if self.pinned == ABSENT else f"pins {self.pinned}"
        return (f"{self.path}: {self.holder} {held}, the file has {self.actual}. "
                f"Step {self.step} renews it. After a review: {self.renewal}")


def renewal(step, node):
    if step == READER:
        return "correct the digest in the file that holds it"
    if node.get("port") or node.get("not_run"):
        return "python3 -B scripts/refresh-evidence.py --base REV, because the step needs the whole refresh"
    return f"correct the digest and run python3 -B scripts/refresh-evidence.py --touched HEAD --step {step}"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(root, *args):
    return subprocess.run(["git", *args], cwd=root, capture_output=True, check=True).stdout


def contents(root, blobs):
    """Return the SHA-256 digest of each git object, read as a stream."""
    found = {}
    with tempfile.TemporaryFile() as wanted:
        wanted.write(("\n".join(blobs) + "\n").encode())
        wanted.seek(0)
        with subprocess.Popen(["git", "cat-file", "--batch"], cwd=root, stdin=wanted, stdout=subprocess.PIPE,
                              bufsize=1 << 20) as run:
            for blob in blobs:
                _, kind, size = run.stdout.readline().decode().split()
                data = run.stdout.read(int(size) + 1)[:-1]
                if kind == "blob":
                    found[blob] = sha(data)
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


def named(holder, text, known):
    """Return the path and digest of each pin that stands beside its path."""
    folder = FOLDERS.get(holder, "")
    found = {(folder + path, pin) for path, pin in KEYED.findall(text)}
    found |= {(path, pin) for pin, path in SUMMED.findall(text)}
    constants = dict(CONSTANT.findall(text))
    found |= {(constants[path], constants[pin]) for pin, path in PAIRS.items()
              if path in constants and DIGEST.fullmatch(constants.get(pin, ""))}
    return {(path, pin) for path, pin in found if path in known}


class Steps:
    """The step that runs each evidence tool, from the declared graph and the commands of the driver."""

    def __init__(self, root, graph, files):
        self.graph, self.reads = graph, Reads(root, graph, (root / DRIVER).read_text(), files)
        self.declared, self.nearest = {}, {}
        for step, _, _, holder in json.loads((root / INPUTS).read_bytes()):
            self.declared.setdefault(holder, step)
        for step in graph:
            for file, depth in self.reads.depths(step).items():
                if depth < self.nearest.get(file, (depth + 1,))[0]:
                    self.nearest[file] = depth, step
        self.outputs = {path: step for step, node in graph.items() for path in node["outputs"]}

    def owner(self, holder):
        if holder == CORE:
            return CORE_STEP
        return (self.declared.get(holder) or self.outputs.get(holder)
                or self.nearest.get(holder, (0, READER))[1])

    def tools(self, files):
        return [name for name in files if name in self.nearest or name == CORE
                or name.startswith("scripts/record-pins/") or name.startswith("scripts/") and name.endswith(CODE)]


def uncovered_imports(root, files):
    """Name each library module that a pinned core source imports and the pins leave out."""
    pinned = json.loads((root / CORE).read_bytes())
    for name in sorted(pinned):
        if name.endswith(".lean") and name in files:
            for module in IMPORT.findall((root / name).read_text()):
                path = module.replace(".", "/") + ".lean"
                if path not in pinned and path in files:
                    yield path


def catalogued(root, files):
    """Return the holder, path, digest and step of each row in the two catalogues of reviewed pins."""
    for step, path, pin, holder in json.loads((root / INPUTS).read_bytes()):
        if files.get(path) != pin or pin not in (root / holder).read_text():
            yield holder, path, pin, step
    for case in json.loads((root / EMISSIONS).read_bytes()).values():
        for name, row in case["pins"].items():
            for holder in row["holders"]:
                if row["sha256"] not in (root / holder).read_text():
                    yield holder, name, row["sha256"], "R1"


def scan(root):
    """Return every pin that does not fit, and the number of digests in tools that stand for no tracked file."""
    names = [name for name in git(root, "ls-files", "-z").decode().split("\0") if name and (root / name).is_file()]
    files = {name: sha((root / name).read_bytes()) for name in names}
    current, known = set(files.values()), set(files)
    with ThreadPoolExecutor() as pool:
        history = pool.submit(earlier, root)
        steps = Steps(root, json.loads((root / GRAPH).read_bytes()), names)
        history = history.result()
    known.update(*history.values())
    wrong, other = {}, 0

    def add(holder, path, pin, step=None):
        step = step or steps.owner(holder)
        wrong.setdefault((holder, path, pin), Pin(step, path, holder, pin, files.get(path, "gone"),
                                                  renewal(step, steps.graph.get(step, {}))))

    for holder in steps.tools(names):
        text = (root / holder).read_text(errors="replace")
        pins = set(DIGEST.findall(text))
        beside = named(holder, text, known)
        for path, pin in beside:
            if files.get(path) != pin:
                add(holder, path, pin)
        for pin in pins - {pin for _, pin in beside}:
            for path in history.get(pin, ()):
                if path in files and files[path] != pin or path not in files and pin not in current:
                    add(holder, path, pin)
            other += pin not in history and pin not in current
    for path in uncovered_imports(root, files):
        add(CORE, path, ABSENT)
    for holder, path, pin, step in catalogued(root, files):
        wrong.pop((holder, path, pin), None)
        add(holder, path, pin, step)
    return sorted(wrong.values()), other


def main():
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("--step", help="only the pins that this step reads, open ones too")
    args = parser.parse_args()
    wrong, other = scan(ROOT)
    if args.step:
        graph = json.loads((ROOT / GRAPH).read_bytes())
        if args.step not in graph:
            sys.exit(f"unknown step {args.step}")
        names = [name for name in git(ROOT, "ls-files", "-z").decode().split("\0") if (ROOT / name).is_file()]
        read = Steps(ROOT, graph, names).reads.depths(args.step)
        wrong = [pin for pin in wrong if pin.step == args.step or pin.holder in read]
    print(*wrong, sep="\n")
    print(f"{len(wrong)} pins do not fit. {other} other digests stand for no tracked file.")
    return int(bool(wrong))


if __name__ == "__main__":
    sys.exit(main())
