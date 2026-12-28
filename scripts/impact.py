#!/usr/bin/env python3
"""Name the Lean, Python, Node and Rust tests that a change reaches, and run them."""
import argparse
from functools import cache
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
EVERYTHING = re.compile(
    r"lean-toolchain|lakefile\.lean|midnight-releases\.json|profiles/.*|\.github/workflows/.*"
    r"|(?:.*/)?(?:rust-toolchain(?:\.toml)?|Cargo\.toml|package\.json|tsconfig[\w.]*\.json|pyproject\.toml"
    r"|ruff\.toml|sgconfig\.yml|\.gitattributes|[\w-]*[.-]lock|[\w-]*-lock\.(?:json|yaml)|lake-manifest\.json)"
    r"|(?:.*/)?\.cargo/.*|scripts/(?:run-[\w-]+\.\w+|check-(?:unrun-lean|runtime-suites)\.py"
    r"|check-(?:lean|source)\.sh|rehearse-quick[\w-]*\.\w+|replay-native-220\.py|native_preflight\.py"
    r"|noctium-dev-env\.sh|cargo-target\.sh|evidence-graph\.json|evidence-steps\.sh|refresh-evidence\.py"
    r"|evidence_\w+\.py|impact\.py|proofs/(?:pin_review\.py|reviewed-inputs\.json))"
    r"|tests/lean-expected-failures\.json")
UNREAD = re.compile(r".*\.md|(?:site|docs)/.*\.(?:txt|svg|png)|Noctium/.*\.lean")
TEXT = (".py", ".sh", ".mjs", ".js", ".ts", ".mts", ".rs", ".lean")
TESTS = {
    "lean": re.compile(r"(?:tests|proofs|examples|scripts|sdk)/.*\.lean"),
    "python": re.compile(r"(?:.*/)?test_\w+\.py"),
    "node": re.compile(r".*\.test\.(?:mjs|js|ts|mts)"),
    "rust": re.compile(r"runtime/tests/[^/]+\.rs|runtime/src/lib\.rs"),
}
LEAN_IMPORT = re.compile(r"^\s*(?:(?:public|private|meta) )*import (?:all )?([^\n]+)", re.M)
IMPORTED = re.compile(r"^\s*(?:from|import) ([\w., ]+)", re.M)
WORDS = re.compile(r"[\w@.+-]+(?:/[\w@.+-]+)*")
SCANS = re.compile(r"\br?glob\(|\biterdir\(|\bwalk\(|\blistdir\(|\bscandir\(|ls-files|\breaddir|\bfind \S+ |copytree\(")
COMPILES = re.compile(r"\blake\b|\blean\b|bin/noctium")
CARGO = re.compile(r"\bcargo\b")
STARTS = re.compile(r"\bProcess\.")
OUTSIDE = re.compile(r"\bIO\.getEnv\b|\breadDir\b|\bwalkDir\b")
OUTPUT = "output:committed"
RUNNERS = {"python": "scripts/run-python-tests.py", "lean": "scripts/check-unrun-lean.py"}
BUILT = re.compile(r"\bdist/|@noctium/")


def tracked(root, *args):
    return {name for name in subprocess.check_output(["git", *args, "-z"], cwd=root).decode().split("\0") if name}


class Map:
    def __init__(self, root, files):
        self.root, self.files = root, files
        self.text = {name: (root / name).read_text(errors="replace") for name in files
                     if name.endswith(TEXT) and (root / name).is_file()}
        self.named, self.folders = {}, {}
        for name in files:
            self.named.setdefault(Path(name).name, set()).add(name)
            for folder in Path(name).parents[:-1]:
                self.folders.setdefault(str(folder), set()).add(name)
        self.facts = {fact: {name for name, text in self.text.items() if form.search(text)}
                      for fact, form in (("starts", STARTS), ("cargo", CARGO), ("compiles", COMPILES), ("scans", SCANS), ("built", BUILT),
                                         ("outside", OUTSIDE))}
        self.modules = cache(self.imported)
        self.next = cache(self.links)
        self.words = cache(self.mentions)
        self.library = cache(self.rust_library)
        self.sdk = {file for file in files if file.startswith("sdk/")}

    def imported(self, name):
        found = set()
        for line in LEAN_IMPORT.findall(self.text[name]):
            for module in re.findall(r"[\w«».']+", line.split("--")[0]):
                path = module.replace("«", "").replace("»", "").replace(".", "/") + ".lean"
                found.update(place for place in (path, "tests/" + path, str(Path(name).parent / path))
                             if place in self.text)
        return found

    def mentions(self, name):
        found = set()
        for word in set(WORDS.findall(self.text[name])):
            word = word.removeprefix("./")
            while word.startswith("../"):
                word = word[3:]
            if "/" in word and word.strip("/") in self.folders:
                found |= self.folders[word.strip("/")]
            found |= {word} & self.files or self.named.get(word.rsplit("/", 1)[-1], set())
        return found

    def links(self, name):
        if name.endswith(".lean"):
            return self.modules(name) | self.mentions(name)
        found = self.words(name)
        for line in IMPORTED.findall(self.text[name]):
            found = found.union(*(self.named.get(f"{word}.py", ()) for word in re.findall(r"\w+", line)))
        if name.endswith(".rs"):
            found |= self.rust_modules(name)
        return found

    def rust_modules(self, name):
        return {place for word in re.findall(r"\bmod (\w+);", self.text[name])
                for folder in (Path(name).parent, Path(name).with_suffix(""))
                for place in (f"{folder}/{word}.rs", f"{folder}/{word}/mod.rs") if place in self.files}

    def inputs(self, name):
        """Return the files that a check runs or imports, and with them the files that it only names."""
        waiting, run, read = {name}, set(), set()
        while waiting:
            file = waiting.pop()
            run.add(file)
            if file in self.text:
                links = self.next(file)
                if file.endswith(".lean") and file not in self.facts["starts"]:
                    read |= links
                    links = self.modules(file)
                waiting |= links - run
        return run, run | read

    def rust_library(self):
        return set().union(*(self.inputs(name)[1] for name in self.folders.get("runtime/src", ())))

    def built(self, kind, name):
        """Return the files that a check reads, and whether it takes input that no name shows."""
        run, read = self.inputs(name)
        if kind == "python":
            runner = self.inputs(RUNNERS[kind])
            run, read = run | runner[0], read | runner[1]
        outside = kind == "lean" and any(not file.startswith("Noctium/") for file in run & self.facts["outside"])
        if kind == "lean" and not run & self.facts["starts"]:
            return read, outside
        scripts = {file for file in run if not file.endswith((".lean", ".rs"))}
        if kind == "node" and (name.startswith("sdk/") or run & self.facts["built"]):
            read = read | self.sdk
        if kind == "rust" or scripts & self.facts["cargo"]:
            read = read | self.library()
        if scripts & self.facts["compiles"]:
            read = read.union(self.folders.get("Noctium", ()), {"NoctiumMain.lean", "Noctium.lean"})
        return read, outside or bool(scripts & self.facts["scans"])

    def checks(self):
        return {f"{kind}:{name}": (kind, name) for name in sorted(self.text)
                for kind, form in TESTS.items() if form.fullmatch(name)}


def full_reason(changed, present, covered):
    """Say why everything must run, or return an empty text."""
    if deciding := sorted(name for name in changed if EVERYTHING.fullmatch(name)):
        return f"{deciding[0]} decides what every test does"
    if gone := sorted(changed - present - covered):
        return f"{gone[0]} is gone, so nothing says who read it"
    if unread := sorted(name for name in changed & present - covered if not UNREAD.fullmatch(name)):
        return f"no rule covers {unread[0]}"
    return ""


def decide(reads, changed, present):
    """Choose from the inputs of each check. A full run takes every check."""
    found = {check: changed if always else changed & read for check, (read, always) in reads.items()}
    covered = set().union(*(changed & read for read, _ in reads.values()))
    full = full_reason(changed, present, covered)
    if full:
        found = dict.fromkeys(found, changed)
    if emitted := changed if full else {name for name in changed if name.endswith(".lean")}:
        found[OUTPUT] = emitted
    return full, {check: set(names) for check, names in found.items() if names}


def reached(root, changed):
    """Return why everything must run, or "", and the changed paths that reach each test."""
    present = {name for name in changed if (root / name).is_file()}
    known = Map(root, tracked(root, "ls-files") | present)
    return decide({check: known.built(*test) for check, test in known.checks().items()}, set(changed), present)


def changed_since(root, base):
    return (tracked(root, "diff", "--name-only", "--no-renames", "--merge-base", base)
            | tracked(root, "ls-files", "--others", "--exclude-standard"))


def run_lean(names, jobs):
    """Compile the chosen files with the checks of the full sweep. Return 3 when another job must still run."""
    sweep = runpy.run_path(str(ROOT / "scripts/check-unrun-lean.py"))
    os.chdir(ROOT)
    graph = sweep["imports"](ROOT, {name for name in sweep["repository_files"](ROOT) if name.endswith(".lean")})
    expected = sweep["preflight"](ROOT, graph)
    every = sweep["every"](graph) | expected.keys()
    chosen = sorted(every & set(names))
    print(f"{len(chosen)} of {len(every)} Lean files chosen", flush=True)
    wrong = chosen and sweep["check"](sweep["jobs_for"](chosen, graph),
                                      {name: expected[name] for name in chosen if name in expected}, jobs)
    print(f"{len(chosen)} Lean files checked, {wrong or 0} wrong")
    separate = sweep["separate_jobs"](set(names) - every)
    for name, job in sorted(separate.items()):
        print(f"NOT RUN {name}, job {job} runs it")
    if unknown := sorted(set(names) & graph.keys() - every - separate.keys()):
        raise SystemExit(f"no job compiles {unknown}")
    return 1 if wrong else 3 if separate else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default="main", help="compare with the merge base of this revision")
    parser.add_argument("--run-lean", action="store_true", help="build the library and compile the chosen Lean files")
    parser.add_argument("--jobs", type=int, default=4, help="Lean files to compile at once")
    args = parser.parse_args()
    full, found = reached(ROOT, changed_since(ROOT, args.base))
    chosen = {kind: [] for kind in [*TESTS, "output"]}
    for check in sorted(found):
        kind, name = check.split(":", 1)
        chosen[kind].append(name)
    print(f"Everything must run: {full}" if full else "Chosen from the changed files")
    if args.run_lean:
        return run_lean(chosen["lean"], args.jobs)
    for kind, names in chosen.items():
        print(f"{kind}: {len(names)}", *names, sep="\n  ")
    return 0


if __name__ == "__main__":
    sys.exit(main())
