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
    r"lean-toolchain|lakefile\.lean|lake-manifest\.json|midnight-releases\.json|profiles/.*"
    r"|\.github/workflows/.*|(?:.*/)?(?:rust-toolchain(?:\.toml)?|Cargo\.toml|Cargo\.lock|package(?:-lock)?\.json)"
    r"|\.gitattributes|\.cargo/.*|runtime/\.cargo/.*|scripts/(?:noctium-dev-env\.sh|cargo-target\.sh"
    r"|evidence-graph\.json|evidence-steps\.sh|refresh-evidence\.py|evidence_\w+\.py|impact\.py"
    r"|run-python-tests\.py|check-unrun-lean\.py)|tests/lean-expected-failures\.json")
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
PROSE = re.compile(r".*\.md|site/.*|docs/.*\.(?:txt|svg|png)")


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
                      for fact, form in (("starts", STARTS), ("cargo", CARGO), ("compiles", COMPILES), ("scans", SCANS),
                                         ("outside", OUTSIDE))}
        self.next = cache(self.links)
        self.words = cache(self.mentions)
        self.library = cache(self.rust_library)

    def modules(self, name):
        for line in LEAN_IMPORT.findall(self.text[name]):
            for module in re.findall(r"[\w«».']+", line.split("--")[0]):
                path = module.replace("«", "").replace("»", "").replace(".", "/") + ".lean"
                yield from (place for place in (path, "tests/" + path, str(Path(name).parent / path))
                            if place in self.text)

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
            return set(self.modules(name)) | {path for path in self.mentions(name) if not path.endswith(".lean")}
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
        waiting, found = {name}, set()
        while waiting:
            file = waiting.pop()
            found.add(file)
            if file in self.text:
                links = self.next(file)
                if file.endswith(".lean") and file not in self.facts["starts"]:
                    found |= {path for path in links if not path.endswith(".lean")}
                    links = {path for path in links if path.endswith(".lean")}
                waiting |= links - found
        return found

    def rust_library(self):
        return set().union(*(self.inputs(name) for name in self.folders.get("runtime/src", ())))

    def built(self, kind, name):
        found = self.inputs(name)
        if kind == "python":
            found = found | self.inputs(RUNNERS[kind])
        outside = kind == "lean" and any(not file.startswith("Noctium/") for file in found & self.facts["outside"])
        if kind == "lean" and not found & self.facts["starts"]:
            return found, outside
        scripts = {name for name in found if not name.endswith((".lean", ".rs"))}
        if kind == "rust" or scripts & self.facts["cargo"]:
            found = found | self.library()
        if scripts & self.facts["compiles"]:
            found = found.union(self.folders.get("Noctium", ()), {"NoctiumMain.lean", "Noctium.lean"})
        return found, outside or bool(scripts & self.facts["scans"])

    def checks(self):
        return {f"{kind}:{name}": (kind, name) for name in sorted(self.text)
                for kind, form in TESTS.items() if form.fullmatch(name)}


def reached(root, changed):
    """Return why everything must run, or "", and the changed paths that reach each test."""
    present = {name for name in changed if (root / name).is_file()}
    known = Map(root, tracked(root, "ls-files") | present)
    full = next((f"{name} decides what every test does" for name in sorted(changed) if EVERYTHING.fullmatch(name)), "")
    found, covered = {}, set()
    for check, (kind, name) in known.checks().items():
        read, always = known.built(kind, name)
        covered |= changed & read
        if hit := changed if always else changed & read:
            found[check] = set(hit)
    if emitted := {name for name in changed if name.endswith(".lean")}:
        found[OUTPUT] = emitted
    if gone := sorted(changed - present - covered):
        full = full or f"{gone[0]} is gone, so nothing says who read it"
    if uncovered := sorted(name for name in changed & present - covered
                           if not PROSE.fullmatch(name) and not name.startswith("Noctium/")):
        full = full or f"no rule covers {uncovered[0]}"
    return full, found


def changed_since(root, base):
    return (tracked(root, "diff", "--name-only", "--no-renames", "--merge-base", base)
            | tracked(root, "ls-files", "--others", "--exclude-standard"))


def run_lean(names, jobs):
    """Build the library with Lake and compile the chosen files with the checks of the full sweep."""
    sweep = runpy.run_path(str(ROOT / "scripts/check-unrun-lean.py"))
    os.chdir(ROOT)
    graph = sweep["imports"](ROOT, {name for name in sweep["repository_files"](ROOT) if name.endswith(".lean")})
    expected = json.loads((ROOT / sweep["EXPECTED"]).read_text())
    chosen = sorted((sweep["every"](graph) | expected.keys()) & set(names))
    print(f"{len(chosen)} of {len(sweep['every'](graph) | expected.keys())} Lean files chosen", flush=True)
    if not chosen:
        return 0
    wrong = sweep["check"](sweep["jobs_for"](chosen, graph), {name: expected[name] for name in chosen
                                                              if name in expected}, jobs)
    print(f"{len(chosen)} Lean files checked, {wrong} wrong")
    return int(bool(wrong))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default="main", help="compare with the merge base of this revision")
    parser.add_argument("--run-lean", action="store_true", help="build the library and compile the chosen Lean files")
    parser.add_argument("--jobs", type=int, default=4, help="Lean files to compile at once")
    args = parser.parse_args()
    full, found = reached(ROOT, changed_since(ROOT, args.base))
    chosen = {kind: [] for kind in [*TESTS, "output"]}
    for check in sorted(set(Map(ROOT, tracked(ROOT, "ls-files")).checks()) | {OUTPUT} if full else found):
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
