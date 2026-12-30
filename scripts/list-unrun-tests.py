#!/usr/bin/env python3
"""List the project tool, Python, Node, Swift and Kotlin test files that no workflow job runs.

A file counts as run when a workflow step names it, or when a shell script or npm test script
that a step reaches names it. run-other-tests.py runs the Python and Node files that no step names. Test files that another Python or Node program starts count as
not run, so read the list as files to check, not as proof that nothing covers them.
"""
from collections import defaultdict
from fnmatch import fnmatch
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SUITES = runpy.run_path(str(ROOT / "scripts/check-runtime-suites.py"))
OTHERS = "scripts/run-other-tests.py"
KINDS = {
    "project": r"^(?:tests/(?:project-[^/]+|installed-paths)\.(?:sh|ts|mjs|py)|scripts/release/check-local\.sh)$",
    "python": r"(?:^|/)test_[^/]+\.py$",
    "node": r"\.test\.(?:mjs|cjs|js|ts)$",
    "swift": r"^sdk/swift/.*Tests\.swift$|^tests/device/ios/Tests/.*\.swift$",
    "kotlin": r"^sdk/(?:android/tests|bridge)/.*\.kt$",
}
SHELL_LIST = re.compile(r"(\S*)\{([^{}\s]+)\}(\S*)")


def tracked_files(root=ROOT):
    listed = subprocess.run(["git", "ls-files", "-z"], cwd=root, capture_output=True, text=True, check=True).stdout
    return [name for name in listed.split("\0") if name]


def reached_texts(root=ROOT):
    """Return each reached shell text with the directory that its relative names start from."""
    steps = SUITES["workflow_steps"](root)
    scripts = SUITES["called_scripts"](root, steps)
    texts = [("", text) for _, text in steps]
    texts += [("", (root / name).read_text()) for name in scripts if name.endswith(".sh")]
    packages = {name for _, text in texts for name in re.findall(r"npm test --prefix (\S+)", text)}
    packages = {name.strip('"').replace("$sdk", "sdk/typescript") for name in packages}
    for name in packages:
        commands = json.loads((root / name / "package.json").read_text())["scripts"]
        texts.append((f"{name}/", commands["test"]))
    return texts


def words(text):
    """Return the words of a shell text, with each {a,b} list written out."""
    for word in re.split(r"[\s\"';()]+", SUITES["joined"](text)):
        found = SHELL_LIST.fullmatch(word)
        for item in found[2].split(",") if found else [None]:
            yield word if item is None else f"{found[1]}{item}{found[3]}"


def named_patterns(texts, root=ROOT):
    """Return the file names and patterns that the texts pass to a program."""
    found = set()
    for base, text in texts:
        for word in words(text):
            word = word.removeprefix("./")
            named = re.sub(r"^\$\{?\w+\}?/", "*/", word)
            if named == word or "*" not in named[1:]:
                found.add(base + named if named == word else named)
            if re.fullmatch(r"tests(?:\.\w+)+", word):
                found.add(word.replace(".", "/") + ".py")
        for folder, pattern in re.findall(r"discover -s (\S+) -p '([^']+)'", text):
            found.add(f"{folder}/{pattern}")
    if "scripts/check-claim-tests.py" in found:
        from paused_hosts import claim_tests
        found.update(claim_tests())
    if "scripts/required-checks.py" in found:
        found.update(runpy.run_path(str(ROOT / "scripts/required-checks.py"))["marked_tests"](root))
    return {name for name in found if "test" in name.lower() or name.endswith((".kt", "scripts/release/check-local.sh"))}


def unrun_files(root=ROOT):
    patterns = named_patterns(reached_texts(root), root)
    if OTHERS in SUITES["called_scripts"](root, SUITES["workflow_steps"](root)):
        patterns.update(runpy.run_path(str(root / OTHERS))["chosen"](root))
    swift = any("swift test" in text for _, text in reached_texts(root))
    files, unrun = tracked_files(root), defaultdict(list)
    for kind, form in KINDS.items():
        chosen = [name for name in files if re.search(form, name)]
        for name in chosen:
            run = swift if kind == "swift" else any(fnmatch(name, pattern) for pattern in patterns)
            if not run:
                unrun[kind].append(name)
    return unrun


def main():
    unrun = unrun_files()
    for kind, form in KINDS.items():
        chosen = [name for name in tracked_files() if re.search(form, name)]
        print(f"{kind}: no workflow runs {len(unrun[kind])} of {len(chosen)} test files")
        print("".join(f"  {name}\n" for name in unrun[kind]), end="")


if __name__ == "__main__":
    main()
