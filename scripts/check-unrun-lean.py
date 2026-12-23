#!/usr/bin/env python3
"""Compile every tests/ and proofs/ Lean file that no script or workflow runs.

New files are found automatically. A file counts as run when a workflow or script
names its path or module, or when a file that is run imports it. Run
`lake build noctium` first. tests/lean-expected-failures.json lists the files that
must fail, with their errors. This check compiles those as well.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = Path("tests/lean-expected-failures.json")
CHECKED = ("tests/", "proofs/")
# This file runs no named source. check-lean.sh is a local pass that no workflow runs.
NOT_RUNNERS = {"scripts/check-unrun-lean.py", "scripts/check-lean.sh"}
SOURCE = re.compile(r"[\w./-]+\.lean\b")
MODULE = re.compile(r"(?<![\w./])(?:tests|proofs|examples|scripts)(?:\.\w+)+")
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)", re.MULTILINE)
COMMENT = re.compile(r"^\s*(?:#|//).*$", re.MULTILINE)
ERROR = re.compile(r"^\S+:\d+:\d+: error(?:\([\w.]+\))?: (.*)$", re.MULTILINE)
TIMEOUT_SECONDS = 600


def repository_files(root: Path) -> list[str]:
    """Tracked files, and new files that are not ignored."""
    command = ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"]
    listed = subprocess.run(command, cwd=root, capture_output=True, text=True, check=True)
    return sorted({name for name in listed.stdout.split("\0") if name and (root / name).is_file()})


def imports(root: Path, lean: set[str]) -> dict[str, dict[str, str]]:
    """Map each Lean file to its imported modules and their local files.

    Some test files import a sibling by its bare name, as if tests/ were the root.
    """
    found = {}
    for source in lean:
        local = {}
        for module in IMPORT.findall((root / source).read_text()):
            path = module.replace(".", "/") + ".lean"
            for candidate in (path, "tests/" + path):
                if candidate in lean and not candidate.startswith("Noctium"):
                    local[module] = candidate
                    break
        found[source] = local
    return found


def unrun(root: Path, files: list[str], graph: dict[str, dict[str, str]]) -> list[str]:
    """Checked files that no runner names and no run file imports."""
    pending = []
    for name in files:
        runner = name.startswith(".github/workflows/") or name.endswith((".sh", ".py", ".rb"))
        if runner and name not in NOT_RUNNERS:
            text = COMMENT.sub("", (root / name).read_text())
            pending += SOURCE.findall(text)
            pending += [module.replace(".", "/") + ".lean" for module in MODULE.findall(text)]
    run = set()
    while pending:
        source = pending.pop().removeprefix("./")
        if source in graph and source not in run:
            run.add(source)
            pending += graph[source].values()
    return sorted(name for name in graph if name.startswith(CHECKED) and name not in run)


def problem(code: int, output: str, errors: list[str]) -> str | None:
    """Explain why a result is wrong. The errors must match one for one, in order."""
    if not errors:
        return None if code == 0 else f"does not compile\n{output}"
    if code == 0:
        return f"now compiles. Remove it from {EXPECTED}"
    actual = ERROR.findall(output)
    if len(actual) == len(errors) and all(map(str.__contains__, actual, errors)):
        return None
    return f"expected these errors in order: {errors}\n{output}"


def compile_file(
    lean: list[str], module: str, source: str, scratch: Path
) -> tuple[int, str, float]:
    """Compile one source as the given module, which decides its output path."""
    path = module.replace(".", "/")
    output = scratch / (path + ".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    base = source.removesuffix(path + ".lean") or "."
    command = [*lean, f"--root={base}", "-o", str(output), source]
    started = time.monotonic()
    try:
        result = subprocess.run(
            command,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired:
        return 124, f"no result after {TIMEOUT_SECONDS} seconds", time.monotonic() - started
    return result.returncode, result.stdout, time.monotonic() - started


def jobs_for(sources: list[str], graph: dict[str, dict[str, str]]) -> dict[tuple, set[tuple]]:
    """Order (module, file) jobs so that every local import is compiled first."""
    jobs: dict[tuple, set[tuple]] = {}
    imported = {pair for source in sources for pair in graph[source].items()}
    used = {source for _, source in imported}
    own = {(name[:-5].replace("/", "."), name) for name in sources if name not in used}
    pending = [*own, *imported]
    while pending:
        job = pending.pop()
        if job not in jobs:
            jobs[job] = set(graph[job[1]].items())
            pending += jobs[job]
    return jobs


def lean_command(jobs: dict[tuple, set[tuple]], scratch: Path) -> list[str]:
    """Build the library modules in use and load the compiled compiler.

    Without the compiled library, Lean interprets the compiler and large circuits take minutes.
    """
    text = "\n".join((ROOT / source).read_text() for _, source in jobs)
    modules = {name for name in IMPORT.findall(text) if name.split(".")[0] == "Noctium"}
    build = ["lake", "build", "--log-level=error", "Noctium:shared", *sorted(modules)]
    subprocess.run(build, check=True)

    def lake(*args: str) -> str:
        return subprocess.run(["lake", *args], capture_output=True, text=True, check=True).stdout

    library = json.loads(lake("--no-build", "-J", "query", "Noctium:shared"))
    lake_path = lake("env", "printenv", "LEAN_PATH").strip()
    os.environ["LEAN_PATH"] = f"{scratch}{os.pathsep}{lake_path}"
    # The library needs libLake_shared. macOS records where that is and Linux does not.
    sysroot = Path(lake("env", "printenv", "LEAN_SYSROOT").strip())
    search = [str(sysroot / "lib/lean"), os.environ.get("LD_LIBRARY_PATH", "")]
    os.environ["LD_LIBRARY_PATH"] = os.pathsep.join(filter(None, search))
    return [str(sysroot / "bin/lean"), f"--load-dynlib={library}"]


def check(jobs: dict[tuple, set[tuple]], expected: dict[str, dict], workers: int) -> int:
    """Run every job and return the number of files with a wrong result."""
    order = TopologicalSorter(jobs)
    order.prepare()
    failures = 0
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=parent, prefix="unrun-lean.") as directory:
        scratch = Path(directory)
        lean = lean_command(jobs, scratch)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            running = {}
            while order.is_active():
                for job in order.get_ready():
                    running[pool.submit(compile_file, lean, *job, scratch)] = job
                for future in wait(running, return_when=FIRST_COMPLETED).done:
                    job = running.pop(future)
                    code, output, seconds = future.result()
                    wrong = problem(code, output, expected.get(job[1], {}).get("errors", []))
                    print(f"{'FAIL' if wrong else 'ok'} {seconds:.1f}s {job[1]}", flush=True)
                    if wrong:
                        failures += 1
                        print(f"{job[1]}: {wrong}", file=sys.stderr, flush=True)
                    order.done(job)
    return failures


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, help="files to compile at once")
    parser.add_argument("--list", action="store_true", help="print the files and stop")
    args = parser.parse_args()
    os.chdir(ROOT)
    files = repository_files(ROOT)
    graph = imports(ROOT, {name for name in files if name.endswith(".lean")})
    expected = json.loads(EXPECTED.read_text())
    if missing := sorted(set(expected) - set(graph)):
        raise SystemExit(f"{EXPECTED} names missing files: {missing}")
    sources = sorted({*unrun(ROOT, files, graph), *expected})
    if args.list:
        print("\n".join(sources))
        return 0
    started = time.monotonic()
    failures = check(jobs_for(sources, graph), expected, args.jobs)
    print(
        f"{len(sources)} Lean files checked, {len(expected)} expected to fail, "
        f"{failures} wrong, in {time.monotonic() - started:.0f}s"
    )
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
