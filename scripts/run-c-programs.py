#!/usr/bin/env python3
"""Run the C and C++ programs in runtime/tests against the public headers of the runtime.

  run-c-programs.py [PROGRAM ...]

runtime/tests/c-programs.json names every program there. "run" gives the inputs of each: a
committed file, or a Lean source whose output is the input. "notRun" gives the reason for each
other program. The run fails when the list and the directory differ.

A program fails unless it exits 0 and at least the listed number of its assertions hold.
runtime/tests/counting/assert.h counts them. The number does not show that an assertion is a
useful one. Raise it when a program gains assertions.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROGRAMS = ROOT / "runtime/tests"
LIST = PROGRAMS / "c-programs.json"
MODULES = ("Noctium.Authoring", "Noctium.Backend.Zkir", "Noctium.Compiler", "Noctium.Frontend")
COMPILERS = {".c": ("CC", "cc", "-std=c11"), ".cpp": ("CXX", "c++", "-std=c++17")}
LEAN_JOBS = 3
TIMEOUT_SECONDS = 300


class ProgramError(Exception):
    """A program, its list or one of its inputs is not as expected."""


def output(command, **options):
    """Run a command and return its output, or raise with what it printed."""
    done = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, check=False,
                          timeout=options.pop("timeout", None), **options)
    if done.returncode:
        raise ProgramError(f"{command[0]} exited with {done.returncode}\n"
                           f"{done.stdout}{done.stderr}")
    return done


def selection(listed, present):
    """Return the entry of each program to run."""
    chosen = {entry["program"]: entry for entry in listed["run"]}
    names = [entry["program"] for entry in listed["run"]]
    for group in listed["notRun"]:
        if not group["reason"].strip():
            raise ProgramError("every group in notRun needs a reason")
        names += group["programs"]
    if repeated := sorted({name for name in names if names.count(name) > 1}):
        raise ProgramError(f"listed twice: {', '.join(repeated)}")
    if missing := sorted(set(names) - present):
        raise ProgramError(f"listed but missing: {', '.join(missing)}")
    if unlisted := sorted(present - set(names)):
        raise ProgramError(f"not in {LIST.relative_to(ROOT)}: {', '.join(unlisted)}")
    return chosen


def build_library():
    """Build the static runtime library. Return it with the system libraries that it needs."""
    done = output(["cargo", "+1.100.0", "rustc", "--locked", "--manifest-path",
                   "runtime/Cargo.toml", "--lib",
                   "--crate-type", "staticlib", "--", "--print", "native-static-libs"])
    found = re.search(r"native-static-libs: (.*)", done.stderr)
    if not found:
        raise ProgramError("cargo named no system libraries")
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "runtime/target"))
    return [str(target / "debug/libnoctium_runtime.a"), *found[1].split()]


def lean_output(entry, scratch, lean_path):
    """Compile the module of a Lean source, run the source and return its output file."""
    environment = f"LEAN_PATH={scratch}:{lean_path}"
    if module := entry.get("module"):
        output(["lake", "env", "lean", "-o", str(scratch / f"{Path(module).stem}.olean"), module])
    done = output(["lake", "env", "env", environment, "lean", "--run", entry["source"],
                   *entry.get("arguments", [])])
    path = scratch / "-".join([Path(entry["source"]).stem, *entry.get("arguments", [])])
    path.write_text(done.stdout)
    return path


def run_program(entry, inputs, libraries, scratch):
    """Compile and run one program. Return the number of assertions that held."""
    source = PROGRAMS / entry["program"]
    variable, compiler, standard = COMPILERS[source.suffix]
    binary, report = scratch / source.stem, scratch / f"{source.stem}.assertions"
    output([os.environ.get(variable, compiler), standard, "-Wall", "-Wextra", "-Werror",
            "-I", str(PROGRAMS / "counting"), "-I", str(ROOT / "runtime/include"), str(source),
            *libraries, "-o", str(binary)])
    output([str(binary), *map(str, inputs)], timeout=TIMEOUT_SECONDS,
           env={**os.environ, "NOCTIUM_ASSERTIONS": str(report)})
    held = int(report.read_text()) if report.is_file() else 0
    if held < entry["assertions"]:
        raise ProgramError(f"{held} assertions held, not {entry['assertions']}")
    return held


def run_with_inputs(entry, libraries, lean_path):
    """Prepare the inputs of one program and run it."""
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        inputs = [ROOT / item if isinstance(item, str) else lean_output(item, scratch, lean_path)
                  for item in entry["inputs"]]
        return run_program(entry, inputs, libraries, scratch)


def run_all(entries):
    """Run the listed programs and return the names of those that failed."""
    output(["lake", "build", *MODULES])
    lean_path = output(["lake", "env", "printenv", "LEAN_PATH"]).stdout.strip()
    libraries = build_library()
    failed = []
    with ThreadPoolExecutor(LEAN_JOBS) as pool:
        runs = {entry["program"]: pool.submit(run_with_inputs, entry, libraries, lean_path)
                for entry in entries}
        for name, run in runs.items():
            try:
                print(f"passed {name}: {run.result()} assertions", flush=True)
            except (ProgramError, subprocess.TimeoutExpired) as error:
                failed.append(name)
                print(f"FAILED {name}: {error}", flush=True)
    return failed


def main():
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("programs", nargs="*", metavar="PROGRAM")
    names = parser.parse_args().programs
    present = {str(path.relative_to(PROGRAMS)) for suffix in COMPILERS
               for path in PROGRAMS.rglob(f"*{suffix}")}
    try:
        chosen = selection(json.loads(LIST.read_text()), present)
        if unknown := sorted(set(names) - set(chosen)):
            raise ProgramError(f"not a program that runs: {', '.join(unknown)}")
        entries = [chosen[name] for name in names or chosen]
        failed = run_all(entries)
    except ProgramError as error:
        raise SystemExit(str(error)) from error
    print(f"{len(entries) - len(failed)} of {len(entries)} C and C++ programs passed")
    if failed:
        raise SystemExit(f"failed: {', '.join(failed)}")


if __name__ == "__main__":
    main()
