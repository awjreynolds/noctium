#!/usr/bin/env python3
"""Run the programs in tests/compact that compare expected results with the Compact compiler.

  run-compact-comparisons.py [--shard I/N] [--jobs N] [--record] [PROGRAM ...]

tests/compact/comparisons.json names every program there. Those in "run" take the compiler and the
runtime package. Those in "runWithResults" also take a file for their results. "compiled" gives the
contract that this runner compiles first for a program. "scripts" gives the arguments of the
programs in other languages. "withNoctium" gives the arguments of the programs that also start the
built noctium. Those and the ones in "slow" run only when they are named or with --record. "notRun"
gives the reason for each other program. The run fails when the list and the directory differ.

"records" names the file that keeps the printed result of a program.

--record writes the result of each program to docs/compatibility/compact-runs.json, with the digests
of the program and of the files that it names, the compiler and the seconds. The capability register
rests on it. It also writes the files in "records", with the commit of the run, so it refuses
uncommitted changes outside docs.

The runner checks only the exit status of entries under "scripts". Each other program must
exit 0, compile a Compact source, compare a value after compilation and
print or write a result. The check of a compiler's exit status is not a comparison. Counts come
from scripts/count-compact-comparisons.mjs. They do not show that a comparison is a useful one.
"""

import argparse
from collections import namedtuple
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
PROGRAMS = ROOT / "tests/compact"
LIST = PROGRAMS / "comparisons.json"
COUNTER = ROOT / "scripts/count-compact-comparisons.mjs"
TOOLS = runpy.run_path(str(ROOT / "scripts/compact_tools.py"))
RUN = runpy.run_path(str(ROOT / "scripts/run_identity.py"))
RECORD = ROOT / "docs/compatibility/compact-runs.json"
BUILD = ROOT / "build"
NOCTIUM = ROOT / ".lake/build/bin/noctium"
NAMED_ONLY = ("slow", "withNoctium")
TIMEOUT_SECONDS = 600
SLOW_TIMEOUT_SECONDS = 1200
INPUT = re.compile(r"[\w./-]+\.(?:compact|json|mjs)\b")
START = {".mjs": ["node", "--import", COUNTER.as_uri()], ".py": ["python3", "-B"], ".sh": ["bash"]}

Outcome = namedtuple("Outcome", "problem output counts seconds result", defaults=("",))


class ListError(Exception):
    """The list does not match the programs."""


def selection(listed, present):
    """Return how each program runs: its kind and what belongs to the kind."""
    left_out = [name for group in listed["notRun"] for name in group["programs"]]
    if not all(group["reason"].strip() for group in listed["notRun"]):
        raise ListError("every group in notRun needs a reason")
    plain = {kind: dict.fromkeys(listed[kind]) for kind in ("run", "runWithResults", "slow")}
    kinds = {**plain, **{kind: listed[kind] for kind in ("compiled", "scripts", "withNoctium")}}
    names = [*(name for kind in kinds.values() for name in kind), *left_out]
    names += [name for kind in plain for name in listed[kind][len(plain[kind]):]]
    if repeated := sorted({name for name in names if names.count(name) > 1}):
        raise ListError(f"listed twice: {', '.join(repeated)}")
    if missing := sorted(set(names) - present):
        raise ListError(f"listed but missing: {', '.join(missing)}")
    if misplaced := sorted(set(listed["records"]) - set(plain["run"])):
        raise ListError(f"records of programs that are not in run: {', '.join(misplaced)}")
    if unlisted := sorted(present - set(names)):
        raise ListError(f"not in {LIST.relative_to(ROOT)}: {', '.join(unlisted)}")
    return {name: (kind, detail) for kind, details in kinds.items()
            for name, detail in details.items()}


def problem(code, counts, result):
    """Say why a finished program did not show a comparison, or return None."""
    if code != 0:
        return f"exited with {code}"
    if counts is None:
        return "gave no counts"
    if counts["compiled"] == 0:
        return "compiled no Compact source"
    if counts["compared"] <= counts["statusChecks"]:
        return "compared nothing"
    if not result.strip():
        return "printed no result"
    return None


def compile_first(program, source, tools, directory):
    """Compile the contract that a program needs. Return the program and its arguments."""
    compiler, runtime = tools
    output = directory / "compact"
    subprocess.run([compiler, "--feature-ledger-10", "--skip-zk", PROGRAMS / source, output],
                   check=True, capture_output=True, text=True)
    (directory / "node_modules").symlink_to(runtime.parents[1])
    if "'./compact/" not in program.read_text():
        return program, [output, runtime]
    for path in (program, *PROGRAMS.glob("*.json")):
        shutil.copy(path, directory)
    return directory / program.name, [subprocess.check_output([compiler, "--version"],
                                                              text=True).strip()]


def command(program, tools, how, directory):
    """Return the command that runs a program and what it adds to the environment."""
    kind, detail = how
    added = {"NOCTIUM_COMPACT_COUNTS": str(directory / "counts.json"),
             "NOCTIUM_COMPACT_RUNTIME_DIR": str(tools[1])}
    arguments = list(tools)
    if kind == "compiled":
        program, arguments = compile_first(program, detail, tools, directory)
        added["NOCTIUM_COMPACT_COMPILED"] = str(PROGRAMS / detail)
    elif kind in ("scripts", "withNoctium"):
        paths = {"compactc": tools[0], "runtime": tools[1], "noctium": NOCTIUM}
        arguments = [paths[tool] for tool in detail]
    elif kind == "runWithResults":
        arguments.append(directory / "results.json")
    return [*START[program.suffix], program, *arguments], added


def run_program(program, tools, how=("run", None)):
    """Run one program and return its outcome."""
    started = time.monotonic()
    limit = SLOW_TIMEOUT_SECONDS if how[0] in NAMED_ONLY else TIMEOUT_SECONDS
    with tempfile.TemporaryDirectory() as name:
        directory = Path(name).resolve()
        report, results = directory / "counts.json", directory / "results.json"
        try:
            arguments, added = command(program, tools, how, directory)
            done = subprocess.run(arguments, check=False, cwd=ROOT, capture_output=True, text=True,
                                  timeout=limit, env={**os.environ, **added})
        except subprocess.CalledProcessError as error:
            return Outcome(f"did not compile {how[1]}", error.stderr, None,
                           time.monotonic() - started)
        except subprocess.TimeoutExpired:
            return Outcome(f"gave no result in {limit} s", "", None, time.monotonic() - started)
        counts = json.loads(report.read_text()) if report.is_file() else None
        result = done.stdout
        if how[0] == "runWithResults":
            result = results.read_text() if results.is_file() else ""
    found = problem(done.returncode, counts, result)
    if how[0] == "scripts":
        found = f"exited with {done.returncode}" if done.returncode else None
    return Outcome(found, done.stdout + done.stderr, counts, time.monotonic() - started,
                   result)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs(program, counts):
    """Return the files of the checkout that a program compiles or names."""
    sources = [ROOT / source for source in (counts or {}).get("sources", [])]
    found, waiting = set(), [program, *sources]
    while waiting:
        path = waiting.pop()
        if path in found or BUILD in path.parents or not path.is_file():
            continue
        found.add(path)
        if path.suffix == ".json":
            continue
        for name in INPUT.findall(path.read_text()):
            waiting += [Path(os.path.normpath(folder / name))
                        for folder in (path.parent, PROGRAMS, ROOT)]
    return {path for path in found - {program} if path.is_relative_to(ROOT)}


def run_record(program, outcome, version):
    """Return what the capability register needs to know about a run."""
    files = {str(path.relative_to(ROOT)): digest(path)
             for path in inputs(program, outcome.counts)}
    return {"sha256": digest(program), "inputs": dict(sorted(files.items())), "compactc": version,
            "result": outcome.problem or "passed", "seconds": round(outcome.seconds),
            **({"checked": "exit status only"} if outcome.counts is None else {})}


def in_shard(names, shard):
    """Return the names in part I of N."""
    index, total = map(int, shard.split("/"))
    if not 1 <= index <= total:
        raise ListError(f"no shard {shard}")
    part = names[index - 1::total]
    if not part:
        raise ListError(f"shard {shard} runs no program")
    return part


def run_all(names, chosen, tools, jobs):
    """Run the named programs and return their outcomes."""
    outcomes = {}
    with ThreadPoolExecutor(jobs) as pool:
        runs = {name: pool.submit(run_program, PROGRAMS / name, tools, chosen[name])
                for name in names}
        for name, run in runs.items():
            outcomes[name] = outcome = run.result()
            if outcome.problem:
                print(f"FAILED {name} {outcome.problem}\n{outcome.output}", flush=True)
            elif outcome.counts is None:
                print(f"passed {name}: {outcome.seconds:.1f} s", flush=True)
            else:
                compared = outcome.counts["compared"] - outcome.counts["statusChecks"]
                print(f"passed {name}: {compared} comparisons, {outcome.seconds:.1f} s", flush=True)
    return outcomes


def write_record(outcomes, chosen, version):
    """Put the outcomes into the record and drop the programs that no longer run."""
    kept = json.loads(RECORD.read_text())["programs"] if RECORD.is_file() else {}
    programs = {name: entry for name, entry in kept.items() if name in chosen}
    programs |= {name: run_record(PROGRAMS / name, outcome, version)
                 for name, outcome in outcomes.items()}
    text = json.dumps({"schemaVersion": 1, "programs": dict(sorted(programs.items()))}, indent=1)
    RECORD.write_text(text + "\n")


def write_results(outcomes, records, commit):
    """Write the printed result of each program that keeps one, with the commit of the run."""
    for name, outcome in outcomes.items():
        if name in records and not outcome.problem:
            result = {"commit": commit, **json.loads(outcome.result)}
            text = json.dumps(result, indent=2, ensure_ascii=False)
            (ROOT / records[name]).write_text(text + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("--shard", default="1/1", metavar="I/N")
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    parser.add_argument("--record", action="store_true")
    parser.add_argument("programs", nargs="*", metavar="PROGRAM")
    options = parser.parse_args()
    try:
        listed = json.loads(LIST.read_text())
        chosen = selection(listed,
                           {path.name for path in PROGRAMS.iterdir() if path.suffix in START})
        if unknown := sorted(set(options.programs) - set(chosen)):
            raise ListError(f"not a program that runs: {', '.join(unknown)}")
        usual = [name for name in sorted(chosen)
                 if options.record or chosen[name][0] not in NAMED_ONLY]
        names = in_shard(options.programs or usual, options.shard)
        commit = RUN["committed_head"](ROOT) if options.record else None
        tools = TOOLS["compact_tools"]()
    except (ListError, TOOLS["ToolError"], ValueError) as error:
        raise SystemExit(str(error)) from error
    outcomes = run_all(names, chosen, tools, options.jobs)
    if options.record:
        if RUN["committed_head"](ROOT) != commit:
            raise SystemExit("the checkout changed during the comparisons")
        write_results(outcomes, listed["records"], commit)
        version = subprocess.check_output([tools[0], "--version"], text=True).strip()
        write_record(outcomes, chosen, version)
    problems = [f"{name} {outcome.problem}"
                for name, outcome in outcomes.items() if outcome.problem]
    print(f"{len(names) - len(problems)} of {len(names)} comparison programs passed")
    if problems:
        raise SystemExit("\n".join(problems))


if __name__ == "__main__":
    main()
