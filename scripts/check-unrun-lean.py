#!/usr/bin/env python3
"""Compile every Lean file in tests/, proofs/, examples/, scripts/ and sdk/ that no job runs.

With --all, compile every file there except the exercise solutions. Both leave out the files
in PREPARED: only a script or a workflow step can prepare what those read or import, so each
names its job and script. The check fails when the job no longer runs that script, or the
script no longer names the file. Both also build every module in Noctium/, since the library
target builds only those it imports.

New files are found automatically. A file counts as run when a workflow step, or a script that
one calls directly or through a shell script, names its path or module, or when a file that is
run imports it. A unit test does not count. Run `lake build noctium` first.
tests/lean-expected-failures.json lists the files that must fail, with their errors. This check
compiles those as well.

The library must build without warnings. Each fixture must produce exactly its listed open-proof
and uninitialized cell warnings in order.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
SUITES = runpy.run_path(str(ROOT / "scripts/check-runtime-suites.py"))
EXPECTED = Path("tests/lean-expected-failures.json")
CHECKED = ("tests/", "proofs/", "examples/", "scripts/", "sdk/")
NOT_RUNNERS = {"scripts/check-unrun-lean.py"}
UNIT_TESTS = "tests/test_"
PREPARED = {
    "tests/UInt128LedgerReadBoundArtifacts.lean": ("ci:lean", None),
    "tests/scalars/BoundedScalarsReplay.lean": (
        "ci:lean", "tests/scalars/replay-bounded-scalars.sh"),
    "tests/EffectCallInventory.lean": (
        "ci:assurance", "scripts/proofs/replay-effect-calls.sh"),
    "scripts/proofs/AlwaysOnBaseline.lean": (
        "native-proofs:native-row-checks", "scripts/proofs/replay-always-on-rewrites.py"),
    "scripts/proofs/TicketPairReceipt.lean": (
        "native-proofs:native-row-checks", "scripts/proofs/replay-ticket-pair.py"),
    "scripts/proofs/CompareEffectMachine.lean": (
        "ci:assurance", "scripts/proofs/replay-effect-calls.sh"),
    "scripts/proofs/CompareEffectRows.lean": (
        "ci:assurance", "scripts/proofs/replay-effect-calls.sh"),
    "scripts/proofs/EffectCallReplay.lean": (
        "ci:assurance", "scripts/proofs/replay-effect-calls.sh"),
    "scripts/proofs/EffectCallPlanReplay.lean": (
        "ci:assurance", "scripts/proofs/replay-effect-calls.sh"),
    "scripts/proofs/OwnedCalls.lean": (
        "ci:assurance", "scripts/proofs/replay-effect-calls.sh"),
    "scripts/proofs/HelperLowering.lean": (
        "ci:assurance", "scripts/proofs/replay-helper-lowering.sh"),
    "scripts/proofs/ShippedOperations.lean": (
        "ci:assurance", "scripts/proofs/replay-shipped-operations.sh"),
    "tests/exercises/PairCertificates.lean": (
        "ci:review-workflow", "tests/exercises/check_exercises.py"),
}
TOKEN_FIXTURE = "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"  # Proofs that read emitted token artifacts.
EXERCISES = "tests/exercises/reference/"
EXERCISE_JOB = "ci:review-workflow"
OPEN_PROOFS = {
    "tests/exercises/start/BoothProof.lean": 2,
    "tests/exercises/start/ClaimProperty.lean": 5,
    "tests/exercises/start/Joint.lean": 6,
    "tests/exercises/start/QuotaProof.lean": 2,
    "tests/exercises/start/RegistryProperty.lean": 4,
    "tests/exercises/start/VoucherProof.lean": 11,
    "tests/proof-corpus/negatives/Claim.lean": 1,
    "tests/Verification.lean": 2,
}
CELL_WARNINGS = {
    "tests/CallCertificateScope.lean": [
        ("TwoCalls", "left"), ("TwoCalls", "right"), ("Limited", "left"), ("Limited", "limit"),
        ("ReadBack", "left"), ("Mapped", "left"),
    ],
    "tests/CoinRefusals.lean": [
        ("KnownColors", "accepted"), ("StoredDesk", "stored"), ("StoredDesk", "storedOffice"),
        ("UnusedCallerDesk", "stored"), ("UnusedCallerDesk", "storedOffice"),
    ],
    "tests/ConstraintLimits.lean": [
        ("ConstraintLimits", "stored254"), ("ConstraintLimits", "stored1000"), ("ConstraintLimits", "stored8"),
        ("ConstraintLimits", "stored248"), ("ConstraintLimits", "stored0"), ("ConstraintLimits", "storedBool"),
        ("ConstraintLimits", "storedBytes"), ("ConstraintLimits", "storedScalar"),
    ],
    "tests/ConstructorLoops.lean": [("InitializeOtherAfterRead", "total")],
    "tests/DishonestProver/Contract.lean": [("Split", "label")],
    "tests/Frontend.lean": [("ArithmeticContract", "value")],
    "tests/ImplicitDefaults.lean": [("ImplicitDefaults", "amount"), ("ImplicitDefaults", "enabled")],
    "tests/Initialization.lean": [
        ("DefaultInitialization", "amount"), ("DefaultInitialization", "flag"), ("PrivateInitialization", "flag"),
    ],
    "tests/Issue43EffectBlocks.lean": [("Issue43EffectBlocks", "left"), ("Issue43EffectBlocks", "right")],
    "tests/Issue65StateOrdering.lean": [("OrderedState", "untouched")],
    "tests/Issue66GenericState.lean": [("Issue66MixedState", "untouched")],
    "tests/MacroCoinSets.lean": [("DirectSet", "pot"), ("MacroSet", "pot")],
    "tests/RefusalMessages.lean": [("RefusalMessages", "total")],
    "tests/ShippedApplicability.lean": [
        ("ShippedApplicabilityTests.CounterTree", "totalSupply"), ("ShippedApplicabilityTests.SupplyOnly", "totalSupply"),
    ],
    "tests/SkippedOpaqueReads.lean": [("SkippedOpaqueReads", "title")],
    "tests/UInt128BoundProbe.lean": [("UInt128BoundProbe", "totalSupply")],
    "tests/UInt128LedgerReadBound.lean": [("UInt128LedgerReadBoundFixture", "totalSupply")],
    "tests/exercises/start/Booth.lean": [("Booth", "sold")],
    "tests/layout-migration/kinds-next/Badge.lean": [
        ("Badge", "count"), ("Badge", "flags"), ("Badge", "level"), ("Badge", "owner"), ("Badge", "label"),
    ],
    "tests/layout-migration/resealed-next/ByteTotal.lean": [("ByteTotal", "sum")],
    "tests/layout-migration/wide-next/Wide.lean": [("Wide", "c0"), ("Wide", "c15")],
    "tests/scalars/GuardedScalarCandidateFrame.lean": [("MixedGuardedScalarCandidateFrame", "nonce")],
}
SOURCE = re.compile(r"[\w./-]+\.lean\b")
MODULE = re.compile(r"(?<![\w./])(?:tests|proofs|examples|scripts)(?:\.\w+)+")
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)", re.MULTILINE)
COMMENT = re.compile(r"^\s*(?:#|//).*$", re.MULTILINE)
ERROR = re.compile(r"^\S+:\d+:\d+: error(?:\([\w.]+\))?: (.*)$", re.MULTILINE)
WARNING = re.compile(r"^\S+:\d+:\d+: warning(?:\([\w.]+\))?: (.*)$", re.MULTILINE)
OPEN_PROOF = "declaration uses `sorry`"
TIMEOUT_SECONDS = 600
RESULTS: set[str] = set()


def repository_files(root: Path) -> list[str]:
    """Tracked files, and new files that are not ignored."""
    command = ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"]
    listed = subprocess.run(command, cwd=root, capture_output=True, text=True, check=True)
    return sorted({name for name in listed.stdout.split("\0") if name and (root / name).is_file()})


def imports(root: Path, lean: set[str]) -> dict[str, dict[str, str]]:
    """Map each Lean file to its imported modules and their local files.

    Some test files import a sibling by its bare name, as if tests/ or their own directory
    were the root.
    """
    found = {}
    for source in lean:
        local = {}
        for module in IMPORT.findall((root / source).read_text()):
            path = module.replace(".", "/") + ".lean"
            for candidate in (path, "tests/" + path, str(Path(source).parent / path)):
                if candidate in lean and not candidate.startswith("Noctium"):
                    local[module] = candidate
                    break
        found[source] = local
    return found


def runners(root: Path) -> list[str]:
    """Return the text of each workflow step, and of each script that one calls.

    A unit test names Lean files to check their digests, so it does not count.
    """
    steps = SUITES["workflow_steps"](root)
    called = set(SUITES["called_scripts"](root, steps)) - NOT_RUNNERS
    return [text for _, text in steps] + [
        (root / name).read_text() for name in called if not name.startswith(UNIT_TESTS)]


def unrun(root: Path, graph: dict[str, dict[str, str]]) -> list[str]:
    """Checked files that no runner names and no run file imports."""
    pending = []
    for text in runners(root):
        text = COMMENT.sub("", text)
        pending += SOURCE.findall(text)
        pending += [module.replace(".", "/") + ".lean" for module in MODULE.findall(text)]
    run = set()
    while pending:
        source = pending.pop().removeprefix("./")
        if source in graph and source not in run:
            run.add(source)
            pending += graph[source].values()
    return sorted(name for name in graph if name.startswith(CHECKED) and name not in run)


def every(graph: dict[str, dict[str, str]]) -> set[str]:
    """Checked files that compile without a script's preparation."""
    # check_exercises.py overlays the solutions on start/, whose modules they import.
    named = {name for name in graph if name.startswith(CHECKED)}
    return {name for name in named if not name.startswith(EXERCISES)} - PREPARED.keys()


def unprepared(root: Path, prepared: dict[str, tuple[str, str | None]]) -> list[str]:
    """Say which prepared files no workflow job compiles any more."""
    steps = SUITES["workflow_steps"](root)
    scripts = SUITES["called_scripts"](root, steps)
    found = []
    for source, (job, script) in prepared.items():
        texts = [text for place, text in steps if place == job]
        if not texts:
            found.append(f"{source}: no workflow has the job {job}")
            continue
        if script is not None:
            if job not in scripts.get(script, ()):
                found.append(f"{source}: the job {job} does not run {script}")
                continue
            texts = [(root / script).read_text()]
        if source not in SOURCE.findall(COMMENT.sub("", "\n".join(texts))):
            found.append(f"{source}: {script or job} does not name it")
    return found


def problem(source: str, code: int, output: str, errors: list[str]) -> str | None:
    """Explain why a result is wrong. The errors must match one for one, in order."""
    warnings = WARNING.findall(output)
    expected = OPEN_PROOFS.get(source, 0)
    expected_warnings = [OPEN_PROOF] * expected + [
        f"contract '{contract}' reads cell '{cell}', but no constructor initializes it and no entrypoint writes it. "
        "Fresh deployments keep the default value."
        for contract, cell in CELL_WARNINGS.get(source, [])
    ]
    if warnings != expected_warnings:
        return f"expected warnings in order: {expected_warnings}, warnings received: {len(warnings)}\n{output}"
    if not errors:
        return None if code == 0 else f"does not compile\n{output}"
    if code == 0:
        return f"now compiles. Remove it from {EXPECTED}"
    actual = ERROR.findall(output)
    if len(actual) == len(errors) and all(map(str.__contains__, actual, errors)):
        return None
    return f"expected these errors in order: {errors}\n{output}"


def project_library(scratch: Path, source: str) -> Path:
    return scratch / "projects" / Path(source).parent


def compile_file(
    lean: list[str], module: str, source: str, scratch: Path
) -> tuple[int, str, float]:
    """Compile one source as the given module, which decides its output path."""
    path = module.replace(".", "/")
    local = project_library(scratch, source)
    output = (local if module == "Contract" else scratch) / (path + ".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    base = source.removesuffix(path + ".lean") or "."
    command = [*lean, f"--root={base}", "-o", str(output), "-i", str(output.with_suffix(".ilean")),
               source]
    started = time.monotonic()
    try:
        result = subprocess.run(
            command,
            env={**os.environ, "LEAN_PATH": str(local) + os.pathsep + os.environ["LEAN_PATH"]},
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


def library_modules(files: list[str]) -> list[str]:
    """Name every module of the library, also those that nothing imports."""
    return [
        name.removesuffix(".lean").replace("/", ".")
        for name in files
        if name.startswith("Noctium/") and name.endswith(".lean")
    ]


def lean_command(scratch: Path, modules: list[str] | None = None) -> list[str]:
    """Build the library and load the compiled compiler.

    Without the compiled library, Lean interprets the compiler and large circuits take minutes.
    """
    if modules is None:
        modules = library_modules(repository_files(ROOT))
    build = ["lake", "build", "--wfail", "--log-level=warning", "Noctium:shared", *modules]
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


def emit_token(sources: list[str], scratch: Path) -> None:
    """Compile the confidential token now if a source reads its artifacts."""
    if not any(TOKEN_FIXTURE in (ROOT / source).read_text() for source in sources):
        return
    subprocess.run(["lake", "build", "noctium"], check=True)
    output = scratch / "token-artifacts"
    command = [".lake/build/bin/noctium", "compile", "examples/openzeppelin/ConfidentialToken.lean"]
    command += ["--target", "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"]
    command += ["--emit", "ledger", "--emit", "witness", "--output", str(output)]
    subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
    os.environ[TOKEN_FIXTURE] = str(output)


def compile_jobs(
    lean: list[str],
    jobs: dict[tuple, set[tuple]],
    expected: dict[str, dict],
    workers: int,
    scratch: Path,
) -> int:
    """Run every job after its imports and return the number of files with a wrong result."""
    order = TopologicalSorter(jobs)
    order.prepare()
    failures = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        running = {}
        while order.is_active():
            for job in order.get_ready():
                running[pool.submit(compile_file, lean, *job, scratch)] = job
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                job = running.pop(future)
                code, output, seconds = future.result()
                wrong = problem(job[1], code, output, expected.get(job[1], {}).get("errors", []))
                print(f"{'FAIL' if wrong else 'ok'} {seconds:.1f}s {job[1]}", flush=True)
                RESULTS.add(job[1])
                if wrong:
                    failures += 1
                    print(f"{job[1]}: {wrong}", file=sys.stderr, flush=True)
                order.done(job)
    return failures


def check(jobs: dict[tuple, set[tuple]], expected: dict[str, dict], workers: int) -> int:
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=parent, prefix="unrun-lean.") as directory:
        scratch = Path(directory)
        lean = lean_command(scratch)
        emit_token([source for _, source in jobs], scratch)
        return compile_jobs(lean, jobs, expected, workers, scratch)


def check_selected(sources: list[str]) -> int:
    files = {name for name in repository_files(ROOT) if name.endswith(".lean")}
    jobs = jobs_for(sources, imports(ROOT, files))
    if missing := set(sources) - {source for _, source in jobs}:
        raise ValueError(f"Missing Lean jobs: {sorted(missing)}")
    inputs = [source for _, source in jobs]
    modules = sorted({module for source in inputs for module in IMPORT.findall(Path(source).read_text())
                      if module == "Noctium" or module.startswith("Noctium.")})
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=parent, prefix="selected.") as directory:
        scratch = Path(directory)
        lean = lean_command(scratch, modules)
        emit_token(inputs, scratch)
        os.environ["LEAN_NUM_THREADS"] = "1"
        failures = compile_jobs(lean, jobs, {}, 4, scratch)
    print(f"{len(sources)} selected modules, {len(jobs)} files including imports, {failures} failures")
    return failures


def preflight(root: Path, graph: dict[str, dict[str, str]]) -> dict[str, dict]:
    """Return the expected failures. Refuse a missing expected file and a prepared file without its job."""
    expected = json.loads((root / EXPECTED).read_text())
    if missing := sorted((set(expected) | set(CELL_WARNINGS)) - set(graph)):
        raise SystemExit(f"diagnostic expectations name missing files: {missing}")
    if gone := unprepared(root, PREPARED):
        raise SystemExit("No job compiles these Lean files:\n" + "\n".join(gone))
    return expected


def separate_jobs(names: set[str]) -> dict[str, str]:
    """Name the job of each given file that this check cannot compile."""
    return {name: PREPARED[name][0] if name in PREPARED else EXERCISE_JOB
            for name in names if name in PREPARED or name.startswith(EXERCISES)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, help="files to compile at once")
    parser.add_argument("--all", action="store_true", help="include files that scripts run")
    parser.add_argument("--list", action="store_true", help="print the files and stop")
    args = parser.parse_args()
    os.chdir(ROOT)
    files = repository_files(ROOT)
    graph = imports(ROOT, {name for name in files if name.endswith(".lean")})
    expected = preflight(ROOT, graph)
    selected = every(graph) if args.all else set(unrun(ROOT, graph))
    sources = sorted(selected | set(expected))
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
