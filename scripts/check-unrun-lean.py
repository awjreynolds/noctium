#!/usr/bin/env python3
"""Compile Lean files in the checked directories that no job runs.
Use repository-relative paths. Git-ignored files are outside the search.

Name files to compile only those. Their imports are compiled again first, so an old module file
in .lake cannot crash them or change their result.

With --all, compile every file there except the exercise solutions. Both leave out the files
in PREPARED: only a script or a workflow step can prepare what those read or import, so each
names its job and script. The check fails when the job no longer runs that script, or the
script no longer names the file. Both also build every module in Noctium/, since the library
target builds only those it imports. With --library, build those modules and stop.

Files in LOCAL run in the local evidence steps. Of the workflows only long-checks.yml may run them,
which a person starts by hand.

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
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from threading import Timer
import time

ROOT = Path(__file__).resolve().parents[1]
SUITES = runpy.run_path(str(ROOT / "scripts/check-runtime-suites.py"))
headers = runpy.run_path(str(ROOT / "scripts/lean_imports.py"))
read_imports = headers["read"]
local_source = headers["local_source"]
EXPECTED = Path("tests/lean-expected-failures.json")
CHECKED = ("contracts/", "docs/", "examples/", "proofs/", "runtime/", "scripts/", "sdk/", "site/", "tests/")
NOT_RUNNERS = {"scripts/check-unrun-lean.py"}
UNIT_TESTS = "tests/test_"
PREPARED = {
    "examples/EligibilityEscrow/Tests.lean": ("ci:assurance", "tests/project-test.sh"),
    "examples/PrivateClaim/Tests.lean": ("ci:assurance", "tests/project-test.sh"),
    "examples/NoctiumPrivateClaim/Tests.lean": ("ci:assurance", "tests/project-test.sh"),
    "examples/AggregateSerialization/Tests.lean": ("ci:assurance", "tests/project-test.sh"),
    "examples/DirectedDisclosure/Tests.lean": ("ci:assurance", "tests/project-test.sh"),
    "examples/PrivateStateCounter/Tests.lean": ("ci:assurance", "tests/project-test.sh"),
    "examples/openzeppelin/ShieldedRoleGate/Tests.lean": ("ci:assurance", "tests/project-test.sh"),
    "examples/openzeppelin/ConfidentialToken/Tests.lean": ("ci:assurance", "tests/project-test.sh"),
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
    "scripts/proofs/OwnedAccounting.lean": (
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
LOCAL = {"scripts/proofs/OwnedKernel.lean": ("scripts/proofs/replay-effect-calls.sh", "--kernel")}
LOCAL["scripts/proofs/CompareRowConstraints.lean"] = (
    "scripts/proofs/compare-row-constraints.sh", "")
LOCAL |= {name: ("scripts/proofs/replay-either-key.sh", "--kernel") for name in (
    "proofs/EitherKeyKernel.lean", "proofs/EitherKeyView.lean", "proofs/EitherKeyCircuit.lean",
    "proofs/EitherKeyReader.lean", "proofs/EitherKeyProof.lean", "tests/EitherKey/Refusals.lean",
    "tests/EitherKey/ControlKernel.lean", "tests/EitherKey/ControlRules.lean",
    "tests/EitherKey/LeakRules.lean", "tests/EitherKey/WrongPairs.lean",
    "tests/EitherKeyBlind/Kernel.lean",
    "tests/EitherKeyBlind/View.lean", "tests/EitherKeyBlind/Proof.lean")}
LOCAL |= {name: ("scripts/proofs/replay-cell-calls.sh", "--kernel") for name in (
    "proofs/TwoPersonBlindCircuit.lean", "proofs/TwoPersonBlind.lean",
    "tests/TwoPersonCalls.lean", "tests/TwoPersonAttempts.lean",
    "tests/TwoPerson/EarlierRules.lean", "tests/TwoPerson/WrongPairs.lean",
    "tests/CellGate/Circuit.lean", "tests/CellGate/Proof.lean",
    "tests/CellSwitch/SwitchOn.lean", "tests/CellSwitch/Proof.lean")}
LOCAL |= {name: ("scripts/proofs/check-either-key-plan.sh", "--kernel") for name in (
    "proofs/EitherKeyPlan.lean", "tests/EitherKey/PlanRefusals.lean",
    "tests/EitherKey/PlanFields.lean")}
LOCAL["tests/EitherKey/Hostile.lean"] = ("scripts/proofs/replay-either-key-hostile.sh", "")
EVIDENCE = "scripts/evidence-steps.sh"
BY_HAND = "long-checks:"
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
MODULE = re.compile(r"(?<![\w./])(?:contracts|tests|proofs|examples|scripts)(?:\.\w+)+")
LIBRARIES = {"Noctium", "Lean", "LeanExport", "Std", "Init", "Lake"}
COMMENT = re.compile(r"^\s*(?:#|//).*$", re.MULTILINE)
ERROR = re.compile(r"^\S+:\d+:\d+: error(?:\([\w.]+\))?: (.*)$", re.MULTILINE)
WARNING = re.compile(r"^\S+:\d+:\d+: warning(?:\([\w.]+\))?: (.*)$", re.MULTILINE)
OPEN_PROOF = "declaration uses `sorry`"
TIMEOUT_SECONDS = 600
TIMED_OUT = 124
RESULTS: set[str] = set()
WRONG: set[str] = set()
PEAKS: dict[str, int] = {}


def repository_files(root: Path) -> list[str]:
    """Tracked files, and new files that are not ignored."""
    command = ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"]
    listed = subprocess.run(command, cwd=root, capture_output=True, text=True, check=True)
    return sorted({name for name in listed.stdout.split("\0") if name and (root / name).is_file()})


def named_imports(root: Path, files: list[str]) -> dict[str, tuple[str, ...]]:
    """Map each file to the modules that its header names, on a machine without Lean."""
    return {name: headers["header"]((root / name).read_text()) for name in files}


def imports(root: Path, lean: set[str], read=read_imports) -> dict[str, dict[str, str]]:
    """Map each Lean file to its imported modules and their local files.

    Some test files import a sibling by its bare name, as if tests/ or their own directory
    were the root.
    """
    found = {}
    for source, modules in read(root, sorted(lean)).items():
        local = {}
        for module in modules:
            candidate = local_source(source, module, lean)
            if candidate and not candidate.startswith("Noctium"):
                local[module] = candidate
        found[source] = local
    return found


def unresolved(root: Path, graph: dict[str, dict[str, str]], sources: set[str]) -> list[str]:
    """Name each import that is no library and no file here, which an old module file would hide."""
    return [
        f"{source} imports {module}, which is no file here"
        for source, modules in read_imports(root, sorted(sources)).items()
        for module in modules
        if module not in graph[source] and module.split(".")[0] not in LIBRARIES
    ]


def runners(root: Path) -> list[str]:
    """Return the text of each workflow step, and of each script that one calls.

    A unit test names Lean files to check their digests, so it does not count.
    """
    steps = SUITES["workflow_steps"](root)
    called = set(SUITES["called_scripts"](root, steps)) - NOT_RUNNERS
    return [text for _, text in steps] + [
        (root / name).read_text() for name in called if not name.startswith(UNIT_TESTS)]


SHELL_CALL = re.compile(
    r"""(?:^|[;&|]|(?:^|\s)(?:then|do|else)\s+)\s*(?:check\s+)?(?:(?:bash|sh|source|\.)\s+(?:-\w+\s+)*)?"""
    r"""["']?(?:(?:\./|\$\{?\w+\}?/))?(tests/[\w.-]+\.sh)(?=["'\s;&|)]|$)""", re.M)
PROGRAM_CALL = re.compile(
    r"""(?:^\s*["'](?:bash|sh)\s+|["'](?:bash|sh)["']\s*,\s*\[?["']|"""
    r"""(?:run|Popen|check_call|spawn|execFile)\(\s*\[?["'])(?:\./)?(tests/[\w.-]+\.sh)\b""", re.M)


def unrun_shell(root: Path, files: list[str]) -> list[str]:
    """Return top-level shell tests without a command in another file."""
    missing = {name for name in files if re.fullmatch(r"tests/[^/]+\.sh", name)}
    for _, step in SUITES["workflow_steps"](root):
        missing.difference_update(SHELL_CALL.findall(SUITES["joined"](step)))
    for name in files:
        if not name.endswith((".sh", ".py", ".mjs", ".js", ".ts")):
            continue
        text = (root / name).read_text()
        if "tests/" not in text:
            continue
        pattern = SHELL_CALL if name.endswith(".sh") else PROGRAM_CALL
        calls = set(pattern.findall(COMMENT.sub("", SUITES["joined"](text))))
        missing.difference_update(calls - {name})
    return sorted(missing)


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
    return {name for name in named if not name.startswith(EXERCISES)} - PREPARED.keys() - LOCAL.keys()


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


def misplaced(root: Path, local: dict[str, tuple[str, str]]) -> list[str]:
    """Say which local files no evidence step runs, and which ones another workflow runs."""
    steps = [step for step in SUITES["workflow_steps"](root) if not step[0].startswith(BY_HAND)]
    hosted = [text for _, text in steps]
    hosted += [(root / name).read_text() for name in SUITES["called_scripts"](root, steps)
               if name != EVIDENCE and not name.startswith(UNIT_TESTS)]
    evidence = (root / EVIDENCE).read_text()
    found = []
    for source, (script, option) in local.items():
        name = re.escape(Path(script).name)
        call = re.compile(name + r"[\"']?\s+" + re.escape(option) + r"\b" if option
                          else r"\bbash\s+[\"']?(?:\S*/)?" + name + r"(?![\w.-])")
        named = f"passes {option} to {script}" if option else f"runs {script}"
        if source not in SOURCE.findall(COMMENT.sub("", (root / script).read_text())):
            found.append(f"{source}: {script} does not name it")
        if not call.search(COMMENT.sub("", evidence)):
            found.append(f"{source}: no evidence step {named}")
        if any(call.search(COMMENT.sub("", text)) for text in hosted):
            found.append(f"{source}: a workflow {named}")
    return found


def ended(code: int) -> str:
    """Say how a run ended that gave neither an answer nor a refusal."""
    if code == TIMED_OUT:
        return "timeout"
    number = -code if code < 0 else code - 128
    if number in set(signal.Signals):
        return f"crashed with {signal.Signals(number).name}"
    return f"exit code {code}"


def problem(source: str, code: int, output: str, errors: list[str]) -> str | None:
    """Explain why a result is wrong. The errors must match one for one, in order."""
    if code not in (0, 1):
        return f"did not finish: {ended(code)}\n{output}"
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


def measured(command: list[str], env: dict[str, str]) -> tuple[int, str, int]:
    """Run a command. Return its exit code, its output and the peak memory of its process in MiB."""
    with TemporaryFile("w+") as log:
        child = subprocess.Popen(command, env=env, stdout=log, stderr=subprocess.STDOUT)
        timer = Timer(TIMEOUT_SECONDS, child.kill)
        timer.start()
        _, status, usage = os.wait4(child.pid, 0)
        late = not timer.is_alive()
        timer.cancel()
        child.returncode = os.waitstatus_to_exitcode(status)
        peak = usage.ru_maxrss // (1024**2 if sys.platform == "darwin" else 1024)
        if late and child.returncode == -signal.SIGKILL:
            return TIMED_OUT, f"no result after {TIMEOUT_SECONDS} seconds", peak
        log.seek(0)
        return child.returncode, log.read(), peak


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
    env = {**os.environ, "LEAN_PATH": str(local) + os.pathsep + os.environ["LEAN_PATH"]}
    started = time.monotonic()
    code, text, peak = measured(command, env)
    PEAKS[source] = max(PEAKS.get(source, 0), peak)
    return code, text, time.monotonic() - started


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


def imported_modules(sources: set[str]) -> list[str]:
    """Name the library modules that these files import."""
    found = {name for names in read_imports(ROOT, sorted(sources)).values() for name in names}
    return sorted(name for name in found if name.split(".")[0] == "Noctium")


def lake_build(*targets: str) -> None:
    """Refuse a missing or stale target on a machine using the verified build."""
    flags = ["--no-build"] if os.environ.get("NOCTIUM_LEAN_PREBUILT") == "1" else []
    subprocess.run(["lake", *flags, "build", *targets], check=True)


def build_library(modules: list[str]) -> None:
    """Build these modules and the compiled library, and refuse a warning."""
    lake_build("--wfail", "--log-level=warning", "Noctium:shared", *modules)


def lean_command(scratch: Path, modules: list[str] | None = None) -> list[str]:
    """Build these modules and load the compiled compiler.

    Without the compiled library, Lean interprets the compiler and large circuits take minutes.
    """
    if modules is None:
        modules = library_modules(repository_files(ROOT))
    build_library(modules)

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
    lake_build("noctium")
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
                    WRONG.add(job[1])
                    print(f"{job[1]}: {wrong}", file=sys.stderr, flush=True)
                order.done(job)
    return failures


def check(
    jobs: dict[tuple, set[tuple]], expected: dict[str, dict], workers: int, modules: list[str]
) -> int:
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=parent, prefix="unrun-lean.") as directory:
        scratch = Path(directory)
        lean = lean_command(scratch, modules)
        emit_token([source for _, source in jobs], scratch)
        return compile_jobs(lean, jobs, expected, workers, scratch)


def check_imports(graph, jobs, expected, workers, *, all_library=False, extra_modules=()):
    compiled = {source for _, source in jobs}
    if missing := unresolved(ROOT, graph, compiled):
        raise SystemExit("\n".join(missing))
    modules = library_modules(sorted(graph)) if all_library else imported_modules(compiled)
    return check(jobs, expected, workers, sorted(set(modules).union(extra_modules)))


def hosted_proofs(root: Path) -> list[str]:
    """Every file in proofs/ that a workflow may compile."""
    found = {path.relative_to(root).as_posix() for path in (root / "proofs").rglob("*.lean")}
    return sorted(found - LOCAL.keys())


def check_selected(sources: list[str], *, all_library: bool = False) -> int:
    files = {name for name in repository_files(ROOT) if name.endswith(".lean")}
    graph = imports(ROOT, files)
    jobs = jobs_for(sources, graph)
    if missing := set(sources) - {source for _, source in jobs}:
        raise ValueError(f"Missing Lean jobs: {sorted(missing)}")
    failures = check_imports(graph, jobs, {}, 4, all_library=all_library)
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
    jobs = {name: job for name, (job, _) in PREPARED.items()}
    jobs |= {name: f"local evidence, {script} {option}".rstrip()
             for name, (script, option) in LOCAL.items()}
    return {name: jobs.get(name, EXERCISE_JOB)
            for name in names if name in jobs or name.startswith(EXERCISES)}


def divided(sources: list[str], graph: dict[str, dict[str, str]], parts: int) -> list[list[str]]:
    """Pack by measured seconds, counting each imported job once per machine."""
    seconds = json.loads((ROOT / "scripts/lean-file-seconds.json").read_text())
    needs = {name: set(jobs_for([name], graph)) for name in sources}

    def cost(jobs):
        return sum(seconds.get(source, 1) for _, source in jobs)

    order = sorted(needs, key=lambda name: (-cost(needs[name]), name))

    def packed(limit):
        files = [[] for _ in range(parts)]
        jobs = [set() for _ in range(parts)]
        loads = [0] * parts
        for name in order:
            added = [cost(needs[name] - held) for held in jobs]
            free = [i for i in range(parts) if loads[i] + added[i] <= limit]
            if not free:
                return None
            best = min(free, key=lambda i: (added[i], loads[i], i))
            files[best].append(name)
            jobs[best] |= needs[name]
            loads[best] += added[best]
        return [sorted(own) for own in files]

    low, high = 0, sum(map(cost, needs.values()))
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (low, middle) if packed(middle) else (middle, high)
    return packed(high) or []


def record_part(sources: list[str], part: int, parts: int, path: Path) -> None:
    """Write the peak memory of each file of a part and whether it gave its expected result."""
    files = {name: {"peakMiB": PEAKS[name], "right": name not in WRONG} for name in sources if name in RESULTS}
    path.write_text(json.dumps({"part": part, "parts": parts, "files": files}, indent=1) + "\n")


def joined(division: list[list[str]], folder: Path) -> tuple[dict[str, dict], list[str]]:
    """Return the files of all parts, and every file without exactly one right result in its part."""
    found, problems = {}, []
    parts = len(division)
    for part, own in enumerate(division, 1):
        path = folder / f"{part}.json"
        if not path.is_file():
            problems.append(f"part {part}: no record")
            continue
        record = json.loads(path.read_text())
        if (record["part"], record["parts"]) != (part, parts):
            problems.append(f"part {part}: a record of part {record['part']} of {record['parts']}")
            continue
        problems += [f"part {part}: not checked: {name}" for name in own if name not in record["files"]]
        problems += [f"part {part}: no file of this part: {name}" for name in record["files"] if name not in own]
        problems += [f"part {part}: wrong: {name}" for name, row in record["files"].items() if row["right"] is not True]
        found |= record["files"]
    return found, problems


def join(division: list[list[str]], expected: dict[str, dict], folder: Path) -> int:
    """Print the ten files with the highest peak and the totals. Fail unless every file was right."""
    found, problems = joined(division, folder)
    print("| Peak MiB | Lean file |\n| --- | --- |")
    for name, row in sorted(found.items(), key=lambda item: -item[1]["peakMiB"])[:10]:
        print(f"| {row['peakMiB']} | {name} |")
    print()
    for problem in problems:
        print(f"- FAIL {problem}")
    print(f"{len(found)} of {sum(map(len, division))} Lean files checked in {len(division)} parts, "
          f"{len(set(expected) & set(found))} expected to fail, {len(problems)} problems")
    return int(bool(problems))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", help="check only these files and what they import")
    parser.add_argument("--jobs", type=int, default=4, help="files to compile at once")
    parser.add_argument("--all", action="store_true", help="include files that scripts run")
    parser.add_argument("--shell", action="store_true", help="check callers of tests/*.sh instead of compiling Lean")
    parser.add_argument("--library", action="store_true", help="build every library module and stop")
    parser.add_argument("--list", action="store_true", help="print the files and stop")
    parser.add_argument("--part", metavar="P/N", help="check only part P of N parts")
    parser.add_argument("--record", type=Path, help="write the result of each file of a part")
    parser.add_argument("--join", nargs=2, metavar=("N", "FOLDER"), help="join the records of N parts")
    args = parser.parse_args()
    if args.join and (args.part or args.record) or args.record and not args.part:
        parser.error("--record needs --part, and --join stands alone")
    part, parts = map(int, args.part.split("/")) if args.part else (1, 1)
    if not 1 <= part <= parts:
        parser.error(f"no part {args.part}")
    os.chdir(ROOT)
    files = repository_files(ROOT)
    if args.shell:
        missing = unrun_shell(ROOT, files)
        for name in missing:
            print(f"{name}: no caller", file=sys.stderr)
        return int(bool(missing))
    if args.library:
        build_library(library_modules(files))
        return 0
    lean = {name for name in files if name.endswith(".lean")}
    graph = imports(ROOT, lean, named_imports if args.join else read_imports)
    expected = preflight(ROOT, graph)
    if refused := sorted(set(args.files) - every(graph)):
        jobs = separate_jobs(set(refused))
        reasons = []
        for name in refused:
            if name in jobs:
                reasons.append(f"{name}: use {jobs[name]}")
            elif not name.startswith(CHECKED):
                reasons.append(f"{name}: outside the checked directories. For a new proof, "
                               "use tests/MyContract/Proof.lean and update its imports.")
            else:
                reasons.append(f"{name}: check the path from the repository root and whether Git ignores the file.")
        raise SystemExit("\n".join(reasons))
    selected = every(graph) if args.all else set(unrun(ROOT, graph)) - LOCAL.keys()
    sources = sorted(set(args.files) or selected | set(expected))
    if args.join:
        return join(divided(sources, graph, int(args.join[0])), expected, Path(args.join[1]))
    if args.part:
        sources = divided(sources, graph, parts)[part - 1]
    if args.list:
        print("\n".join(sources))
        return 0
    started = time.monotonic()
    jobs = jobs_for(sources, graph)
    compiled = {source for _, source in jobs}
    if missing := unresolved(ROOT, graph, compiled):
        raise SystemExit("\n".join(missing))
    modules = library_modules(files)
    if args.files:
        modules = imported_modules(compiled)
    failures = check(jobs, expected, args.jobs, modules)
    if args.record:
        record_part(sources, part, parts, args.record)
    print(
        f"{len(sources)} Lean files checked, {len(set(expected) & set(sources))} expected to fail, "
        f"{failures} wrong, in {time.monotonic() - started:.0f}s"
    )
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
