#!/usr/bin/env python3
"""Run our long checks in parts on GitHub's machines, and join the results.

  long-checks.py plan COMMIT SUITE    refuse a wrong request, print the parts for the workflow
  long-checks.py prepare-lean COMMIT SUITE   build and seal the targets for this run
  long-checks.py run SUITE PART OUT   run one part in the current checkout, write its results
  long-checks.py join COMMIT SUITE RESULTS OUTCOME
                                      fail unless every part ran and passed
  long-checks.py records SUITE RESULTS
                                      join the records of all parts, in the tested checkout

.github/workflows/long-checks.yml starts it. The guide is docs/development/long-checks.md.
"""

import argparse
import hashlib
from itertools import accumulate
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import time
import tomllib

MACHINES = 12
LEAN_PARTS = 4
RANDOM_PARTS = 4
FRESH_PARTS = 8
PART_SIZE = 5000
BATCH = 500
SEED_SECONDS = (
    (36.2, 38.9, 68.3, 38.1, 35.3, 57.5, 42.7, 36.0, 50.0, 50.1, 32.0, 36.1, 55.2, 33.7, 46.4, 37.4),
    (42.3, 40.0, 44.0, 40.0, 49.5, 45.9, 44.8, 45.4, 49.8, 34.6, 65.0, 46.3, 43.0, 40.9, 47.7, 62.1),
    (81.5, 40.8, 60.2, 46.2, 44.3, 53.5, 65.3, 45.3, 44.0, 55.1, 72.5, 71.2),
)
BUILD_PATHS = {
    "lean-files": (".lake/build",),
    "random-contracts": (
        ".lake/build/lib", "runtime/target/debug/noctium-replay",
        "build/experiments/random-contracts/oleans", "build/experiments/random-contracts/stamp",
    ),
}
FIRST_SEED, LAST_SEED = 1001, 3400
SEED_REPORT = "build/experiments/random-contracts-report.json"
JUDGE = "cargo build --locked --manifest-path runtime/Cargo.toml --bin noctium-replay"
GENERATOR = (
    "python3 -B -c 'import sys; sys.path.insert(0, \"scripts\"); "
    "import random_contracts; random_contracts.build()'"
)
RESULT_LINK = "build/experiments/long-checks"
RELEASE_RECORD = "release-live.json"
STOP_RECORD = "either-key-live.json"
HOST_RECORD = "host-run.json"
BOUNDED_RECORD = "bounded-live.json"
USUAL_RECORD = "usual-live.json"
CLIENT_RECORD = "client-live.json"
STEPS = {"core-promises": "R6-core", "scalar-review": "R6-i0"}
RESULT_FILES = ("result.json", "details.json")
EVIDENCE = {
    "planted-faults": "faults.json",
    "lean-files": "lean-files.json",
    "release-network": RELEASE_RECORD,
    "stop-network": STOP_RECORD,
    "host-recovery": HOST_RECORD,
    "bounded-network": BOUNDED_RECORD,
    "usual-network": USUAL_RECORD,
    "client-network": CLIENT_RECORD,
    **{suite: f"{suite}.json" for suite in STEPS},
}
NAMES_COMMIT = {"release-network", "stop-network", "host-recovery", "bounded-network", "usual-network",
                "client-network", *STEPS}
IMAGES = (
    "midnightntwrk/midnight-node@sha256:966c8171a4895e248c6f21774229a273e42bf0818dc7d6393adff526d2de9aa4",
    "node@sha256:e67514e5d0f6c46656005e1b693b2ec9d52e80b641307de684d4a015ba7a4eaf",
)
FAULTS = "python3 -B scripts/lean-mutations.py --reserve 5"
FAULT_LIBRARY = "build/experiments/fault-library"
WHOLE_LIBRARY = "python3 -B scripts/check-unrun-lean.py --library"
LEAN_FILES = "python3 -B scripts/check-unrun-lean.py --all"
DIVIDED = {"random-contracts", "planted-faults", "lean-files"}
RELEASE_CHECK = "python3 -B scripts/proofs/release-trace.py try"
STOP_CHECK = "python3 -B scripts/proofs/stop-trace.py try"
HOST_CHECK = "python3 -B scripts/localnet/check-host-run.py try"
BOUNDED_CHECK = "python3 -B scripts/proofs/bounded-trace.py try"
PULL_IMAGES = f"bash scripts/proofs/pull-localnet-images.sh {' '.join(IMAGES)}"
FETCH_PARAMETERS = "python3 -B scripts/proving_parameters.py --fetch build/verified-params"
RECORDS = {
    "planted-faults": FAULTS,
    "lean-files": LEAN_FILES,
    "release-network": RELEASE_CHECK,
    "stop-network": STOP_CHECK,
    "host-recovery": HOST_CHECK,
    "bounded-network": BOUNDED_CHECK,
    "usual-network": "python3 -B scripts/proofs/usual-trace.py try",
    "client-network": "python3 -B scripts/proofs/usual-trace.py client",
    **{suite: f"python3 -B scripts/proofs/step-run.py try {step}" for suite, step in STEPS.items()},
}
LIVE_RUN = "bash scripts/proofs/replay-either-key-localnet.sh"


def network_run(command, record, *tools):
    """Return the commands that prepare a machine, make one live run and keep its record."""
    setup = [PULL_IMAGES, FETCH_PARAMETERS, *tools,
             "cargo fetch --locked --manifest-path runtime/Cargo.toml"]
    destination = f"{RESULT_LINK}/{record}"
    if record in (USUAL_RECORD, CLIENT_RECORD):
        return [*setup, f"{command} --output {destination}"]
    return [*setup, command, f"cp build/experiments/{record} {destination}"]


def step_run(suite, *commands):
    """Return the commands that run an evidence step and then write its record."""
    record = f"python3 -B scripts/proofs/step-run.py record {STEPS[suite]}"
    return [*commands, f"{record} {RESULT_LINK}/{EVIDENCE[suite]}"]


SUITES = {
    "build": [
        "lake build",
        "lake build noctium",
        "bash scripts/check-source.sh bounded-witness",
        "bash scripts/check-source.sh readable-disclosure",
        "bash tests/public-check.sh",
        "bash tests/public-plans.sh",
        "python3 -B tests/public-completeness.py",
        "bash scripts/check-source.sh source-target-compatibility",
        "bash tests/cli-help.sh",
        "lake build Noctium.Claim Noctium.Backend.Impact.EvaluatedJson",
        "bash tests/cli.sh",
        "bash tests/uint-cli.sh",
        "python3 -B scripts/compact_tools.py --install",
        "bash scripts/check-native-hosts.sh --portable",
        "bash tests/component-disclosure-cli.sh",
        "python3 -B scripts/check-unrun-lean.py tests/StructuredCells.lean",
        "bash scripts/proofs/compare-emissions.sh",
        "bash scripts/proofs/compare-row-constraints.sh",
        "cargo build --locked --manifest-path runtime/Cargo.toml --bins",
        "cargo check --locked --manifest-path runtime/Cargo.toml --workspace --all-targets"
        " --all-features",
        "bash sdk/typescript/test/journal.sh --without-browser",
    ],
    "random-contracts": ["lake build noctium Noctium:shared", JUDGE, GENERATOR],
    "stop-proof": [
        "bash scripts/proofs/replay-either-key.sh --kernel",
        "bash scripts/proofs/check-either-key-plan.sh --kernel",
        "bash scripts/proofs/replay-either-key-hostile.sh",
    ],
    "call-replays": [
        "bash scripts/proofs/replay-cell-calls.sh --kernel",
        "bash scripts/proofs/replay-effect-calls.sh --kernel",
    ],
    "release-network": network_run(f"{LIVE_RUN} --release", RELEASE_RECORD),
    "stop-network": network_run(LIVE_RUN, STOP_RECORD),
    "bounded-network": network_run(
        "bash scripts/proofs/replay-bounded-localnet.sh",
        BOUNDED_RECORD,
        "node scripts/zkir/bootstrap-native.mjs build/zkir",
        "python3 -B scripts/zkir/published_tool.py build/published",
    ),
    "usual-network": [
        *network_run("python3 -B scripts/proofs/replay-usual-localnet.py", USUAL_RECORD,
                     "python3 -B scripts/compact_tools.py --install"),
        f"python3 -B scripts/proofs/compare-usual-ledger.py {RESULT_LINK}/{USUAL_RECORD}",
    ],
    "client-network": network_run(
        "python3 -B scripts/proofs/replay-usual-localnet.py --client", CLIENT_RECORD,
        "npm ci --prefix sdk/typescript --ignore-scripts --no-audit --no-fund",
        "npm ci --prefix scripts/compact-reference --ignore-scripts --no-audit --no-fund",
    ),
    "host-recovery": [
        PULL_IMAGES,
        FETCH_PARAMETERS,
        "bash scripts/localnet/install-host-tools.sh",
        f"bash scripts/localnet/run-hosts.sh {RESULT_LINK}/{HOST_RECORD}",
    ],
    "core-promises": step_run(
        "core-promises",
        "bash scripts/proofs/install-comparator-sandbox.sh",
        "python3 -B scripts/proofs/check-core-promises.py",
    ),
    "scalar-review": step_run(
        "scalar-review",
        "env NOCTIUM_PIN_REVIEW=build/experiments/pin-review python3 -B scripts/proofs/pin_review.py R6-i0",
        "python3 -B sdk/typescript/test/scalar_review.py",
    ),
    "published-theorems": [
        "lake build noctium",
        "python3 -B scripts/proofs/published-statements.py",
        "python3 -B scripts/proofs/test-published-statements.py",
    ],
    "all-tests": [
        "lake build noctium",
        WHOLE_LIBRARY,
        JUDGE,
        "npm ci --prefix sdk/typescript --ignore-scripts --no-audit --no-fund",
        "sh examples/CheckIn/build.sh",
        "bash scripts/check-node-hosts.sh",
        "bash scripts/check-shell-tests.sh",
        "python3 -B scripts/run-other-tests.py --built",
    ],
    "planted-faults": [f"{FAULTS} --prepare {FAULT_LIBRARY}"],
    "lean-files": ["lake build noctium", WHOLE_LIBRARY],
    "wallet-network": [
        PULL_IMAGES,
        FETCH_PARAMETERS,
        "node scripts/zkir/bootstrap-native.mjs build/zkir",
        "lake build noctium Noctium.Testing",
        "env CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 cargo build --locked"
        " --manifest-path runtime/Cargo.toml --features localnet --bin noctium-bundle"
        " --bin noctium-replay --example native_client",
        "node tests/project-receipts.mjs",
        "node scripts/localnet/check-wallet.mjs",
    ],
}
COMMIT = re.compile(r"[0-9a-f]{40}")
RESULT_FIELDS = {"commit", "suite", "part", "parts", "commands", "minutes", "peakMemoryMiB"}
COMMAND_FIELDS = {"command", "exitCode", "minutes"}
DETAIL_FIELDS = {"workflowCommit", "processors", "largestProcessMiB", "seeds", "counts", "failing"}
PUBLIC = {
    "no trial gave its wires another valid value": "no change tried",
    "no wire of the circuit carries it": "an argument has no wire",
    "no value of the source owns this wire": "a wire belongs to no value",
    "a change was accepted and not judged": "a change was not judged",
    "an entry was never replayed": "an entry was not replayed",
}
COUNTS = (
    "contracts",
    "compiled",
    "entries",
    "entriesSubmitted",
    "entriesAtCircuit",
    "acceptedCalls",
    "refusedCalls",
    "refusedByHost",
    "refusedByCircuit",
    "refusedByLedger",
    "recordingErrors",
)


def fresh_start():
    value = os.environ.get("FIRST_SEED", "")
    if not value:
        return None
    if not re.fullmatch(r"[1-9][0-9]{0,14}", value) or int(value) <= LAST_SEED:
        raise SystemExit("first_seed must be a positive decimal above 3400 with at most 15 digits")
    return int(value)


def machines_of(suite):
    """Return the number of machines that one run of this suite takes at once."""
    if suite == "lean-files":
        return LEAN_PARTS
    if suite == "random-contracts":
        return FRESH_PARTS if fresh_start() else RANDOM_PARTS
    return MACHINES if suite in DIVIDED else 1


def parts_of(suite):
    if suite == "call-replays":
        return len(SUITES[suite])
    return machines_of(suite)


def seed_times():
    """Estimate cumulative seconds by spreading each measured part over its seeds."""
    total = LAST_SEED - FIRST_SEED + 1
    costs = [0.0] * total
    for run in SEED_SECONDS:
        size = total // len(run)
        for index in range(total):
            costs[index] += run[index // size] / size / len(SEED_SECONDS)
    return list(accumulate(costs, initial=0.0))


SEED_TIMES = seed_times()


def seeds_of(part):
    """Return the first seed of a part and the number of its seeds."""
    if start := fresh_start():
        return start + (part - 1) * PART_SIZE, PART_SIZE

    def boundary(edge):
        target = SEED_TIMES[-1] * edge / RANDOM_PARTS
        return min(range(len(SEED_TIMES)), key=lambda index: abs(SEED_TIMES[index] - target))

    start, stop = boundary(part - 1), boundary(part)
    return FIRST_SEED + start, stop - start


def commands_of(suite, part):
    """Return the exact commands of one part."""
    if suite == "planted-faults":
        planted = f"{FAULTS} --lib {FAULT_LIBRARY} --part {part}/{MACHINES}"
        return [*SUITES[suite], f"{planted} --record {RESULT_LINK}/faults.json"]
    if suite == "lean-files":
        checked = f"{LEAN_FILES} --jobs 1 --part {part}/{LEAN_PARTS}"
        return [f"{checked} --record {RESULT_LINK}/lean-files.json"]
    if suite == "call-replays":
        return [SUITES[suite][part - 1]]
    if suite != "random-contracts":
        return SUITES[suite]
    first, count = seeds_of(part)
    size = BATCH if fresh_start() else count
    return [
        f"python3 -B scripts/random-contracts.py --seed {seed} --count {size} --jobs 4 --report {SEED_REPORT}"
        for seed in range(first, first + count, size)
    ]


def git(*arguments):
    return subprocess.run(
        ["git", *arguments], capture_output=True, text=True, check=False
    )


def request_problem(commit, suite):
    """Say why a request is refused. A commit of a fork is on no branch of this repository."""
    if fresh_start() and suite != "random-contracts":
        return "first_seed requires random-contracts"
    if suite not in SUITES:
        return f"unknown suite {suite!r}, choose one of {', '.join(SUITES)}"
    if not COMMIT.fullmatch(commit):
        return "the commit must be a full id of 40 lower-case hexadecimal digits"
    if git("cat-file", "-t", commit).stdout.strip() != "commit":
        return f"{commit} is no commit of this repository"
    branches = git("for-each-ref", "--contains", commit, "refs/remotes/origin")
    if branches.returncode or not branches.stdout.strip():
        return f"{commit} is on no branch of this repository, push it to a branch first"
    return None


def plan(args):
    if problem := request_problem(args.commit, args.suite):
        raise SystemExit(problem)
    parts = parts_of(args.suite)
    print(f"parts={json.dumps(list(range(1, parts + 1)))}")
    print(f"count={parts}")
    print(f"machines={machines_of(args.suite)}")


def used_memory():
    """Return the used memory of a Linux machine in MiB, or None elsewhere."""
    try:
        text = Path("/proc/meminfo").read_text()
    except FileNotFoundError:
        return None
    rows = dict(re.findall(r"(?m)^(\w+):\s+(\d+) kB$", text))
    return (int(rows["MemTotal"]) - int(rows["MemAvailable"])) // 1024


class Peak:
    """The highest used memory of the machine, read once a second."""

    def __init__(self):
        self.value = used_memory()
        self.ended = threading.Event()
        self.reader = threading.Thread(target=self.read, daemon=True)

    def read(self):
        while self.value is not None and not self.ended.wait(1):
            self.value = max(self.value, used_memory())

    def __enter__(self):
        self.reader.start()
        return self

    def __exit__(self, *_):
        self.ended.set()
        self.reader.join()


def environment():
    """Pin Rust, let Linux find the libraries of Lean, and hide the files that steer the job."""
    env = {
        name: value
        for name, value in os.environ.items()
        if not name.startswith(("GITHUB_", "ACTIONS_"))
    }
    toolchain = tomllib.loads(Path("runtime/rust-toolchain.toml").read_text())["toolchain"]
    env["RUSTUP_TOOLCHAIN"] = toolchain["channel"]
    if sys.platform == "linux":
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        old = env.get("LD_LIBRARY_PATH")
        env["LD_LIBRARY_PATH"] = ":".join(filter(None, [f"{prefix}/lib/lean", old]))
    return env


def execute(command, env):
    """Run one command. Return its exit code and the memory of its largest process in MiB.

    The words of a wrong contract could describe an unpublished fault, so the output of the seeds
    stays out of the public log.
    """
    hidden = subprocess.DEVNULL if SEED_REPORT in command else None
    child = subprocess.Popen(shlex.split(command), env=env, stdout=hidden, stderr=hidden)
    _, status, usage = os.wait4(child.pid, 0)
    child.returncode = os.waitstatus_to_exitcode(status)
    unit = 1024**2 if sys.platform == "darwin" else 1024
    return child.returncode, usage.ru_maxrss // unit


def digest(kind):
    return hashlib.sha256(kind.encode()).hexdigest()[:16]


def named(kind):
    """Name a failure in public: its digest, and words only when it is about the test itself."""
    words = next((words for end, words in PUBLIC.items() if kind.endswith(end)), "message withheld")
    return f"{digest(kind)} {words}"


def seed_results(report):
    """Keep the counts and name each failure by its seed, a digest and its public words."""
    counts = {name: report[name] for name in COUNTS}
    counts["refusedByCompiler"] = sum(report["compilerRefusals"].values())
    failing = {}
    for name, kinds in report["failed"].items():
        wrong = sorted(named(kind) for kind in kinds if not kind.startswith("refusal"))
        if wrong:
            failing[name[1:] if re.fullmatch(r"r\d+", name) else digest(name)] = wrong
    return counts, failing


def write(folder, result, details):
    folder.mkdir(parents=True, exist_ok=True)
    for name, value in (("result.json", result), ("details.json", details)):
        text = json.dumps(value, indent=1) + "\n"
        fresh = folder / f"{name}.new"
        fresh.write_text(text)
        fresh.replace(folder / name)


def link_results(folder):
    """Let a command write into the result folder, so a part that is stopped keeps what it wrote."""
    link = Path(RESULT_LINK)
    link.parent.mkdir(parents=True, exist_ok=True)
    if link.is_symlink():
        link.unlink()
    link.symlink_to(folder.resolve(), target_is_directory=True)


def build_digest(archive, commit, run_id):
    """Bind the compressed bytes to this checkout and workflow run."""
    with archive.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256")
    digest.update(f"\n{commit}\n{run_id}".encode())
    return digest.hexdigest()


def pack_build(archive, commit, run_id, suite):
    subprocess.run(["tar", "--zstd", "-cf", archive, *BUILD_PATHS[suite]], check=True)
    return build_digest(archive, commit, run_id)


def prepare_lean(args):
    if git("rev-parse", "HEAD").stdout.strip() != args.commit:
        raise SystemExit("wrong commit for the Lean build")
    env = environment()
    for command in SUITES[args.suite]:
        subprocess.run(shlex.split(command), env=env, check=True)
    archive = Path(os.environ["RUNNER_TEMP"]) / "lean.tar.zst"
    value = pack_build(archive, args.commit, os.environ["GITHUB_RUN_ID"], args.suite)
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        print(f"digest={value}", file=output)


def restore_build(archive, commit, run_id, expected):
    if build_digest(archive, commit, run_id) != expected:
        raise SystemExit("wrong Lean build digest for this commit and run")
    subprocess.run(["tar", "-xf", archive], check=True)


def add_batch(details, report):
    counts, failing = seed_results(report)
    names = report["names"]
    if any(not re.fullmatch(r"r[0-9]{1,16}", name) for name in names):
        raise SystemExit("invalid seed name")
    details["judged"].extend(int(name[1:]) for name in names)
    for name, value in counts.items():
        details["counts"][name] += value
    details["failing"].update(failing)


def run(args):
    """Run the commands of a part in order until one fails, and write after each one."""
    parts = parts_of(args.suite)
    if not 1 <= args.part <= parts:
        raise SystemExit(f"{args.suite} has the parts 1 to {parts}, not {args.part}")
    commands = [
        {"command": command, "exitCode": None, "minutes": None}
        for command in commands_of(args.suite, args.part)
    ]
    seeds = args.suite == "random-contracts"
    result = {
        "commit": git("rev-parse", "HEAD").stdout.strip(),
        "suite": args.suite,
        "part": args.part,
        "parts": parts,
        "commands": commands,
        "minutes": 0.0,
        "peakMemoryMiB": None,
    }
    details = {
        "workflowCommit": os.environ.get("GITHUB_SHA"),
        "processors": os.cpu_count(),
        "largestProcessMiB": 0,
        "seeds": list(seeds_of(args.part)) if seeds else None,
        "counts": None,
        "failing": None,
    }
    fresh = seeds and fresh_start()
    if fresh:
        details.update(judged=[], counts=dict.fromkeys([*COUNTS, "refusedByCompiler"], 0), failing={})
    write(args.out, result, details)
    link_results(args.out)
    Path(SEED_REPORT).unlink(missing_ok=True)
    env, started = environment(), time.monotonic()
    if args.suite in BUILD_PATHS:
        archive = Path(os.environ["RUNNER_TEMP"]) / "lean-build/lean.tar.zst"
        restore_build(archive, result["commit"], os.environ["GITHUB_RUN_ID"], os.environ["LEAN_BUILD_DIGEST"])
        env["NOCTIUM_LEAN_PREBUILT"] = "1"
    with Peak() as peak:
        for row in commands:
            if fresh:
                Path(SEED_REPORT).unlink(missing_ok=True)
            print(f"== {row['command']}", flush=True)
            begun = time.monotonic()
            row["exitCode"], largest = execute(row["command"], env)
            row["minutes"] = round((time.monotonic() - begun) / 60, 2)
            details["largestProcessMiB"] = max(details["largestProcessMiB"], largest)
            result["minutes"] = round((time.monotonic() - started) / 60, 2)
            result["peakMemoryMiB"] = peak.value
            if seeds and Path(SEED_REPORT).exists():
                report = json.loads(Path(SEED_REPORT).read_text())
                if fresh:
                    add_batch(details, report)
                else:
                    details["counts"], details["failing"] = seed_results(report)
            write(args.out, result, details)
            print(f"== exit {row['exitCode']} after {row['minutes']} minutes", flush=True)
            if row["exitCode"] and not fresh:
                break
    if fresh:
        problems = fresh_problems(details, args.part)
        for problem in problems:
            print(problem)
        return int(bool(problems or count_problems(details) or any(row["exitCode"] for row in commands)))
    print(json.dumps(result | details, indent=1))
    return int(any(row["exitCode"] != 0 for row in commands))


def same(value, expected):
    """Compare as JSON, where true is no 1 and 1.0 is no 1."""
    return json.dumps(value) == json.dumps(expected)


def seed_problems(details):
    """Every seed from the first to the last must stand in exactly one part."""
    held = [seed for first, count in details for seed in range(first, first + count)]
    wanted = set(range(FIRST_SEED, LAST_SEED + 1))
    missing, foreign = sorted(wanted - set(held)), sorted(set(held) - wanted)
    twice = sorted({seed for seed in held if held.count(seed) > 1}) if (
        len(held) != len(set(held))) else []
    return [
        f"{len(seeds)} seeds {what}, the first is {seeds[0]}"
        for what, seeds in (("did not pass", missing), ("ran twice", twice), ("are foreign", foreign))
        if seeds
    ]


def count_problems(details):
    """A part with seeds must count each of them and name no failure."""
    counts, count = details["counts"], details["seeds"][1]
    if not isinstance(counts, dict) or set(counts) != {*COUNTS, "refusedByCompiler"}:
        return ["it has no counts of its seeds"]
    if any(type(value) is not int or value < 0 for value in counts.values()):
        return ["a count is no whole number from zero"]
    found = []
    if counts["contracts"] != count:
        found.append(f"it judged {counts['contracts']} of {count} seeds")
    if counts["compiled"] + counts["refusedByCompiler"] != count:
        found.append("a seed has no verdict")
    if counts["recordingErrors"]:
        found.append("Lean could not record a call")
    if counts["entriesSubmitted"] != counts["entries"]:
        found.append("an entry was never replayed")
    if not isinstance(details["failing"], dict):
        return [*found, "it does not say which seeds failed"]
    if details["failing"] and fresh_start():
        return found + [f"seed {seed}: {', '.join(messages)}"
                        for seed, messages in details["failing"].items()]
    if details["failing"]:
        kinds = sorted({str(kind) for kinds in details["failing"].values() for kind in kinds})
        found.append(f"seeds failed: {', '.join(details['failing'])} ({'; '.join(kinds)})")
    return found


def ranges(numbers):
    spans = []
    for number in sorted(numbers):
        if spans and spans[-1][1] + 1 == number:
            spans[-1][1] = number
        else:
            spans.append([number, number])
    return ", ".join(str(a) if a == b else f"{a}-{b}" for a, b in spans)


def judged_seeds(details):
    judged = details.get("judged")
    return judged if isinstance(judged, list) and all(type(n) is int for n in judged) else []


def fresh_problems(details, part):
    first, count = seeds_of(part)
    expected = set(range(first, first + count))
    judged = judged_seeds(details)
    found = []
    if len(set(judged)) != len(judged):
        found.append("duplicate seed")
    if set(judged) - expected:
        found.append("seed outside this part")
    if missing := expected - set(judged):
        found.append(f"unjudged: {ranges(missing)}")
    return found


def part_problems(result, details, commit, suite, part):
    """Say why one part did not pass."""
    fresh = suite == "random-contracts" and fresh_start()
    fields = DETAIL_FIELDS | {"judged"} if fresh else DETAIL_FIELDS
    if set(result) != RESULT_FIELDS or set(details) != fields:
        return ["its files have other fields"]
    expected = {"commit": commit, "suite": suite, "part": part, "parts": parts_of(suite)}
    found = [
        f"{name} is {result[name]!r}, not {value!r}"
        for name, value in expected.items()
        if not same(result[name], value)
    ]
    rows = result["commands"]
    if not isinstance(rows, list) or any(
        not isinstance(row, dict) or set(row) != COMMAND_FIELDS for row in rows
    ):
        return [*found, "its commands have other fields"]
    if [row["command"] for row in rows] != commands_of(suite, part):
        found.append("it ran other commands")
    for row in rows:
        if row["exitCode"] is None:
            found.append(f"not run or not finished: {row['command']}")
        elif type(row["exitCode"]) is not int or row["exitCode"]:
            found.append(f"exit code {row['exitCode']}: {row['command']}")
    if suite != "random-contracts":
        return found if details["seeds"] is None else [*found, "it names seeds"]
    if not same(details["seeds"], seeds_of(part)):
        return [*found, f"it names the seeds {details['seeds']}"]
    if fresh:
        found += fresh_problems(details, part)
    return found + count_problems(details)


def artifact(suite, part):
    return f"long-checks-{suite}-{part}-of-{parts_of(suite)}"


def read_part(folder):
    """Return both files of a part, or None when one is missing or no JSON object."""
    try:
        files = [json.loads((folder / name).read_text()) for name in RESULT_FILES]
    except (FileNotFoundError, ValueError):
        return None
    return files if all(isinstance(value, dict) for value in files) else None


def folders(suite, results):
    """Name the folder of each part and every entry that belongs to none.

    The download action gives a single artifact no folder of its own.
    """
    parts = range(1, parts_of(suite) + 1)
    single = len(parts) == 1
    places = {part: results if single else results / artifact(suite, part) for part in parts}
    known = {folder / name for folder in places.values() for name in files_of(suite)}
    known |= set(places.values())
    found = {path for folder in {results, *places.values()} if folder.is_dir()
             for path in folder.iterdir()}
    return places, sorted(str(path.relative_to(results)) for path in found - known)


def evidence_problems(folder, suite, commit):
    """Refuse a missing, empty or foreign evidence file. The step `records` reads what it says."""
    name = EVIDENCE.get(suite)
    if name is None:
        return []
    if not (folder / name).is_file():
        return [f"no {name}"]
    try:
        evidence = json.loads((folder / name).read_text())
    except ValueError:
        return [f"{name} is no JSON"]
    if not isinstance(evidence, dict) or not evidence:
        return [f"{name} is empty"]
    if suite in NAMES_COMMIT and evidence.get("commit") != commit:
        return [f"{name} is the record of another commit"]
    return []


def files_of(suite):
    """Name every file that a part of this suite uploads."""
    return [*RESULT_FILES, *filter(None, [EVIDENCE.get(suite)])]


def joined(commit, suite, results, outcome):
    """Return the results of all parts and what is wrong with them."""
    problems = [] if outcome == "success" else [f"the parts ended with {outcome!r}"]
    places, unknown = folders(suite, results)
    problems += [f"unknown result {name}" for name in unknown]
    rows, seeds = [], []
    for part, folder in places.items():
        files = read_part(folder)
        if files is None:
            problems.append(f"part {part}: no result")
            continue
        wrong = part_problems(*files, commit, suite, part)
        wrong += evidence_problems(folder, suite, commit)
        problems += [f"part {part}: {reason}" for reason in wrong]
        rows.append((part, *files, wrong))
        if not wrong and suite == "random-contracts":
            seeds.append(files[1]["seeds"])
    if suite == "random-contracts" and (start := fresh_start()):
        seen, overlaps = set(), set()
        for _, _, details, _ in rows:
            part_seeds = set(judged_seeds(details))
            overlaps.update(seen & part_seeds)
            seen.update(part_seeds)
        if overlaps:
            problems.append(f"seeds in multiple parts: {ranges(overlaps)}")
        if missing := set(range(start, start + FRESH_PARTS * PART_SIZE)) - seen:
            problems.append(f"unjudged: {ranges(missing)}")
    elif suite == "random-contracts":
        problems += seed_problems(seeds)
    return rows, problems


def join(args):
    if args.suite not in SUITES or not COMMIT.fullmatch(args.commit):
        raise SystemExit("no plan was accepted, so nothing ran")
    rows, problems = joined(args.commit, args.suite, args.results, args.outcome)
    print(f"## {args.suite} at {args.commit}\n")
    print("| Part | Result | Minutes | Peak MiB | Largest process MiB |")
    print("| --- | --- | --- | --- | --- |")
    for part, result, details, wrong in rows:
        cells = [result.get("minutes"), result.get("peakMemoryMiB"), details.get("largestProcessMiB")]
        print(f"| {part} | {'failed' if wrong else 'passed'} | {' | '.join(map(str, cells))} |")
    if args.suite == "random-contracts" and (start := fresh_start()):
        end = start + FRESH_PARTS * PART_SIZE
        judged = {n for _, _, details, _ in rows for n in judged_seeds(details) if start <= n < end}
        print(f"\n{len(judged)} judged, next first seed: {end}")
    if args.suite == "random-contracts" and not problems:
        counts = [details["counts"] for _, _, details, _ in rows]
        print("\n" + "\n".join(f"- {name}: {sum(c[name] for c in counts)}" for name in counts[0]))
    print()
    for problem in problems:
        print(f"- FAIL {problem}")
    parts = parts_of(args.suite)
    print("NOT PASSED" if problems else f"PASS: {parts} of {parts} parts of {args.suite}")
    return int(bool(problems))


def join_records(args):
    """Give the records of all parts to the joiner of the tested commit. It names what is missing."""
    file, program = EVIDENCE[args.suite], RECORDS[args.suite]
    parts = parts_of(args.suite)
    if parts == 1:
        command = [*shlex.split(program), str(args.results.resolve() / file)]
        return subprocess.run([sys.executable, *command[1:]], check=False).returncode
    with TemporaryDirectory() as name:
        for part in range(1, parts + 1):
            record = args.results / artifact(args.suite, part) / file
            if record.is_file():
                (Path(name) / f"{part}.json").write_bytes(record.read_bytes())
        command = [*shlex.split(program), "--join", str(parts), name]
        return subprocess.run([sys.executable, *command[1:]], check=False).returncode


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    actions = parser.add_subparsers(required=True)
    planned = actions.add_parser("plan")
    planned.add_argument("commit")
    planned.add_argument("suite")
    planned.set_defaults(action=plan)
    prepare = actions.add_parser("prepare-lean")
    prepare.add_argument("commit")
    prepare.add_argument("suite", choices=BUILD_PATHS)
    prepare.set_defaults(action=prepare_lean)
    ran = actions.add_parser("run")
    ran.add_argument("suite", choices=SUITES)
    ran.add_argument("part", type=int)
    ran.add_argument("out", type=Path)
    ran.set_defaults(action=run)
    together = actions.add_parser("join")
    together.add_argument("commit")
    together.add_argument("suite")
    together.add_argument("results", type=Path)
    together.add_argument("outcome")
    together.set_defaults(action=join)
    records = actions.add_parser("records")
    records.add_argument("suite", choices=RECORDS)
    records.add_argument("results", type=Path)
    records.set_defaults(action=join_records)
    args = parser.parse_args()
    return args.action(args)


if __name__ == "__main__":
    sys.exit(main())
