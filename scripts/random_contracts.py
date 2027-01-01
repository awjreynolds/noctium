"""Make random contracts in Lean and let the pinned Midnight code judge their calls."""

import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory, mkdtemp

import random_faults

ROOT = Path(__file__).resolve().parents[1]
WORK = Path("build/experiments/random-contracts")
FOLDER = Path("tests/RandomContracts")
JUDGE = Path("runtime/target/debug/noctium-replay")
LIBRARY = Path(".lake/build/lib/libnoctium_Noctium.dylib")
LAYERS = (
    ("Choices", "Leaves", "Tree", "Meaning", "Inventory"),
    ("Edges", "World"),
    ("Typed", "State", "Values"),
    ("Named",),
    ("Expression",),
    ("Statement",),
    ("Contract",),
    ("Calls",),
    ("Text",),
    ("Run", "TextCases"),
)
INSTRUCTIONS = [
    "encode",
    "assert",
    "cond_select",
    "constrain_bits",
    "constrain_eq",
    "constrain_to_boolean",
    "copy",
    "impact",
    "ec_mul",
    "ec_mul_generator",
    "hash_to_curve",
    "into_coordinates",
    "from_coordinates",
    "into_bytes32",
    "from_bytes32",
    "reverse_bytes",
    "bytes32_into_low_high",
    "bytes32_from_low_high",
    "div_mod_power_of_two",
    "reconstitute_field",
    "transient_hash",
    "persistent_hash",
    "keccak256",
    "test_eq",
    "add",
    "mul",
    "neg",
    "inv",
    "not",
    "less_than",
    "jubjub_scalar_from_native",
    "public_input",
    "private_input",
    "output",
    "slice",
    "nth",
    "concat",
    "load_constant",
    "sha512",
    "and",
    "or",
    "xor",
    "to_bytes",
    "from_bytes",
    "reverse",
    "bytes_into_natives",
    "bytes_from_natives",
    "prepare_verification",
    "inner_proof",
    "accumulate",
    "verify_accumulator",
]


OWN_FILES = re.compile(
    r"witness binding does not match|: (witness step \d+: )?\[(Witness|Wallet)\w+\]"
)
INTERNAL = ("native producer invariant", "Application type mismatch", "sorry", "Invalid match")
COMPILER_NAME = re.compile(r"(?<![\w$%])(?:[$%][A-Za-z]|__\w|_noctium_|noctium_[a-z_]+_\d)")
ORDINARY = (
    "native producer resource limit exceeded",
    "constant violates native range/equality constraint",
    "inv cannot invert an operand known to be zero",
    "asserted less_than has an impossible zero bound",
)
UNJUDGED = "accepted by the circuit, NOT JUDGED"
LEAN_MEGABYTES = 3000


class Broken(RuntimeError):
    """The harness gave no answer."""


def library():
    found = LIBRARY if LIBRARY.exists() else LIBRARY.with_suffix(".so")
    if not found.exists():
        raise Broken("build the compiler with `lake build` first: the shared Noctium library is missing")
    return found


def environment():
    search = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        check=True,
        capture_output=True,
        text=True,
        cwd=ROOT,
    ).stdout.strip()
    oleans = (ROOT / WORK / "oleans").as_posix()
    return dict(os.environ, LEAN_PATH=f"{oleans}{os.pathsep}{search}")


def stamp():
    digest = hashlib.sha256(library().read_bytes())
    for layer in LAYERS:
        for name in layer:
            digest.update((FOLDER / f"{name}.lean").read_bytes())
    return digest.hexdigest()


def compile_module(name, env):
    """Compile one module of the generator and return what went wrong."""
    source = FOLDER / f"{name}.lean"
    target = WORK / "oleans" / source.with_suffix(".olean")
    command = [
        "lean",
        "-D",
        "warningAsError=true",
        f"--load-dynlib={library()}",
        "-o",
        target,
        source,
    ]
    run = subprocess.run(command, capture_output=True, text=True, env=env, check=False)
    if run.returncode == 0:
        return None
    return f"{source} does not compile, exit code {run.returncode}\n{run.stdout}{run.stderr}"


def build():
    """Compile the generator again when its text or the compiler changed."""
    mark = WORK / "stamp"
    current = stamp()
    env = environment()
    if mark.exists() and mark.read_text() == current:
        return env
    oleans = WORK / "oleans"
    shutil.rmtree(oleans, ignore_errors=True)
    (oleans / FOLDER).mkdir(parents=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        for layer in LAYERS:
            for problem in pool.map(lambda name: compile_module(name, env), layer):
                if problem:
                    raise Broken(problem)
    mark.write_text(current)
    return env


def megabytes(pid):
    """Return the memory that a process holds, or zero when it has ended."""
    run = subprocess.run(
        ["ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True, check=False
    )
    return int(run.stdout.strip() or 0) // 1024


def command(env, module, text):
    """Run one Lean process, stopped when it holds more than LEAN_MEGABYTES."""
    arguments = ["lean", f"--load-dynlib={library()}", "-D", "Elab.async=false", "--stdin"]
    source = f"import tests.RandomContracts.{module}\n{text}\n"
    pipe = subprocess.PIPE
    stopped = ""
    with subprocess.Popen(
        arguments, stdin=pipe, stdout=pipe, stderr=pipe, text=True, env=env
    ) as process:
        while True:
            try:
                output, errors = process.communicate(source, timeout=0.5)
                break
            except subprocess.TimeoutExpired:
                source = None
                if not stopped and megabytes(process.pid) > LEAN_MEGABYTES:
                    stopped = f"Lean used more than {LEAN_MEGABYTES} MB of memory"
                    process.kill()
    return subprocess.CompletedProcess(arguments, process.returncode, output, errors), stopped


def inventory(env):
    """Name every grammar form of the contract language."""
    run, stopped = command(env, "Inventory", "open scoped Noctium\n#random_inventory")
    if run.returncode:
        raise Broken(f"no inventory of forms\n{stopped}{run.stdout}{run.stderr}")
    return json.loads(run.stdout.split("inventory ", 1)[1].splitlines()[0])


def finished(answers):
    """Return the whole lines of a result file, without a last line that was cut off."""
    lines = answers.read_bytes().split(b"\n")[:-1] if answers.exists() else []
    answers.unlink(missing_ok=True)
    return [json.loads(line) for line in lines]


def compile_jobs(env, jobs, directory):
    """Run the jobs in one Lean process. A job that gives no result there runs once more alone."""
    directory.mkdir(parents=True)
    results = []
    alone = False
    while len(results) < len(jobs):
        rest = jobs[len(results) :]
        if alone:
            rest = rest[:1]
            shutil.rmtree(directory / rest[0]["name"], ignore_errors=True)
        listing = directory / "jobs.json"
        listing.write_text(json.dumps(rest))
        run, stopped = command(
            env,
            "Run",
            f"#random_contracts {json.dumps(listing.as_posix())} "
            f"{json.dumps(directory.as_posix())}",
        )
        done = finished(directory / "results.jsonl")
        results += done
        reason = stopped or f"Lean ended with exit code {run.returncode}"
        if len(done) == len(rest) and run.returncode == 0:
            alone = False
        elif len(done) == len(rest) or not (done or alone or run.returncode not in (0, 1)):
            raise Broken(f"{reason}\n{run.stdout}{run.stderr}")
        elif len(rest) == 1:
            results.append({"name": rest[0]["name"], "stage": "crash", "messages": [reason]})
            alone = False
        else:
            alone = True
    return results


def kind_of(message):
    """Leave out numbers and names, so that two failures of one kind compare equal."""
    first = next((line for line in message.splitlines() if line.strip()), "no message")
    first = re.sub(r"Subject\.e\d+", "ENTRY", re.sub(r"^Subject\.lean:\d+:\d+: ", "", first))
    return re.sub(r"\d+", "#", first)[:160]


def judge(result, directory):
    """Ask noctium-replay about the calls of one compiled contract.

    Complaints about the text, disagreements of the replay and a stopped judge stay apart.
    """
    artifacts = directory / "artifacts"
    result["instructions"], result["operations"] = products(artifacts)
    accepted = json.loads((directory / "accepted.json").read_text())
    refused = json.loads((directory / "refused.json").read_text())
    result["replay"], result["stopped"] = [], []
    result["changes"], result["direct"] = {}, {"circuit": 0, "host": 0, "ledger": 0}
    result["replayed"], result["atCircuit"] = Counter(), Counter()
    if accepted:
        answer = replay(artifacts, accepted)
        result["changes"] = answer["changes"]
        result["replay"] += answer["complaints"]
        result["stopped"] += answer["stopped"]
        result["replayed"].update(call["operation"] for call in accepted)
        result["atCircuit"].update(call["operation"] for call in accepted)
    for call in refused:
        answer = replay(artifacts, [call])
        found = answer["complaints"]
        result["stopped"] += answer["stopped"]
        result["replayed"][call["operation"]] += 1
        if not found and not answer["stopped"]:
            if answer["ledger"] != int("ledgerRefusal" in call):
                raise Broken("noctium-replay ledger count differs from the recorded refusal")
            if answer["host"]:
                result["direct"]["host"] += 1
                continue
            if answer["ledger"]:
                result["direct"]["ledger"] += 1
                continue
            result["direct"]["circuit"] += 1
        result["atCircuit"][call["operation"]] += not answer["stopped"]
        result["replay"] += found
    return result


def found_after(fault, results, workers=4):
    """Plant one fault in kept contracts, in order, until a replay disagrees.

    Return the number of contracts tried, of those that the fault changed, and the complaint.
    A stopped judge is no finding. Neither is a complaint of the private state check, because
    that check compares files. A fault in the private steps must show in a refused call.
    """

    def attempt(result):
        folder = Path(result["folder"])
        with TemporaryDirectory(dir=WORK) as scratch:
            copy = Path(scratch) / "planted"
            shutil.copytree(folder, copy)
            if not random_faults.plant(fault, copy / "artifacts"):
                return False, None
            if fault in random_faults.PRIVATE or fault in random_faults.CAUSE:
                (copy / "accepted.json").write_text("[]")
            found = judge({"stage": "judge"}, copy)
        real = [line for line in found["replay"] if not OWN_FILES.search(line)]
        if fault in random_faults.PRIVATE:
            real = [line for line in found["replay"] if random_faults.PRIVATE[fault][1] in line]
        if fault in random_faults.CAUSE:
            real = [line for line in found["replay"] if random_faults.shows_cause(fault, line)]
        if fault in random_faults.EVENTS:
            real = [line for line in real if "[WrongEvents]" in line]
        if fault in random_faults.LEDGER:
            real = [line for line in real if "ledger did not refuse at the recorded source operation" in line]
        return True, real[0] if real else None

    changed = 0
    kept = [(index, result) for index, result in enumerate(results, 1) if "folder" in result]
    for start in range(0, len(kept), workers):
        block = kept[start : start + workers]
        with ThreadPoolExecutor(max_workers=workers) as pool:
            answers = list(pool.map(attempt, [result for _, result in block]))
        for (index, _), (touched, complaint) in zip(block, answers, strict=True):
            changed += touched
            if complaint:
                return index, changed, complaint
    return None, changed, None


def replay(artifacts, calls):
    """Return the complaints of noctium-replay, its changed values and how it stopped."""
    run = subprocess.run(
        [JUDGE, "replay", artifacts, "--summary"],
        input=json.dumps(calls).encode(),
        capture_output=True,
        check=False,
    )
    text = run.stdout.decode()
    if run.returncode == 0:
        return {"complaints": [], "stopped": [], **read_summary(run.stderr)}
    if run.returncode != 1:
        reason = f"noctium-replay ended with exit code {run.returncode}"
        return {"complaints": [], "stopped": [reason], "changes": {}}
    faults = [line.strip() for line in text.splitlines() if line.strip().startswith("FAIL")]
    lines = faults or text.strip().splitlines()[:1]
    stopped = [] if lines else ["noctium-replay gave no reason"]
    return {"complaints": lines, "stopped": stopped, "changes": {}}


def read_summary(summary):
    """Read direct refusal counts and count each different change once."""
    try:
        report = json.loads(summary)
        tallies = report["changedValues"]
    except (ValueError, KeyError, TypeError) as error:
        raise Broken("noctium-replay summary lacks changedValues") from error
    if not isinstance(tallies, dict):
        raise Broken("noctium-replay changedValues must be an object")
    host, ledger = report.get("refusedByHost"), report.get("refusedByLedger")
    if any(type(count) is not int or count < 0 for count in (host, ledger)):
        raise Broken("noctium-replay summary lacks direct refusal counts")
    found = Counter()
    for tally in tallies.values():
        outcomes = tally["outcomes"]
        if tally["tried"] != tally["refused"] + sum(outcomes.values()):
            raise Broken(f"noctium-replay counts {tally['tried']} changes but not their outcomes")
        found.update({"tried": tally["tried"], "refused by the circuit": tally["refused"]})
        found.update(outcomes)
        found.update({f"not tried: {reason}": count for reason, count in tally["untried"].items()})
    return {"host": host, "ledger": ledger, "changes": dict(found)}


def products(artifacts):
    instructions, operations = Counter(), Counter()
    for path in artifacts.glob("*.zkir"):
        instructions.update(row["op"] for row in json.loads(path.read_text())["instructions"])
    for path in artifacts.glob("*.impact.json"):
        for step in json.loads(path.read_text())["operations"]:
            while step["op"] == "guarded":
                step = step["operation"]
            operations[step["op"]] += 1
    return dict(instructions), dict(operations)


def run_jobs(env, jobs, workers=4, size=25, keep=(), fault=None):
    """Compile and judge the jobs in order, with a planted fault when one is named.

    Folders of verdicts outside keep are removed.
    """
    WORK.mkdir(parents=True, exist_ok=True)
    scratch = Path(mkdtemp(prefix="run-", dir=WORK))

    def part(start):
        directory = scratch / str(start)
        results = compile_jobs(env, jobs[start : start + size], directory)
        for result in results:
            place = directory / result["name"]
            if result["stage"] == "judge":
                if fault:
                    random_faults.plant(fault, place / "artifacts")
                judge(result, place)
            if standing(result) not in keep:
                shutil.rmtree(place, ignore_errors=True)
            else:
                result["folder"] = place.as_posix()
        return results

    try:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            parts = pool.map(part, range(0, len(jobs), size))
            return [result for results in parts for result in results]
    finally:
        if not keep:
            shutil.rmtree(scratch, ignore_errors=True)


def clear(results):
    """Remove the folders of kept contracts."""
    for run in {Path(result["folder"]).parents[1] for result in results if "folder" in result}:
        shutil.rmtree(run)


def failures(result):
    """Return every kind of failure of one contract, the gravest first.

    A valid contract that the compiler refuses is a failure too. Its kind starts with
    "own check" when the message is internal, and with "refusal" otherwise.
    """
    stage = result["stage"]
    messages = result.get("messages", [])
    if stage in ("harness", "crash"):
        return [f"{stage}: {kind_of(messages[0])}"]
    if stage in ("frontend", "backend"):
        internal = any(mark in messages[0] for mark in INTERNAL) or COMPILER_NAME.search(messages[0])
        label = "own check" if internal and not messages[0].endswith(ORDINARY) else "refusal"
        return [f"{label}: {kind_of(messages[0])}"]
    found = [f"stopped: {kind_of(line)}" for line in result["stopped"]]
    found += [f"replay: {kind_of(line)}" for line in result["replay"]]
    if result["changes"].get(UNJUDGED):
        found.append("replay: a change was accepted and not judged")
    for entry in result["entries"]:
        found += [f"recording: {kind_of(line)}" for line in entry["recording"]]
        if not result["replayed"].get(entry["name"]):
            found.append("no replay: an entry was never replayed")
    found += [kind_of(line) for line in result["text"]]
    return list(dict.fromkeys(found))


def failure(result):
    """Return the gravest kind of failure, or None. An ordinary refusal is none."""
    return next((kind for kind in failures(result) if not kind.startswith("refusal")), None)


def standing(result):
    """Say which folder this is: only a passed contract surely has compiled files."""
    if failure(result):
        return "failed"
    return "passed" if result["stage"] == "judge" else "refused"


def shorter(choices, width):
    """Return simpler lists: a range removed, a range zeroed, one number lowered."""
    found = []
    for start in range(0, len(choices), width):
        found.append(choices[:start] + choices[start + width :])
        if any(choices[start : start + width]):
            found.append(
                choices[:start]
                + [0] * len(choices[start : start + width])
                + choices[start + width :]
            )
        if width == 1 and choices[start] > 1:
            found.append(choices[:start] + [choices[start] // 2] + choices[start + 1 :])
            found.append(choices[:start] + [choices[start] - 1] + choices[start + 1 :])
    return found


def shrink(env, result, workers=4, seconds=60, fault=None):
    """Return the shortest choices found in this time that still fail in the same way."""
    wanted = failure(result)
    best = list(result["choices"])
    width = max(len(best) // 2, 1)
    seen = set()
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        candidates = [one for one in shorter(best, width) if tuple(one) not in seen][: 8 * workers]
        seen.update(map(tuple, candidates))
        if not candidates:
            if width == 1:
                break
            width //= 2
            continue
        jobs = [
            {"name": f"s{index}", "choices": one, "seed": result.get("seed", 0)}
            for index, one in enumerate(candidates)
        ]
        answers = run_jobs(env, jobs, workers, size=max(len(jobs) // workers, 1), fault=fault)
        good = [answer["choices"] for answer in answers if wanted in failures(answer)]
        if good:
            best = min(good, key=lambda one: (len(one), one))
    return best
