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
    ("Typed", "Edges", "World"),
    ("Expression", "State", "Values"),
    ("Statement",),
    ("Contract",),
    ("Calls",),
    ("Text",),
    ("Run",),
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


HOST_REFUSAL = re.compile(r"^call 1 \S+: (inputs|preparation|private state)")


OWN_FILES = re.compile(r": private state$")
INTERNAL = ("native producer invariant", "Application type mismatch", "sorry", "Invalid match")
EXPECTED = (
    "native producer resource limit exceeded",
    "constant violates native range/equality constraint",
    "inv cannot invert an operand known to be zero",
    "asserted less_than has an impossible zero bound",
)


class Broken(RuntimeError):
    """The harness gave no answer."""


def library():
    found = LIBRARY if LIBRARY.exists() else LIBRARY.with_suffix(".so")
    if not found.exists():
        raise Broken("run lake build first: the shared Noctium library is missing")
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


def command(env, module, text):
    source = f"import tests.RandomContracts.{module}\n{text}\n"
    return subprocess.run(
        ["lean", f"--load-dynlib={library()}", "-D", "Elab.async=false", "--stdin"],
        input=source,
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )


def inventory(env):
    """Name every grammar form of the contract language."""
    run = command(env, "Inventory", "open scoped Noctium\n#random_inventory")
    if run.returncode:
        raise Broken(f"no inventory of forms\n{run.stdout}{run.stderr}")
    return json.loads(run.stdout.split("inventory ", 1)[1].splitlines()[0])


def compile_jobs(env, jobs, directory):
    """Run one Lean process. A crash belongs to the first job without a result."""
    directory.mkdir(parents=True)
    results = []
    while len(results) < len(jobs):
        rest = jobs[len(results) :]
        listing = directory / "jobs.json"
        listing.write_text(json.dumps(rest))
        run = command(
            env,
            "Run",
            f"#random_contracts {json.dumps(listing.as_posix())} "
            f"{json.dumps(directory.as_posix())}",
        )
        answers = directory / "results.jsonl"
        lines = answers.read_text().splitlines() if answers.exists() else []
        answers.unlink(missing_ok=True)
        results += [json.loads(line) for line in lines]
        if len(lines) == len(rest) and run.returncode == 0:
            continue
        if len(lines) == len(rest) or not (lines or run.returncode not in (0, 1)):
            raise Broken(f"Lean ended with exit code {run.returncode}\n{run.stdout}{run.stderr}")
        results.append(
            {
                "name": rest[len(lines)]["name"],
                "stage": "crash",
                "messages": [f"Lean ended with exit code {run.returncode}"],
            }
        )
    return results


def kind_of(message):
    """Leave out numbers and names, so that two failures of one kind compare equal."""
    first = next((line for line in message.splitlines() if line.strip()), "no message")
    first = re.sub(r"Subject\.e\d+", "ENTRY", re.sub(r"^Subject\.lean:\d+:\d+: ", "", first))
    return re.sub(r"\d+", "#", first)[:160]


def judge(result, directory):
    """Ask noctium-replay about the calls of one compiled contract."""
    artifacts = directory / "artifacts"
    result["instructions"], result["operations"] = products(artifacts)
    accepted = json.loads((directory / "accepted.json").read_text())
    refused = json.loads((directory / "refused.json").read_text())
    lines, result["changes"] = replay(artifacts, accepted) if accepted else ([], {})
    lines = result.get("text", []) + lines
    result["direct"] = {"circuit": 0, "host": 0}
    for call in refused:
        found, _ = replay(artifacts, [call])
        host = bool(found) and HOST_REFUSAL.search(found[0]) is not None
        result["direct"]["host" if host else "circuit"] += 1
        lines += [] if host else found
    result["verdict"] = "differ" if lines else "agree" if accepted else "no accepted call"
    if lines:
        result["messages"] = lines
        result["kind"] = kind_of(lines[0])
    return result


def found_after(fault, results, workers=4):
    """Plant one fault in kept contracts, in order, until the judge complains.

    Return the number of contracts tried, of those that the fault changed, and the complaint.
    A complaint of the private state check is no finding, because that check compares files.
    """

    def attempt(result):
        folder = Path(result["folder"])
        with TemporaryDirectory(dir=WORK) as scratch:
            copy = Path(scratch) / "planted"
            shutil.copytree(folder, copy)
            if not random_faults.plant(fault, copy / "artifacts"):
                return False, None
            found = judge({"stage": "judge", "text": []}, copy)
        real = found["verdict"] == "differ" and not OWN_FILES.search(found["messages"][0])
        return True, found["messages"][0] if real else None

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
    """Return the complaints of noctium-replay and its counts of changed values."""
    run = subprocess.run(
        [JUDGE, "replay", artifacts, "--summary"],
        input=json.dumps(calls).encode(),
        capture_output=True,
        check=False,
    )
    text = run.stdout.decode()
    if run.returncode == 0:
        return [], changes(text)
    if run.returncode != 1:
        return [f"noctium-replay ended with exit code {run.returncode}"], {}
    faults = [line.strip() for line in text.splitlines() if line.strip().startswith("FAIL")]
    lines = faults or text.strip().splitlines()[:1] or ["exit code 1 without a reason"]
    return lines, changes(text)


def changes(text):
    found = Counter()
    for tried, refused in re.findall(r"(\d+) different changes to .*?, (\d+) refused", text):
        found["tried"] += int(tried)
        found["refused"] += int(refused)
    for reason, values in re.findall(r"^    (?!FAIL)([^:\n]+): (.*)$", text, re.MULTILINE):
        found[reason] += sum(map(int, re.findall(r"\((\d+)", values)))
    return dict(found)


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
            if result.get("verdict", result["stage"]) not in keep:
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


def failure(result):
    """Return the kind of a failure, or None for a contract without one.

    A valid contract that the compiler's own check of its output refuses is a failure too.
    """
    stage = result["stage"]
    message = result.get("messages", [""])[0]
    if stage in ("harness", "crash"):
        return f"{stage}: {kind_of(message)}"
    if stage in ("frontend", "backend"):
        internal = any(mark in message for mark in INTERNAL) and not message.endswith(EXPECTED)
        return f"own check: {kind_of(message)}" if internal else None
    return f"judge: {result['kind']}" if result.get("verdict") == "differ" else None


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
        good = [answer["choices"] for answer in answers if failure(answer) == wanted]
        if good:
            best = min(good, key=lambda one: (len(one), one))
    return best
