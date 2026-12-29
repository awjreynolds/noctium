#!/usr/bin/env python3
"""Compile random contracts and let the pinned Midnight code judge their calls.

Run after lake build and after
cargo build --locked --manifest-path runtime/Cargo.toml --bin noctium-replay

python3 scripts/random-contracts.py
python3 scripts/random-contracts.py --seed 1 --count 2000 --report build/random.json
python3 scripts/random-contracts.py --seed 1 --count 400 --first
python3 scripts/random-contracts.py --seed 1 --count 400 --faults
python3 scripts/random-contracts.py --seed 17 --count 1 --shrink build/short

Without --count this is the short run: the seeds and the kept contracts of tests/random-contracts,
then each planted fault of random_faults.py, which must be found.
"""

import argparse
import json
import os
import sys
from collections import Counter
from pathlib import Path

import random_contracts as random
import random_faults

KEPT = Path("tests/random-contracts")
HEADER = "import Noctium.Frontend\nopen scoped Noctium\n\n"


def kept_jobs():
    """Read each contract that once failed, with its calls."""
    jobs = []
    for path in sorted(KEPT.glob("*.lean")):
        kept = json.loads(path.with_suffix(".json").read_text())
        text = path.read_text().split(HEADER, 1)[1]
        jobs.append({"name": path.stem, "source": text, "calls": kept["calls"]})
    return jobs


def kept_faults(results):
    """Return each kept contract whose own planted fault is no longer found."""
    missed = []
    for result in results:
        path = KEPT / f"{result['name']}.json"
        fault = json.loads(path.read_text())["fault"] if path.exists() else None
        if fault and random.found_after(fault, [result])[0] is None:
            missed.append(f"{result['name']} no longer shows the planted fault {fault}")
    return missed


def total(results, key):
    found = Counter()
    for result in results:
        found.update(result.get(key) or {})
    return found


def listed(title, counts):
    print(f"\n{title}")
    for name, count in sorted(counts.items(), key=lambda row: (-row[1], row[0])):
        print(f"  {count:7} {name}")


def short_name(kind):
    return kind.removeprefix("Noctium.")


def summary(results, forms):
    """Print what the run reached and return the same numbers."""
    judged = [result for result in results if result["stage"] == "judge"]
    refusals = Counter(
        random.kind_of(result["messages"][0])
        for result in results
        if result["stage"] in ("frontend", "backend")
    )
    failures = Counter(kind for kind in map(random.failure, results) if kind)
    reached = Counter(short_name(kind) for result in judged for kind in set(result["forms"]))
    own = {f"{category} {short_name(kind)}": reached[short_name(kind)] for category, kind in forms}
    instructions = total(judged, "instructions")
    report = {
        "contracts": len(results),
        "compiled": len(judged),
        "withAcceptedCall": sum(result["accepted"] > 0 for result in judged),
        "acceptedCalls": sum(result["accepted"] for result in judged),
        "callsInLean": sum(result["attempts"] for result in judged),
        "decidedByText": sum(result["decided"] for result in judged),
        "refusedCalls": sum(len(result["refused"]) for result in judged),
        "refusalReasons": Counter(
            random.kind_of(reason) for result in judged for reason in result["refused"]
        ),
        "changes": total(judged, "changes"),
        "directRefusals": total(judged, "direct"),
        "compilerRefusals": refusals,
        "failures": failures,
        "instructions": {name: instructions[name] for name in random.INSTRUCTIONS},
        "operations": total(judged, "operations"),
        "forms": own,
    }
    for name in (
        "contracts",
        "compiled",
        "withAcceptedCall",
        "acceptedCalls",
        "refusedCalls",
        "callsInLean",
        "decidedByText",
    ):
        print(f"{name}: {report[name]}")
    for name in ("changes", "directRefusals", "compilerRefusals", "refusalReasons", "failures"):
        listed(name, report[name])
    for name in ("instructions", "operations", "forms"):
        listed(name, {key: count for key, count in report[name].items() if count})
    for name in ("instructions", "forms"):
        missing = sorted(key for key, count in report[name].items() if not count)
        print(f"\n{name} never reached ({len(missing)}): {', '.join(missing)}")
    return report


def save_short(env, result, folder, args):
    """Shrink one failure and write its text and calls."""
    choices = random.shrink(env, result, args.jobs, fault=args.fault)
    [short] = random.run_jobs(
        env,
        [{"name": "short", "choices": choices, "seed": result.get("seed", 0)}],
        keep=("differ", "backend", "frontend", "crash", "harness"),
        fault=args.fault,
    )
    if "folder" not in short:
        raise SystemExit(f"{result['name']} does not fail again: {short}")
    folder.mkdir(parents=True, exist_ok=True)
    place = Path(short["folder"])
    text = (place / "Subject.lean").read_text()
    (folder / f"{result['name']}.lean").write_text(text)
    calls = []
    for name in ("accepted.json", "refused.json"):
        if (place / name).exists():
            for call in json.loads((place / name).read_text()):
                changes = call.pop("changes", None) or []
                offers = [change for change in changes if change["names"] == list(call["inputs"])]
                calls += [
                    call,
                    *(
                        {
                            "operation": call["operation"],
                            "inputs": offer["inputs"],
                            "before": offer["before"],
                        }
                        for offer in offers
                    ),
                ]
    kept = [{key: call[key] for key in ("operation", "inputs", "before")} for call in calls]
    (folder / f"{result['name']}.json").write_text(
        json.dumps({"fault": args.fault, "calls": kept}, indent=1) + "\n"
    )
    random.clear([short])
    print(f"{result['name']}: {random.failure(result)}\n  {len(choices)} choices\n{text}")
    print("\n".join(short.get("messages", [])))


def first_failure(env, args):
    """Run in blocks and stop after the first block with a failure."""
    results = []
    for start in range(args.seed, args.seed + args.count, args.block):
        stop = min(start + args.block, args.seed + args.count)
        jobs = [{"name": f"r{seed}", "seed": seed} for seed in range(start, stop)]
        results += random.run_jobs(env, jobs, args.jobs, size=max(len(jobs) // args.jobs, 1))
        found = {}
        for index, result in enumerate(results):
            kind = random.failure(result)
            if kind and kind not in args.ignore:
                found.setdefault(kind.split(":")[0], (index + 1, kind))
        if found:
            break
    print(json.dumps({"contracts": len(results), "first": found}))
    return results


def plant_faults(results, workers):
    """Print how many contracts each planted fault needs. Return the faults never found."""
    missed = []
    print("\nplanted faults: contracts until found, contracts that it changed until then")
    for fault in random_faults.FAULTS:
        index, changed, complaint = random.found_after(fault, results, workers)
        print(f"  {fault}: {index or 'never'}, {changed}, {complaint or ''}")
        if index is None:
            missed.append(fault)
    return missed


def verdict(report, expected):
    """Return what is wrong with a short run.

    The fixed seeds meet a counted number of known compiler errors. The pinned code has none.
    """
    found = {"own check": 0, "judge: text": 0}
    wrong = []
    for kind, count in report["failures"].items():
        group = next((name for name in found if kind.startswith(name)), None)
        if group:
            found[group] += count
        else:
            wrong.append(kind)
    if found["own check"] > expected["knownRefusals"]:
        wrong.append(f"{found['own check']} valid contracts refused by the compiler")
    if found["judge: text"] > expected["knownTextDifferences"]:
        wrong.append(f"{found['judge: text']} contracts differ from their text")
    measured = {
        "compiled": report["compiled"],
        "acceptedCalls": report["acceptedCalls"],
        "refusedCalls": report["refusedCalls"],
        "decidedByText": report["decidedByText"],
        "changesRefused": report["changes"]["refused"],
        "formsReached": sum(count > 0 for count in report["forms"].values()),
        "instructionsReached": sum(count > 0 for count in report["instructions"].values()),
    }
    for name, least in expected["atLeast"].items():
        if measured[name] < least:
            wrong.append(f"{name} is {measured[name]}, expected at least {least}")
    return wrong


def options():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--block", type=int, default=100)
    parser.add_argument("--first", action="store_true", help="stop at the first failure")
    parser.add_argument(
        "--ignore", action="append", default=[], help="a failure kind that is known"
    )
    parser.add_argument("--fault", choices=random_faults.FAULTS, help="plant one fault")
    parser.add_argument("--faults", action="store_true", help="also plant each known fault")
    parser.add_argument("--shrink", type=Path, help="folder for the short form of each failure")
    parser.add_argument("--report", type=Path, help="write the counts and each failure")
    return parser.parse_args()


def main():
    args = options()
    os.chdir(random.ROOT)
    env = random.build()
    if args.count and args.first:
        first_failure(env, args)
        return 0
    expected = json.loads((KEPT / "expected.json").read_text())
    if args.count:
        jobs = [
            {"name": f"r{seed}", "seed": seed} for seed in range(args.seed, args.seed + args.count)
        ]
    else:
        jobs = [{"name": f"r{seed}", "seed": seed} for seed in range(1, expected["seeds"] + 1)]
        jobs += kept_jobs()
    planting = args.faults or not args.count
    results = random.run_jobs(
        env, jobs, args.jobs, keep=("agree",) if planting else (), fault=args.fault
    )
    report = summary(results, random.inventory(env))
    failed = [result for result in results if random.failure(result)]
    if args.report:
        args.report.write_text(json.dumps({**report, "failed": failed}, indent=1) + "\n")
    if args.shrink:
        seen = set()
        for result in failed:
            if random.failure(result) not in seen and "choices" in result:
                seen.add(random.failure(result))
                save_short(env, result, args.shrink, args)
    wrong = verdict(report, expected) if not args.count else list(report["failures"])
    if planting:
        wrong += [
            f"the planted fault {fault} was never found"
            for fault in plant_faults(results, args.jobs)
        ]
        wrong += kept_faults(results)
        random.clear(results)
    for line in wrong:
        print(f"FAIL {line}")
    print("PASS" if not wrong else f"{len(wrong)} kinds of failure")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
