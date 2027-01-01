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
from hashlib import sha256
from pathlib import Path

import random_contracts as random
import random_faults

KEPT = Path("tests/random-contracts")
MAY_BE_KNOWN = ("own check", "refusal", "text")
HEADER = "import Noctium.Frontend\nopen scoped Noctium\n\n"


def kept_jobs():
    """Read each kept contract with its calls and what each call must do."""
    jobs = []
    for path in sorted(KEPT.glob("*.lean")):
        kept = json.loads(path.with_suffix(".json").read_text())
        text = path.read_text().split(HEADER, 1)[1]
        jobs.append({"name": path.stem, "source": text, "calls": kept["cases"]})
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
    entries = [(result, entry) for result in judged for entry in result["entries"]]
    kinds = [(result, random.failures(result)) for result in results]
    refusals = Counter(kind for _, found in kinds for kind in found if kind.startswith("refusal"))
    failures = Counter(
        kind for _, found in kinds for kind in found if not kind.startswith("refusal")
    )
    reasons = Counter(random.kind_of(reason) for _, entry in entries for reason in entry["refused"])
    reached = Counter(short_name(kind) for result in judged for kind in set(result["forms"]))
    own = {f"{category} {short_name(kind)}": reached[short_name(kind)] for category, kind in forms}
    instructions = total(judged, "instructions")
    direct = Counter(total(judged, "direct"))
    at_circuit = [result["atCircuit"].get(entry["name"], 0) for result, entry in entries]
    report = {
        "contracts": len(results),
        "compiled": len(judged),
        "entries": len(entries),
        "entriesSubmitted": sum(
            result["replayed"].get(entry["name"], 0) > 0 for result, entry in entries
        ),
        "entriesAtCircuit": sum(count > 0 for count in at_circuit),
        "entriesWithAcceptedCall": sum(entry["accepted"] > 0 for _, entry in entries),
        "recordingErrors": sum(len(entry["recording"]) for _, entry in entries),
        "sealedReads": sum(entry["sealedReads"] for _, entry in entries if entry["accepted"]),
        "acceptedCalls": sum(entry["accepted"] for _, entry in entries),
        "refusedCalls": sum(len(entry["refused"]) for _, entry in entries),
        "refusedByHost": direct["host"],
        "refusedByCircuit": direct["circuit"],
        "refusedByLedger": direct["ledger"],
        "callsAtCircuitPerEntry": {str(n): c for n, c in sorted(Counter(at_circuit).items())},
        "callsInLean": sum(result["attempts"] for result in judged),
        "decidedByText": sum(result["decided"] for result in judged),
        "refusalReasons": reasons,
        "changes": total(judged, "changes"),
        "compilerRefusals": refusals,
        "failures": failures,
        "instructions": {name: instructions[name] for name in random.INSTRUCTIONS},
        "operations": total(judged, "operations"),
        "forms": own,
        "failed": {
            result["name"]: found for result, found in kinds if random.failure(result) or found
        },
    }
    for name, value in report.items():
        if isinstance(value, int):
            print(f"{name}: {value}")
    for name in ("changes", "callsAtCircuitPerEntry", "compilerRefusals", "refusalReasons", "failures"):
        listed(name, report[name])
    for name in ("instructions", "operations", "forms"):
        listed(name, {key: count for key, count in report[name].items() if count})
    for name in ("instructions", "forms"):
        missing = sorted(key for key, count in report[name].items() if not count)
        print(f"\n{name} never reached ({len(missing)}): {', '.join(missing)}")
    return report


def save_short(env, result, folder, args):
    """Shrink one failure and write its text, its calls and what each call must do."""
    choices = random.shrink(env, result, args.jobs, fault=args.fault)
    [short] = random.run_jobs(
        env,
        [{"name": "short", "choices": choices, "seed": result.get("seed", 0)}],
        keep=("failed",),
        fault=args.fault,
    )
    if "folder" not in short:
        raise SystemExit(f"{result['name']} does not fail again: {short}")
    folder.mkdir(parents=True, exist_ok=True)
    place = Path(short["folder"])
    text = (place / "Subject.lean").read_text()
    (folder / f"{result['name']}.lean").write_text(text)
    cases = place / "cases.json"
    kept = {
        "fault": args.fault,
        "cases": json.loads(cases.read_text()) if cases.exists() else [],
    }
    (folder / f"{result['name']}.json").write_text(json.dumps(kept, indent=1) + "\n")
    random.clear([short])
    print(f"{result['name']}: {random.failures(short)}\n  {len(choices)} choices\n{text}")


def first_failure(env, args):
    """Run in blocks and stop after the first block with a failure that is not ignored."""
    results = []
    for start in range(args.seed, args.seed + args.count, args.block):
        stop = min(start + args.block, args.seed + args.count)
        jobs = [{"name": f"r{seed}", "seed": seed} for seed in range(start, stop)]
        size = max(len(jobs) // args.jobs, 1)
        results += random.run_jobs(env, jobs, args.jobs, size=size, fault=args.fault)
        found = {}
        for index, result in enumerate(results):
            for kind in random.failures(result):
                if not kind.startswith(("refusal", *args.ignore)):
                    found.setdefault(kind.split(":")[0], (index + 1, kind))
        if found:
            break
    print(json.dumps({"contracts": len(results), "first": found}))
    return 1 if found else 0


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


def mark(kind):
    """Name a known error by a digest, so that the file does not describe it."""
    return sha256(kind.encode()).hexdigest()[:16]


def verdict(report, expected):
    """Return what is wrong with a short run.

    Every failure and refusal must be the known one of its own contract. A known one may
    disappear. A disagreement of the replay, a stopped judge or a missing replay is never known.
    """
    wrong = []
    for name, kinds in report["failed"].items():
        known = expected["known"].get(name, [])
        for kind in kinds:
            if not kind.startswith(MAY_BE_KNOWN) or mark(kind) not in known:
                wrong.append(f"{name} {kind}")
    measured = {
        name: report[name]
        for name in ("compiled", "acceptedCalls", "refusedCalls", "decidedByText", "sealedReads")
    }
    measured |= {
        "changesRefused": report["changes"].get("refused by the circuit", 0),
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
    parser.add_argument(
        "--renew", action="store_true", help="record the known errors of the fixed seeds"
    )
    parser.add_argument("--report", type=Path, help="write the counts and each failure")
    return parser.parse_args()


def main():
    args = options()
    os.chdir(random.ROOT)
    env = random.build()
    if args.count and args.first:
        return first_failure(env, args)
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
        env, jobs, args.jobs, keep=("passed",) if planting else (), fault=args.fault
    )
    report = summary(results, random.inventory(env))
    failed = [result for result in results if random.failure(result)]
    if args.report:
        if args.count:
            report["names"] = [result["name"] for result in results]
        report["contractsThatFailed"] = failed
        args.report.write_text(json.dumps(report, indent=1) + "\n")
    if args.renew:
        known = {name: [mark(kind) for kind in kinds] for name, kinds in report["failed"].items()}
        (KEPT / "expected.json").write_text(
            json.dumps({**expected, "known": known}, indent=1) + "\n"
        )
    if args.shrink:
        seen = set()
        for result in failed:
            wanted = random.failure(result)
            if wanted not in seen and "choices" in result:
                seen.add(wanted)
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
