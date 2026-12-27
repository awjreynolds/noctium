#!/usr/bin/env python3
"""Replace the six current SDK readback records and their digests with those of a complete run.

The argument is the directory that scripts/proofs/replay-sdk-scalar.sh keeps when it stops. This
reads every row again and writes all six records and digests, or none. No other command writes them.
"""
import argparse
import json
import os
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
COVERAGE = runpy.run_path(str(HERE / "sdk-operation-coverage.py"))
ROOT = COVERAGE["SDK"]["ROOT"]
SPECS = COVERAGE["READBACKS"]
NAMED = COVERAGE["CONFORMANCE"]["NAMED"]
CHECKS = {
    "check-sdk-constructor-conformance.py": COVERAGE["CONFORMANCE"],
    "check-sdk-inspect-readback.py": COVERAGE["INSPECT_CONFORMANCE"],
    "check-sdk-scalar-readback.py": COVERAGE["SCALAR_CONFORMANCE"],
    "check-sdk-pair-readback.py": COVERAGE["PAIR_ABI_REPLAY"],
    "check-sdk-caller-readback.py": COVERAGE["CALLER_ABI"],
}


def measured(run):
    """Return the bytes of each new record after its rows gave the same values again."""
    identity = NAMED["committed_identity"](ROOT)
    directory = run / "readbacks"
    NAMED["inventory"](directory, SPECS)
    counts = {Path(spec["RUNTIME"]).name: spec["COUNT"] for spec in SPECS}
    reports, records = [], {}
    for check in CHECKS.values():
        for name, body in check["measure"](run).items():
            path = directory / name
            report = NAMED["parse"](path, counts[name], ROOT)
            NAMED["same_compiler"](path, report, identity["compilerDigest"])
            NAMED["linked"](directory, name, report)
            again = {"schemaVersion": NAMED["SCHEMA"], **identity, **body}
            NAMED["same_values"](path, report, again)
            reports.append(report)
            records[name] = NAMED["render"](report)
    NAMED["check_commits"](reports, ROOT)
    return records


def replacements(records):
    contents = {ROOT / spec["RUNTIME"]: records[Path(spec["RUNTIME"]).name] for spec in SPECS}
    path = ROOT / "scripts/record-pins/sdk-readbacks.json"
    old = json.loads(path.read_bytes())
    if old != {spec["RUNTIME"]: spec["READBACK"] for spec in SPECS}:
        raise ValueError("unexpected SDK readback pins")
    pins = {str(name.relative_to(ROOT)): COVERAGE["SDK"]["digest"](raw) for name, raw in contents.items()}
    lines = [f"{name}: {old[name]} -> {pin}" for name, pin in pins.items()]
    contents[path] = (json.dumps(pins, indent=2, sort_keys=True) + "\n").encode()
    return contents, lines


def registrations(run):
    identity = NAMED["committed_identity"](ROOT)
    scalar, pair = COVERAGE["REGISTRATION"], COVERAGE["PAIR_REGISTRATION"]
    artifacts = run / "first"
    subjects = [(scalar, "scalar", (scalar["OPERATION"], *scalar["SDK"]["emitted_operation"](artifacts, scalar["OPERATION"]))),
                (pair, "pair", (pair["artifact_snapshot"](artifacts),))]
    records = {}
    for checker, kind, args in subjects:
        path = run / f"{kind}-registration/replay.json"
        raw = NAMED["read"](path)
        receipt = checker["validate_receipt"](path, raw, *args)
        if NAMED["run_identity"](path, receipt, ROOT) != identity:
            raise ValueError(f"{kind} registration names another run")
        records[Path(checker["REPLAY_RECEIPT"]).name] = raw
    return records


def record_names():
    graph = json.loads((ROOT / "scripts/evidence-graph.json").read_bytes())
    outputs = set(graph["R6-records"]["outputs"])
    pins = {"scripts/record-pins/sdk-readbacks.json", "scripts/record-pins/sdk-registrations.json"}
    paths = {spec["RUNTIME"] for spec in SPECS}
    paths.update(COVERAGE[key]["REPLAY_RECEIPT"] for key in ("REGISTRATION", "PAIR_REGISTRATION"))
    if len(paths) != 8 or outputs != paths | pins:
        raise ValueError("unexpected SDK record outputs")
    return {Path(path).name for path in paths}


def check_records(records):
    if records.keys() != record_names():
        raise ValueError("unexpected SDK record inventory")


def replace_all(contents):
    """Put every new file in place. Restore the old files if one of them fails."""
    before = {path: path.read_bytes() for path in contents}
    waiting = {path: path.with_name(f".{path.name}.new") for path in contents}
    try:
        for path, content in contents.items():
            waiting[path].write_bytes(content)
            waiting[path].chmod(path.stat().st_mode)
        for path in contents:
            os.replace(waiting[path], path)
    except BaseException:
        for path, content in before.items():
            path.write_bytes(content)
        raise
    finally:
        for path in waiting.values():
            path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("run", type=Path, help="the directory that the stopped replay named")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stage", type=Path)
    mode.add_argument("--first-pass", action="store_true")
    args = parser.parse_args()
    try:
        run = args.run.resolve()
        records = measured(run)
        if not args.first_pass:
            COVERAGE["scalar_review"].main([])
        if args.stage or args.first_pass:
            records.update(registrations(run))
            check_records(records)
            if args.first_pass:
                for name in sorted(records):
                    print(f"{name} waits for R6-records")
                return
            args.stage.mkdir()
            for name, data in records.items():
                (args.stage / name).write_bytes(data)
            return
        contents, lines = replacements(records)
        replace_all(contents)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\nNo record or digest was changed.\n")
    print("\n".join(lines))
    print("Wrote six records and their digests. Commit them, then run the replay again.")


if __name__ == "__main__":
    main()
