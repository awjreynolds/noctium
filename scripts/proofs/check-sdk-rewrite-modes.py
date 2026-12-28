#!/usr/bin/env python3
"""Check the default BoundedScalars.apply files, sizing and optional native timing log."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import runpy
from statistics import median
import subprocess
import sys

SIZE = runpy.run_path(str(Path(__file__).with_name("check-sdk-rewrite-cost.py")))
require, sha256 = SIZE["require"], SIZE["sha256"]
ROOT = SIZE["ROOT"]
OP = "BoundedScalars.apply"
SOURCE = "5777e0bfef7818517c9f83e1c65212460066b05a9adac49335118026645d6e27"
MANIFESTS = {
    "baseline": "5a392ff56b83ecb396d2294d1b8f59d8bd734cb9c1819c2269524412c53d4e5a",
}
IMPACT = "cb80e401350591ef169db405d57ddd848485d226bb59b2d98d2066132638f53f"
CIRCUITS = {
    "baseline": "8aeb08d81940acc480c24f1fc0bb7a091217b4f4c93fdcf15852016a8005093f",
}


def circuit(directory: Path, mode: str) -> tuple[dict, dict]:
    require(directory.is_dir() and not directory.is_symlink(), f"invalid {mode} emission")
    require({f.name for f in directory.iterdir()} ==
            {"noctium.json", OP + ".impact.json", OP + ".zkir"}, f"unexpected {mode} files")
    bound = SIZE["bind_operation"](directory, SIZE["PROFILE"], SIZE["PROFILE_PIN"],
                                   "BoundedScalars", "apply")
    files = {item["role"]: item for item in bound["artifacts"]}
    require(bound["manifest"]["sha256"] == MANIFESTS[mode], f"changed {mode} manifest")
    require(files["impact"]["sha256"] == IMPACT, f"changed {mode} Impact")
    raw = (directory / files["zkir"]["file"]).read_bytes()
    require(sha256(raw) == files["zkir"]["sha256"] == CIRCUITS[mode], f"wrong {mode} circuit")
    program = SIZE["strict_json"](raw, mode)
    instructions = program["instructions"]
    return program, {
        "sha256": CIRCUITS[mode], "bytes": len(raw), "instructions": len(instructions),
        "lessThan": sum(row["op"] == "less_than" for row in instructions),
        "copies": sum(row["op"] == "copy" for row in instructions),
    }


def compare(root: Path, program: Path | None) -> dict:
    require(sha256((ROOT / "examples/BoundedScalars.lean").read_bytes()) == SOURCE,
            "changed BoundedScalars source")
    directories = {name: root / ("bs-" + name) for name in CIRCUITS}
    costs = {}
    for mode, directory in directories.items():
        _, costs[mode] = circuit(directory, mode)
    result = {"operation": OP, "modes": SIZE["MODES"], "sourceSha256": SOURCE,
              "profileSha256": SIZE["PROFILE_PIN"], "manifestSha256": MANIFESTS,
              "impactSha256": IMPACT}
    if program is not None:
        binary, identity = SIZE["published_program"](program)
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        for mode, directory in directories.items():
            measured = SIZE["measure"](binary, directory, OP, scratch)
            require(measured["sha256"] == CIRCUITS[mode], f"changed {mode} circuit during sizing")
            costs[mode].update(measured)
        require(sha256(binary.read_bytes()) == identity["sha256"], "changed native sizer")
        require(costs["baseline"]["k"] == 9
                and costs["baseline"]["rows"] == 91,
                "unexpected default K9 size")
        result.update(tool=identity, method="zkir mock-compile")
    return {**result, **costs}


def timing_summary(log: Path) -> dict:
    """Validate a local measure_cost log. The harness and host clock are trusted."""
    raw = log.read_bytes()
    lines = raw.splitlines()
    start = b"test measure_cost ... COST_SUMMARY "
    reports = [line for line in lines if b"COST_SUMMARY " in line]
    require(len(reports) == 1 and reports[0].startswith(start), "expected one measure_cost summary")
    statuses = [line for line in lines if line.startswith(b"test result:")]
    require(len(statuses) == 1 and statuses[0].startswith(
        b"test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured;"), "missing successful test")
    report = SIZE["strict_json"](reports[0][len(start):], log.name)
    expected = {
        "operation": OP, "sourceSha256": SOURCE, "profileSha256": SIZE["PROFILE_PIN"],
        "manifestSha256": list(MANIFESTS.values()), "impactSha256": IMPACT,
        "zkirSha256": list(CIRCUITS.values()),
        "verifierKeySha256": [
            "d7fb711d2985bbdcffd7159e8a73c185c81a6bccba7520f72018e67782834978",
        ],
        "srsSha256": "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
        "statementSha256": "e9a5b80c2f56bd4358348a6d2fe19315e71f0b1043d7245c799fcb306ecd8e63",
        "measurement": "Instant around native prove call only; key generation outside timing",
        "rssScope": "peak child process includes circuit, SRS, key, preparation, proof, verification and runtime",
    }
    for key, value in expected.items():
        require(report.get(key) == value, f"wrong timing identity: {key}")
    trials = report.get("trials")
    require(isinstance(trials, list) and len(trials) == 21, "expected 21 trials")
    for index, row in enumerate(trials):
        require(isinstance(row, dict) and type(row.get("pair")) is int
                and row["pair"] == index and row.get("relation") == "baseline"
                and row.get("warmup") is (index == 0) and row.get("verified") is True,
                f"invalid proof or order for trial {index}")
        require(all(type(row.get(k)) is int and row[k] > 0 for k in ("proveNanoseconds", "peakRss")),
                f"invalid measurement for trial {index}")
        require(row.get("peakRssUnit") in ("bytes", "KiB")
                and row["peakRssUnit"] == trials[0]["peakRssUnit"], "inconsistent RSS units")
    return {
        "logSha256": sha256(raw), "statementSha256": expected["statementSha256"],
        "verifiedProofs": len(trials), "peakRssUnit": trials[0]["peakRssUnit"],
        "medianProveNanoseconds": median(row["proveNanoseconds"] for row in trials[1:]),
        "medianPeakRss": median(row["peakRss"] for row in trials[1:]),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("program", type=Path, nargs="?", help="the published zkir-v4 program")
    parser.add_argument("--timings", type=Path, metavar="COST_LOG",
                        help="Validate a local measure_cost log from the documented single-threaded run.")
    args = parser.parse_args()
    try:
        result = compare(args.root, args.program)
        if args.timings is not None:
            result["timing"] = timing_summary(args.timings)
        print(json.dumps(result, sort_keys=True, indent=2))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"BoundedScalars mode control rejected: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
