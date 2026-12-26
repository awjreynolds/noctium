#!/usr/bin/env python3
"""Distinguish production rewrite modes on the separate BoundedScalars.apply fixture.

Give the parent of bs-baseline/ and bs-optimized/ (ledger emissions only).
The optional native build directory enables offline sizing. The fixed labels
refer to this control, never to a cost reduction on the five SDK operations.
"""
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
SOURCE = "e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e"
MANIFESTS = {
    "baseline": "a2c25877f5fb681c5984fc4cd8067129e7696acee0837fc792ad8a366a17c8c6",
    "optimized": "d8c659d69ea3565df972007aead83f9c83a2fbd48fbae3ca49b612e079ae2d7e",
}
IMPACT = "dfd99dc9af831a8dc7bbf1bd3d5a9298b590e625684c3db9551c973fb979f410"
CIRCUITS = {
    "baseline": "8aeb08d81940acc480c24f1fc0bb7a091217b4f4c93fdcf15852016a8005093f",
    "optimized": "0d0e7cf7280eb4116d965d7674361a44555d321ae90629c7f502bf99f02943eb",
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


def check_reuse(before: dict, after: dict) -> None:
    # The first comparison still defines %v2. Only its two repetitions change.
    rows = before["instructions"].copy()
    require(rows[10]["op"] == "less_than" and rows[10]["output"] == "%v2",
            "missing original comparison")
    for index in (12, 16):
        output = rows[index]["output"]
        require(rows[index] == {**rows[10], "output": output}, f"unexpected comparison at {index}")
        rows[index] = {"op": "copy", "val": "%v2", "output": output}
    require(after == {**before, "instructions": rows}, "expected only two comparison replacements")


def compare(root: Path, program: Path | None) -> dict:
    require(sha256((ROOT / "examples/BoundedScalars.lean").read_bytes()) == SOURCE,
            "changed BoundedScalars source")
    directories = {name: root / ("bs-" + name) for name in CIRCUITS}
    programs, costs = {}, {}
    for mode, directory in directories.items():
        programs[mode], costs[mode] = circuit(directory, mode)
    check_reuse(programs["baseline"], programs["optimized"])
    result = {"operation": OP, "modes": SIZE["MODES"], "sourceSha256": SOURCE,
              "profileSha256": SIZE["PROFILE_PIN"], "manifestSha256": MANIFESTS,
              "impactSha256": IMPACT, "comparisonCopies": [12, 16]}
    if program is not None:
        binary, identity = SIZE["published_program"](program)
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        for mode, directory in directories.items():
            measured = SIZE["measure"](binary, directory, OP, scratch)
            require(measured["sha256"] == CIRCUITS[mode], f"changed {mode} circuit during sizing")
            costs[mode].update(measured)
        require(sha256(binary.read_bytes()) == identity["sha256"], "changed native sizer")
        require(costs["baseline"]["k"] == costs["optimized"]["k"] == 9
                and costs["baseline"]["rows"] == 91 and costs["optimized"]["rows"] == 79,
                "unexpected K9 comparison sizes")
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
            "d59e5331dd3bd33f7508ec074e90ed685040dd6c7f96254ae4714692f9113c1c",
        ],
        "srsSha256": "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
        "statementSha256": "e9a5b80c2f56bd4358348a6d2fe19315e71f0b1043d7245c799fcb306ecd8e63",
        "measurement": "Instant around native prove call only; key generation outside timing",
        "rssScope": "peak child process includes circuit, SRS, key, preparation, proof, verification and runtime",
    }
    for key, value in expected.items():
        require(report.get(key) == value, f"wrong timing identity: {key}")
    trials = report.get("trials")
    require(isinstance(trials, list) and len(trials) == 42, "expected 21 pairs")
    pairs = []
    for index in range(21):
        pair = {}
        order = ("optimized", "baseline") if index % 2 else ("baseline", "optimized")
        for offset, mode in enumerate(order):
            row = trials[2 * index + offset]
            require(isinstance(row, dict) and type(row.get("pair")) is int
                    and row["pair"] == index and row.get("relation") == mode
                    and row.get("warmup") is (index == 0) and row.get("verified") is True,
                    f"invalid proof or order for pair {index} {mode}")
            require(all(type(row.get(k)) is int and row[k] > 0 for k in ("proveNanoseconds", "peakRss")),
                    f"invalid measurement for pair {index} {mode}")
            require(row.get("peakRssUnit") in ("bytes", "KiB")
                    and row["peakRssUnit"] == trials[0]["peakRssUnit"], "inconsistent RSS units")
            pair[mode] = row
        if index:
            pairs.append(pair)
    ratios = [p["optimized"]["proveNanoseconds"] / p["baseline"]["proveNanoseconds"] for p in pairs]
    return {
        "logSha256": sha256(raw), "statementSha256": expected["statementSha256"],
        "verifiedProofs": len(trials), "measuredPairs": len(pairs),
        "medianPairedRatio": median(ratios), "optimizedFasterPairs": sum(r < 1 for r in ratios),
        "peakRssUnit": trials[0]["peakRssUnit"],
        "medianProveNanoseconds": {m: median(p[m]["proveNanoseconds"] for p in pairs) for m in CIRCUITS},
        "medianPeakRss": {m: median(p[m]["peakRss"] for p in pairs) for m in CIRCUITS},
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
