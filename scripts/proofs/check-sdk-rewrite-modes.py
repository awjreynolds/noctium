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
MANIFEST = "3f33edf973b476d9cca7a8913b9aa41da24e7d9b8a085e501aca426471dde208"
IMPACT = "e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c"
CIRCUITS = {
    "baseline": "42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364",
    "optimized": "7dc1f3afba1e67d76f8fbfa0229b599f1a654a0974e7a0b91e2c19f0b34a66f6",
}


def circuit(directory: Path, mode: str) -> tuple[dict, dict]:
    require(directory.is_dir() and not directory.is_symlink(), f"invalid {mode} emission")
    require({f.name for f in directory.iterdir()} ==
            {"noctium.json", OP + ".impact.json", OP + ".zkir"}, f"unexpected {mode} files")
    bound = SIZE["bind_operation"](directory, SIZE["PROFILE"], SIZE["PROFILE_PIN"],
                                   "BoundedScalars", "apply")
    files = {item["role"]: item for item in bound["artifacts"]}
    require(bound["manifest"]["sha256"] == MANIFEST, f"changed {mode} manifest")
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


def compare(root: Path, tool: Path | None, pin: str | None) -> dict:
    require(sha256((ROOT / "examples/BoundedScalars.lean").read_bytes()) == SOURCE,
            "changed BoundedScalars source")
    directories = {name: root / ("bs-" + name) for name in CIRCUITS}
    programs, costs = {}, {}
    for mode, directory in directories.items():
        programs[mode], costs[mode] = circuit(directory, mode)
    check_reuse(programs["baseline"], programs["optimized"])
    result = {"operation": OP, "modes": SIZE["MODES"], "sourceSha256": SOURCE,
              "profileSha256": SIZE["PROFILE_PIN"], "manifestSha256": MANIFEST,
              "impactSha256": IMPACT, "comparisonCopies": [12, 16]}
    if tool is not None:
        expected_pin = SIZE["MACOS_ARM64_SIZER"] if pin is None else pin
        binary, identity = SIZE["checked_sizer"](tool.resolve(strict=True), expected_pin)
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        for mode, directory in directories.items():
            measured = SIZE["measure"](binary, directory, OP, scratch)
            require(measured["sha256"] == CIRCUITS[mode], f"changed {mode} circuit during sizing")
            costs[mode].update(measured)
        require(sha256(binary.read_bytes()) == identity["sha256"], "changed native sizer")
        require(costs["baseline"]["k"] == costs["optimized"]["k"] == 7
                and costs["baseline"]["rows"] == 119 and costs["optimized"]["rows"] == 107,
                "unexpected K7 comparison sizes")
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
        "manifestSha256": MANIFEST, "impactSha256": IMPACT, "zkirSha256": list(CIRCUITS.values()),
        "verifierKeySha256": [
            "d8f9d926a3fd6b9edf6dcf59978727b9ea2b39d494f59e060840ce3fd9af4326",
            "971d1d159a44a4e5b7a634ca1ba56e98906d18e9e819463b6ac1eccd1aedafda",
        ],
        "srsSha256": "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
        "statementSha256": "de2581236f18a02a86d50e51fe3c3aee11f25d6a184cd4de8006c121dc5e7d54",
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
    parser.add_argument("tool", type=Path, nargs="?")
    parser.add_argument("--sizer-sha256", help="Independently vetted bin/zkir SHA-256. "
                        "The default pins one observed macOS ARM64 build.")
    parser.add_argument("--timings", type=Path, metavar="COST_LOG",
                        help="Validate a local measure_cost log from the documented single-threaded run.")
    args = parser.parse_args()
    if args.sizer_sha256 is not None and args.tool is None:
        parser.error("--sizer-sha256 requires the native build directory")
    try:
        result = compare(args.root, args.tool, args.sizer_sha256)
        if args.timings is not None:
            result["timing"] = timing_summary(args.timings)
        print(json.dumps(result, sort_keys=True, indent=2))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"BoundedScalars mode control rejected: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
