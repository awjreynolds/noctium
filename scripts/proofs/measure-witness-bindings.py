#!/usr/bin/env python3
"""Measure opt-in Rust module emission on the PrivateStateCounter example."""
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "examples/PrivateStateCounter.lean"
PROFILE = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
ENTRY = "NoctiumExamples.PrivateStateCounter.advance"
MODULE = f"bindings/rust/{ENTRY}.rs"
SELECTED = ["--emit", "ledger", "--emit", "witness"]
MODES = {"default": [], "selected": SELECTED, "rust": [*SELECTED, "--bindings", "rust"]}


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def measure(directory, mode):
    out = directory / mode
    start = time.perf_counter()
    subprocess.run([ROOT / ".lake/build/bin/noctium", "compile", SOURCE, "--target", PROFILE,
                    *MODES[mode], "--output", out], cwd=ROOT, stdout=subprocess.DEVNULL, check=True)
    elapsed = time.perf_counter() - start
    files = {p.relative_to(out).as_posix(): p.read_bytes() for p in out.rglob("*") if p.is_file()}
    manifest = json.loads(files["noctium.json"])
    bindings = {name for name in files if name.startswith("bindings/")}
    check(bindings == ({MODULE} if mode == "rust" else set()), f"{mode}: unexpected bindings")
    if mode == "default":
        check(all(row["role"] != "rustBinding" for row in manifest.get("artifacts", [])),
              "default: unsolicited Rust binding in manifest")
    else:
        expected = {ENTRY + suffix: role for suffix, role in (
            (".zkir", "ledger"), (".impact.json", "ledger"),
            (".witness.json", "witness"), (".witness.control.json", "witness"))}
        if mode == "rust":
            expected[MODULE] = "rustBinding"
        rows = manifest["artifacts"]
        check(len(rows) == len(expected) and {r["file"]: r["role"] for r in rows} == expected,
              f"{mode}: missing, extra or duplicate inventory entry")
        check(set(files) == set(expected) | {"noctium.json"}, f"{mode}: unlisted files")
    if mode == "rust":
        row = next(r for r in rows if r["file"] == MODULE)
        check(row["sha256"] == hashlib.sha256(files[MODULE]).hexdigest(), "wrong binding digest")
        check(files[MODULE] == (ROOT / "runtime/tests/fixtures/private-authoring/321" / MODULE).read_bytes(),
              "emitted module differs from the compiled Rust test fixture")
    return elapsed, files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, choices=range(1, 10), default=3)
    args = parser.parse_args()
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    timings = {mode: [] for mode in MODES}
    outputs = {}
    modes = list(MODES)
    for _ in range(args.rounds):
        with tempfile.TemporaryDirectory(dir=base, prefix="binding-cost.") as work:
            for mode in modes:
                elapsed, files = measure(Path(work), mode)
                check(outputs.setdefault(mode, files) == files, f"{mode}: nondeterministic files")
                timings[mode].append(elapsed)
        modes = modes[1:] + modes[:1]
    for name, content in outputs["selected"].items():
        if name != "noctium.json":
            check(outputs["rust"][name] == content, f"Rust selection changed {name}")
    rust_meta = json.loads(outputs["rust"]["noctium.json"])
    rust_meta["artifacts"] = [row for row in rust_meta["artifacts"] if row["role"] != "rustBinding"]
    check(rust_meta == json.loads(outputs["selected"]["noctium.json"]),
          "Rust selection changed unrelated metadata")
    report = {mode: dict(files=len(files), bytes=sum(map(len, files.values())),
                         medianSeconds=round(statistics.median(timings[mode]), 3))
              for mode, files in outputs.items()}
    print(json.dumps(dict(source=SOURCE, profile=PROFILE, rounds=args.rounds, builds=report,
                          rustModuleBytes=len(outputs["rust"][MODULE]),
                          addedBytes=report["rust"]["bytes"] - report["selected"]["bytes"]),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
