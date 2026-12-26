#!/usr/bin/env python3
"""Check attempt outcomes on a disposable development ledger.

merged: another caller merges the sealed attempt into their own transaction.
expiry: an attempt that nobody sends expires, and only more than 30 seconds past its time to live.
long-expiry: the same over more than 40 blocks, which the adapter requests in two batches.

The tests use the Rust chain adapter and the relay report. They do not drive a client step such as
`observe`, a host language or a browser. Each outcome gets its own ledger, one after another.

Build noctium and noctium-bundle, source scripts/noctium-dev-env.sh and set CARGO_TARGET_DIR first:
python3 -B scripts/proofs/replay-live-outcomes.py merged expiry long-expiry
"""
import argparse
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGED = runpy.run_path(str(HERE / "replay-staged-upgrade.py"))
BUILD = runpy.run_path(str(HERE / "build-layout-migration-bundles.py"))
committed_compiler = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["committed_compiler"]
COUNTER, CARGO = STAGED["COUNTER"], STAGED["CARGO"]
SOURCE = ROOT / "tests/live-outcomes/StoredValue.lean"
NAME = "StoredValue.store"
MODULE = "localnet::tests::outcome_live_tests::"
TESTS = {
    "merged": "a_merged_attempt_is_reported_with_its_evidence",
    "expiry": "the_relay_reports_expiry_only_past_the_margin",
    "long-expiry": "an_expiry_scan_crosses_a_batch_boundary",
}
MARK = "NOCTIUM_LIVE_OUTCOME="


def run(*args, env=None):
    result = subprocess.run([str(arg) for arg in args], cwd=ROOT, env=env, text=True, capture_output=True,
                            timeout=1200)
    if result.returncode:
        raise SystemExit(f"{args[0]} failed:\n{result.stdout[-3000:]}{result.stderr[-3000:]}")
    return result.stdout


def bundle(work):
    """Compile the contract from its Lean source and pin the bundle that this run uses."""
    compiler = committed_compiler(ROOT, SOURCE.relative_to(ROOT), BUILD["PROFILE"], BUILD["TOOLCHAIN"])
    emitted = work / "emitted"
    run("lake", "env", ".lake/build/bin/noctium", "compile", SOURCE, "--target", BUILD["PROFILE"],
        "--emit", "ledger", "--output", emitted)
    circuit = emitted / f"{NAME}.zkir"
    parts = {
        "source": (SOURCE.name, SOURCE), "profile": ("target.json", BUILD["PROFILE"]),
        "metadata": ("noctium.json", emitted / "noctium.json"),
        "abi": ("noctium_native.h", compiler.header),
        "toolchain": ("native-zkir.json", BUILD["TOOLCHAIN"]),
        "circuit": (circuit.name, circuit), "plan": (f"{NAME}.impact.json", emitted / f"{NAME}.impact.json"),
    }
    recipe = work / "recipe.json"
    recipe.write_text(json.dumps({
        "schemaVersion": 2, "compilerDigest": compiler.digest,
        "files": [{"role": role, "name": name, "input": str((ROOT / path).resolve())}
                  for role, (name, path) in parts.items()]}))
    assembler = Path(os.environ["CARGO_TARGET_DIR"]) / "debug/noctium-bundle"
    env = dict(os.environ, MIDNIGHT_PP=str(work / "params"))
    return json.loads(run(assembler, "assemble", recipe, work / "bundle", env=env))["manifestSha256"]


def observe(name, env):
    """Run one test on its own ledger and return the public facts that it printed."""
    case = MODULE + TESTS[name]
    with COUNTER["CHAIN"]["disposable_node"](f"noctium-{name}-", separate_relay_bridge=True) as endpoint:
        output = run(*CARGO, case, "--", "--ignored", "--exact", "--nocapture",
                     env=dict(env, NOCTIUM_LOCALNET_RPC=endpoint))
    # A filter that matches nothing also succeeds.
    rows = [line.split(MARK, 1)[1] for line in output.splitlines() if MARK in line]
    if ("test result: ok. 1 passed; 0 failed" not in output or len(rows) != 1
            or output.splitlines().count(f"test {case} ... ok") != 1):
        raise SystemExit(f"{name}: the test did not run:\n{output[-3000:]}")
    result = json.loads(rows[0])
    if result["outcome"] != name:
        raise SystemExit(f"{name}: the test reported another outcome")
    return result["facts"]


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("outcomes", nargs="+", choices=TESTS)
    names = parser.parse_args().outcomes
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="live-outcomes.") as directory:
        work = Path(directory)
        COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
        BUILD["check_toolchain"](cache)
        pin = bundle(work)
        env = dict(os.environ, MIDNIGHT_PP=str(work / "params"),
                   NOCTIUM_LIVE_OUTCOMES_BUNDLE=str(work / "bundle"), NOCTIUM_LIVE_OUTCOMES_PIN=pin,
                   NOCTIUM_LIVE_OUTCOMES_PARAMETERS=str(work / "params"))
        run(*CARGO, "--no-run", env=env)
        results = {name: observe(name, env) for name in names}
    print(json.dumps({"manifestSha256": pin, "outcomes": results}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
