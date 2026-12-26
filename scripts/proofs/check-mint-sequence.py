#!/usr/bin/env python3
"""Replay the public mint corpus against Lean and the Rust native checker."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CACHE_ROOT = ROOT.parents[2] if ROOT.parent.name == "worktrees" else ROOT
USE_CHECKOUT_TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]
local_cargo = CACHE_ROOT / "build/toolchains/cargo"
local_rustup = CACHE_ROOT / "build/toolchains/rustup"
if local_cargo.is_dir() and local_rustup.is_dir():
    os.environ.setdefault("CARGO_HOME", str(local_cargo))
    os.environ.setdefault("RUSTUP_HOME", str(local_rustup))
    os.environ["PATH"] = str(local_cargo / "bin") + os.pathsep + os.environ.get("PATH", "")
    USE_CHECKOUT_TARGET(ROOT)
    os.environ.setdefault("CARGO_NET_OFFLINE", "true")
POLICY = ROOT / "tests/fixtures/mint-sequence.json"
PIN = "0fd23ca7f2ece7f6160fb10e6059c3960f074fc91f34696f3e61ac9a69f793d5"
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
TEST = "confidential_token_mint_public_sequence"
FIELDS = ("amount", "requestedEpoch", "accepted", "supply", "epoch", "memos")


class Failure(Exception):
    def __init__(self, classification, boundary, **details):
        self.report = {"status": "failed", "classification": classification,
                       "boundary": boundary, **details}


def run(boundary, args, env):
    try:
        result = subprocess.run(args, cwd=ROOT, env=env, capture_output=True,
                                text=True, timeout=600, check=True)
    except (subprocess.SubprocessError, OSError, UnicodeError) as error:
        # Never copy command output, host responses or diagnostic payloads to the report.
        raise Failure("infrastructure", boundary) from error
    return result.stdout.strip()


def parse(boundary, text):
    try:
        return json.loads(text)
    except ValueError as error:
        raise Failure("infrastructure", boundary) from error


def compare(expected, actual, boundary):
    if type(actual) is not list:
        raise Failure("infrastructure", boundary, field="traceLength")
    for index, (row, observed) in enumerate(zip(expected, actual), 1):
        if type(observed) is not dict or set(observed) != set(FIELDS):
            raise Failure("infrastructure", boundary, step=index, field="schema")
        for key in FIELDS:
            value = observed[key]
            if type(value) is not type(row[key]):
                raise Failure("infrastructure", boundary, step=index, field=key)
            if row[key] != value:
                # Include only a prefix of public fixture data, never raw provider output.
                raise Failure("input-order" if key in FIELDS[:2] else "observation",
                              boundary, step=index, field=key, expectedPrefix=expected[:index])
    if len(actual) != len(expected):
        first_unmatched = min(len(actual), len(expected)) + 1
        raise Failure("infrastructure", boundary, step=first_unmatched, field="traceLength")


def compare_traces(expected, source, native):
    # Each producer can diverge at a different call. Preserve the earliest
    # observed step across both boundaries, breaking ties in source order.
    differences = []
    for boundary, trace in (("source", source), ("native", native)):
        try:
            compare(expected, trace, boundary)
        except Failure as error:
            differences.append(error)
    if differences:
        raise min(differences, key=lambda error: error.report.get("step", 0))


def model(steps, variant):
    """Independent public arithmetic for deliberate policy changes only."""
    supply = epoch = memos = 0
    trace = []
    for step in steps:
        amount, requested = int(step["amount"]), step["requestedEpoch"]
        in_range = supply + amount < 2**128
        current = requested == epoch + 1 or (variant == "accept-stale" and requested == epoch)
        accepted = current and in_range
        if accepted:
            supply += amount
            memos += 1
            epoch = requested
        elif current and variant == "advance-on-overflow":
            epoch = requested
        trace.append(dict(amount=str(amount), requestedEpoch=requested, accepted=accepted,
                          supply=str(supply), epoch=epoch, memos=memos))
    return trace


def controls(rows, source, native):
    compare(rows, model(rows, "baseline"), "arithmetic")
    results = []
    for name, step, field, indices in (
        ("accept-stale", 2, "accepted", [0, 1]),
        ("advance-on-overflow", 4, "epoch", [0, 2, 3]),
    ):
        altered = model(rows, name)
        for boundary, actual in (("source", source), ("native", native)):
            try:
                compare(altered, actual, boundary)
            except Failure as error:
                report = error.report
                if (report["classification"], report.get("step"), report.get("field")) != (
                        "observation", step, field):
                    raise
            else:
                raise Failure("missing-counterexample", name)
        # The shorter policy trace drops only failed calls. Verify the
        # unchanged projection and the same first distinguishing event.
        reduced = [rows[i] for i in indices]
        compare(reduced, model(reduced, "baseline"), name)
        changed = model(reduced, name)
        if changed[:-1] != reduced[:-1] or changed[-1] != altered[step - 1]:
            raise Failure("reduction", name)
        results.append({"case": name, "firstStep": step, "field": field,
                        "alteredPolicy": changed[-1], "observed": native[step - 1],
                        "reducedPolicyTrace": reduced})
    compare(rows, [dict(reversed(list(row.items()))) for row in rows], "field-order")
    return results


def replay(scratch):
    data = POLICY.read_bytes()
    if hashlib.sha256(data).hexdigest() != PIN:
        raise Failure("policy-change", "fixture")
    policy = parse("fixture", data)
    env = os.environ.copy()
    run("build", ["lake", "build", "Noctium.Cli", "Noctium.Compiler",
                  "Noctium.Frontend", "Noctium.Semantics"], env)
    env["LEAN_PATH"] = str(scratch) + os.pathsep + run(
        "imports", ["lake", "env", "printenv", "LEAN_PATH"], env)
    for module in ("examples/openzeppelin/ConfidentialToken",
                   "proofs/ConfidentialTokenMintSupply", "proofs/ConfidentialTokenMintRunExamples"):
        output = scratch / (module + ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        run(module, ["lean", "-o", output, module + ".lean"], env)
    artifacts = scratch / "artifacts"
    run("emission", ["lean", "--run", "NoctiumMain.lean", "compile",
                     "examples/openzeppelin/ConfidentialToken.lean", "--target", PROFILE,
                     "--emit", "ledger", "--emit", "witness", "--output", artifacts], env)
    evidence = parse("binding", run("binding", ["python3", "-B",
        "scripts/proofs/check-confidential-token-mint.py", "--artifacts", artifacts], env))
    source = parse("source", run("source", ["lean", "--run", "scripts/proofs/MintSequence.lean"], env))
    env["NOCTIUM_MINT_ARTIFACTS"] = str(artifacts)
    output = run("native", ["python3", "-B", "scripts/proofs/run-native-assurance.py",
        "confidential_token", TEST, "--", "--ignored", "--exact", "--nocapture"], env)
    lines = [line for line in output.splitlines() if line.startswith("[{")]
    if len(lines) != 1:
        raise Failure("infrastructure", "native-output")
    native = parse("native", lines[0])
    compare_traces(policy["steps"], source, native)
    return {"status": "passed", "policySha256": PIN, "artifacts": evidence["sha256"],
            "publicTrace": policy, "controls": controls(policy["steps"], source, native),
            "scope": "public counters and acceptance only", "finalized": False}


if __name__ == "__main__":
    try:
        base = ROOT / "build/experiments"
        base.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=base, prefix="mint-sequence.") as scratch:
            report = replay(Path(scratch))
    except Failure as error:
        report = error.report
    except OSError:
        report = {"status": "failed", "classification": "infrastructure", "boundary": "filesystem"}
    print(json.dumps(report, indent=2, sort_keys=True))
    raise SystemExit(0 if report["status"] == "passed" else 1)
