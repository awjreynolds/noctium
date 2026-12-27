#!/usr/bin/env python3
"""Replay two calls to three freshly compiled PrivateClaim variants.

Run after lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Claim.
Requires the locked offline Cargo dependencies for ZKIR. No ledger or wallet.
"""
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
SOURCE = Path("examples/PrivateClaim.lean")
PROFILE = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
FIXTURE = ROOT / "tests/fixtures/private-claim-replay.json"
SOURCE_PIN = "4dce149a260071015fea1e9fd00cba3c167ef465b90f0eea585ee43105dd39d2"
PROFILE_PIN = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
FIXTURE_PIN = "779e88b169ec3b9fbcfb32e52a9ec8432eac91ca2d19560c74b3af9aebe51bdc"
BASELINE = {
    "impact.json": "10687203246deb3a9ecbcdd0260094edd0b717c62d4061da08f5611d606b6a65",
    "zkir": "5eff684bae68dafcd4cee2037e1368c39e84e1f7af3d40188d4bb14226b59eb2",
}


class Failure(Exception):
    def __init__(self, classification, boundary, **details):
        self.report = {"status": "failed", "classification": classification,
                       "boundary": boundary, **details}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(boundary, args, cwd=ROOT, env=None):
    try:
        return subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True,
                              timeout=600, check=True).stdout.strip()
    except (OSError, subprocess.SubprocessError, UnicodeError) as error:
        # External diagnostics might contain raw witness or state material.
        raise Failure("infrastructure", boundary) from error


def trace(boundary, text):
    try:
        rows = json.loads(text)
    except ValueError as error:
        raise Failure("infrastructure", boundary, field="json") from error
    if not isinstance(rows, list) or len(rows) != 2:
        raise Failure("infrastructure", boundary, field="length")
    for step, row in enumerate(rows, 1):
        if (not isinstance(row, dict) or set(row) != {"accepted", "spent"}
                or not all(type(value) is bool for value in row.values())):
            raise Failure("infrastructure", boundary, field="schema", step=step)
    return rows


def compare(policy, source, native, name):
    difference = None
    for step, (expected, lean, runtime) in enumerate(zip(policy, source, native), 1):
        for field in ("accepted", "spent"):
            if lean[field] != runtime[field]:
                raise Failure("source-native-difference", name, step=step, field=field,
                              source=lean[field], native=runtime[field])
            if expected[field] != lean[field] and difference is None:
                difference = dict(step=step, field=field, expected=expected[field], observed=lean[field])
    return difference


def replay(directory, source, imports, policy):
    name = directory.name
    (directory / SOURCE).parent.mkdir(parents=True)
    (directory / SOURCE).write_bytes(source)
    env = dict(os.environ, LEAN_PATH=str(directory) + os.pathsep + imports)
    run(name + "/import", ["lean", "-o", SOURCE.with_suffix(".olean"), SOURCE], directory, env)
    lean = trace(name + "/source", run(name + "/source", ["lean", "--run",
        ROOT / "scripts/proofs/PrivateClaimReplay.lean", FIXTURE], directory, env))
    run(name + "/emission", ["lean", "--run", ROOT / "NoctiumMain.lean",
        "compile", SOURCE, "--target", PROFILE, "--emit", "ledger", "--output", "emitted"],
        directory, env)
    emitted = directory / "emitted"
    pins = {suffix: sha((emitted / ("PrivateClaim.claim." + suffix)).read_bytes())
            for suffix in BASELINE}
    if name == "baseline" and pins != BASELINE:
        raise Failure("artifact-change", name)
    if name != "baseline" and any(pins[key] == BASELINE[key] for key in BASELINE):
        raise Failure("unchanged-artifact", name)
    native = trace(name + "/native", run(name + "/native", ["cargo", "+1.100.0",
        "run", "--offline", "--locked", "--manifest-path", "runtime/Cargo.toml",
        "--example", "private_claim_replay", "--", emitted]))
    difference = compare(policy, lean, native, name)
    return {"sourceSha256": sha(source), "artifactSha256": pins, "matchedTrace": lean,
            "firstPolicyDifference": difference}


def check(scratch):
    source = (ROOT / SOURCE).read_bytes()
    fixture = FIXTURE.read_bytes()
    if sha(fixture) != FIXTURE_PIN:
        raise Failure("policy-change", "fixture")
    if sha(source) != SOURCE_PIN or sha(PROFILE.read_bytes()) != PROFILE_PIN:
        raise Failure("identity-change", "source-or-profile")
    policy = json.loads(fixture)["repeatedClaim"]
    imports = run("imports", ["lake", "env", "printenv", "LEAN_PATH"])
    results = {}
    for name, before, after in (
        ("baseline", None, None),
        ("symmetric-root", b"eq(storedRoot, root)", b"eq(root, storedRoot)"),
        ("missing-absence-check", b'    assert missing(spent[nullifier]), "nullifier already spent"\n', b""),
    ):
        if before and source.count(before) != 1:
            raise Failure("infrastructure", name, field="mutation-site")
        candidate = source.replace(before, after, 1) if before else source
        result = replay(scratch / name, candidate, imports, policy)
        difference = result["firstPolicyDifference"]
        if name == "missing-absence-check":
            if difference != dict(step=2, field="accepted", expected=False, observed=True):
                raise Failure("missing-counterexample", name, observed=difference)
        elif difference:
            raise Failure("policy-difference", name, **difference)
        results[name] = result
    return {"status": "passed", "operation": "PrivateClaim.claim", "fixtureSha256": FIXTURE_PIN,
            "profileSha256": PROFILE_PIN, "cases": results, "finalized": False,
            "scope": "synthetic two-call source execution with a fixed hash table and native Impact/ZKIR checking"}


if __name__ == "__main__":
    try:
        base = ROOT / "build/experiments"
        base.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="private-claim-replay.", dir=base) as directory:
            report = check(Path(directory))
    except Failure as error:
        report = error.report
    except OSError:
        report = {"status": "failed", "classification": "infrastructure", "boundary": "filesystem"}
    print(json.dumps(report, indent=2, sort_keys=True))
    raise SystemExit(0 if report["status"] == "passed" else 1)
