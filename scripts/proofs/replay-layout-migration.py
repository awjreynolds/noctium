#!/usr/bin/env python3
"""Migrate one contract's stored cells across a signed upgrade on a new local Ledger 9 chain."""
import argparse
import hashlib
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
COUNTER, AUDIT = STAGED["COUNTER"], STAGED["AUDIT"]
PINS = BUILD["PINS"]
MODULE = "localnet::tests::staged_upgrade::"
CASE = MODULE + "stored_layout_migrates_after_an_interrupted_upgrade"
UNIT = "proof::layout_migration::tests::"
EVENTS = ("Deploy", "Call", "Call", "Maintain", "Call", "Call", "Call", "Maintain", "Call")
# The upgrade, the migration call and the retirement keep their finalized extrinsics.
EXTRINSICS = {"upgrade": 3, "migration": 4, "retirement": 7}
REFUSALS = {
    "migrationBeforeUpgrade": "LayoutMismatch", "secondMigration": "LayoutMismatch",
    "priorCallAfterMigration": "LayoutMismatch", "latePriorTotalProof": "InvalidProof",
    "latePriorStoreProof": "VerifierKeyNotPresent",
}
INTERRUPTION = {
    "childExitCode": 42, "phaseAfterLostAcknowledgement": "Submitted",
    "refusals": {"priorCallBeforeMigration": "LayoutMismatch", "nextCallBeforeMigration": "LayoutMismatch",
                 "racingMigrationProof": "Transcript", "observationBeforeCommit": "UnresolvedAttempt"},
    "firstHostResumedFrom": "finalizedState",
}
RECORD = ROOT / "docs/development/sdk-layout-migration.json"
PIN = "6bdbcbbfad2e5d57be01ceff29b31d373fdda7d5964a6f7dd1d7ca9e05f5c246"


def require(ok, label):
    if not ok:
        raise ValueError("layout migration: " + label)


def same(value, expected):
    """Equal values of equal types. JSON true must not pass for 1."""
    return json.dumps(value, sort_keys=True) == json.dumps(expected, sort_keys=True)


def validate(report):
    fields = {"start", "genesis", "releaseCredit", "pins", "receipts", "refusals", "interruption", "extrinsics"}
    require(type(report) is dict and set(report) == fields and report["releaseCredit"] is False
            and report["genesis"] == AUDIT["GENESIS"] and same(report["pins"], PINS), "scope")
    rows = STAGED["validate_receipts"](report["start"], report["receipts"], EVENTS)
    require(same(report["refusals"], REFUSALS), "refusals")
    require(same(report["interruption"], INTERRUPTION), "interruption")
    extrinsics = report["extrinsics"]
    require(type(extrinsics) is dict and set(extrinsics) == set(EXTRINSICS), "extrinsics")
    for name, index in EXTRINSICS.items():
        require(type(extrinsics[name]) is str and extrinsics[name] == extrinsics[name].lower(), name + " extrinsic")
        raw = bytes.fromhex(extrinsics[name])
        require(hashlib.blake2b(raw, digest_size=32).hexdigest() == rows[index]["extrinsicHash"],
                name + " extrinsic")
    # Maintenance changes no data, so each upgrade differs from its predecessor only around it.
    states = [row["contractStateSha256"] for row in rows]
    require(states[1] == states[2] and states[4] == states[5]
            and len(set(states)) == len(states) - 2, "contract states")
    return rows


def read_extrinsic(row):
    block = AUDIT["rpc"]("chain_getBlock", ["0x" + row["blockHash"]])["block"]
    return AUDIT["binary"](block["extrinsics"][row["extrinsicIndex"]]).hex()


def environment(bundles, parameters):
    return dict(os.environ, NOCTIUM_LAYOUT_MIGRATION_BUNDLES=str(bundles),
                NOCTIUM_LAYOUT_MIGRATION_PINS=json.dumps(PINS), MIDNIGHT_PP=str(parameters),
                CARGO_NET_OFFLINE="true")


def cargo_test(name, env, *flags):
    return subprocess.run(
        [*STAGED["CARGO"], name, "--", "--ignored", "--format", "pretty", "--color", "never", *flags],
        cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, timeout=1200)


def run_unit(bundles):
    """Exercise every refusal with real proofs on an in-memory ledger."""
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    result = cargo_test(UNIT, environment(bundles, cache / "build/verified-params/ledger-9-zkir-321"))
    require(result.returncode == 0 and "14 passed; 0 failed" in result.stdout, "unit tests:\n" + result.stdout)
    return {"liveLedgerRun": False, "unitTests": 14}


def run_live(bundles, work):
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
    for name, pin in BUILD["PARAMETERS"].items():
        source = cache / "build/verified-params/ledger-9-zkir-321" / name
        require(hashlib.sha256(source.read_bytes()).hexdigest() == pin, name)
        if not (work / "params" / name).exists():
            (work / "params" / name).symlink_to(source.resolve(strict=True))
    output, journal = work / "receipts.json", work / "journal"
    journal.mkdir(mode=0o700)
    env = environment(bundles, work / "params")
    env.update(NOCTIUM_STAGED_UPGRADE_REPORT=str(output), NOCTIUM_STAGED_UPGRADE_JOURNAL=str(journal),
               NOCTIUM_STAGED_UPGRADE_CACHE=str(work / "params"))
    subprocess.run([*STAGED["CARGO"], CASE, "--no-run"], cwd=ROOT, env=env, check=True, timeout=1200)
    with COUNTER["CHAIN"]["disposable_node"]("noctium-layout-", separate_relay_bridge=True) as endpoint:
        start = AUDIT["capture_start"](endpoint)
        env.update(NOCTIUM_STAGED_UPGRADE_NODE=endpoint, NOCTIUM_STAGED_UPGRADE_START=start["height"])
        result = cargo_test(CASE, env, "--exact", "--nocapture")
        require(result.returncode == 0 and result.stdout.splitlines().count(f"test {CASE} ... ok") == 1,
                "funded test failed or missing:\n" + result.stdout)
        data = json.loads(output.read_bytes(), object_pairs_hook=AUDIT["unique"])
        extrinsics = {name: read_extrinsic(data["receipts"][index]) for name, index in EXTRINSICS.items()}
        report = {"start": start, "genesis": AUDIT["GENESIS"], "pins": PINS, "releaseCredit": False,
                  "extrinsics": extrinsics, **data}
        COUNTER["check_chain"](validate(report), start)
    return report


def check_record(raw, pin):
    require(hashlib.sha256(raw).hexdigest() == pin, "record pin")
    rows = validate(json.loads(raw, object_pairs_hook=AUDIT["unique"]))
    return {"releaseCredit": False, "liveLedgerRun": False, "recordSha256": pin,
            "heights": [row["height"] for row in rows]}


def main():
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--live", type=Path, metavar="BUNDLE_PARENT")
    modes.add_argument("--unit", type=Path, metavar="BUNDLE_PARENT")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        result = check_record(RECORD.read_bytes(), PIN)
    elif args.unit:
        result = run_unit(args.unit.resolve(strict=True))
    else:
        with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments", prefix="layout.") as directory:
            result = run_live(args.live.resolve(strict=True), Path(directory))
    print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
