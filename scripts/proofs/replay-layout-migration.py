#!/usr/bin/env python3
"""Migrate one contract's stored cells across a signed upgrade on a new local Ledger 9 chain."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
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
COMPETITION = MODULE + "an_owner_finishes_a_migration_that_a_stranger_races"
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
LANDING = {"height", "blockHash", "extrinsicIndex", "extrinsicHash", "transactionId", "events"}
# What a second funded wallet did to the owner's three transactions on another contract.
RACES = {
    "upgrade": {"outcome": "Included"},
    "migration": {"beforeExpiry": "UnresolvedAttempt", "outcome": "Absent"},
    "increase": {"outcome": "Included", "outcomeAfterExpiry": "Included"},
}
LANDINGS = {
    ("upgrade", "stranger"): ["ContractMaintain", "TxApplied"],
    ("upgrade", "owner"): ["TxPartialSuccess"],
    ("migration", "stranger"): ["ContractCall", "TxApplied"],
    ("increase", "merged"): ["ContractCall", "TxApplied"],
}
# The owner's transactions that never landed under their own transaction ID.
OWNED = {"migration": {"ownerTransactionId"}, "increase": {"ownerTransactionId", "ownerIntentId"}}
COMPETING_EXTRINSICS = {
    "copiedUpgrade": ("upgrade", "stranger"), "ownerUpgrade": ("upgrade", "owner"),
    "mergedIncrease": ("increase", "merged"),
}
RECORD = ROOT / "docs/development/sdk-layout-migration.json"
PIN = "d4d628e4b4a5998b1a4314578360832acfe21685cdbb5b8540c56914df676daf"


def require(ok, label):
    if not ok:
        raise ValueError("layout migration: " + label)


def same(value, expected):
    """Equal values of equal types. JSON true must not pass for 1."""
    return json.dumps(value, sort_keys=True) == json.dumps(expected, sort_keys=True)


def is_digest(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{64}", value) is not None


def check_extrinsics(extrinsics, hashes):
    """Each retained extrinsic must hash to the value in its receipt."""
    require(type(extrinsics) is dict and set(extrinsics) == set(hashes), "extrinsics")
    for name, expected in hashes.items():
        require(type(extrinsics[name]) is str and extrinsics[name] == extrinsics[name].lower(), name + " extrinsic")
        raw = bytes.fromhex(extrinsics[name])
        require(hashlib.blake2b(raw, digest_size=32).hexdigest() == expected, name + " extrinsic")


def validate_competition(competition, rows):
    """Check the owner's and the stranger's transactions on the second contract, in block order."""
    require(type(competition) is dict and set(competition) == {*RACES, "retirement", "extrinsics"}, "competition")
    ids = {row["transactionId"] for row in rows}
    for name, facts in RACES.items():
        race = competition[name]
        landings = {role for kind, role in LANDINGS if kind == name}
        owned = OWNED.get(name, set())
        require(type(race) is dict and set(race) == {*facts, *landings, *owned}
                and same({key: race[key] for key in facts}, facts)
                and all(is_digest(race[key]) for key in owned), name + " race")
        if owned:
            require(race["ownerTransactionId"] not in ids, name + " race")
            ids.add(race["ownerTransactionId"])
    position = (int(rows[-1]["finalizedHeight"]), 0)
    for (name, role), events in LANDINGS.items():
        row = competition[name][role]
        require(type(row) is dict and set(row) == LANDING and same(row["events"], events)
                and all(is_digest(row[key]) for key in ("blockHash", "extrinsicHash", "transactionId"))
                and type(row["extrinsicIndex"]) is int and type(row["height"]) is str, f"{name} {role}")
        after = (AUDIT["number"](row["height"]), row["extrinsicIndex"])
        require(after > position and row["transactionId"] not in ids, f"{name} {role} order")
        ids.add(row["transactionId"])
        position = after
    retirement = STAGED["validate_receipts"](
        {"height": str(position[0]), "blockHash": competition["increase"]["merged"]["blockHash"]},
        [competition["retirement"]], ("Maintain",))[0]
    require(retirement["transactionId"] not in ids
            and retirement["contractAddress"] != rows[0]["contractAddress"], "competing retirement")
    check_extrinsics(competition["extrinsics"], {
        name: competition[race][role]["extrinsicHash"] for name, (race, role) in COMPETING_EXTRINSICS.items()})


def validate(report):
    fields = {"start", "genesis", "releaseCredit", "pins", "receipts", "refusals", "interruption",
              "extrinsics", "competition"}
    require(type(report) is dict and set(report) == fields and report["releaseCredit"] is False
            and report["genesis"] == AUDIT["GENESIS"] and same(report["pins"], PINS), "scope")
    rows = STAGED["validate_receipts"](report["start"], report["receipts"], EVENTS)
    require(same(report["refusals"], REFUSALS), "refusals")
    require(same(report["interruption"], INTERRUPTION), "interruption")
    check_extrinsics(report["extrinsics"], {name: rows[i]["extrinsicHash"] for name, i in EXTRINSICS.items()})
    # Maintenance changes no data, so each upgrade differs from its predecessor only around it.
    states = [row["contractStateSha256"] for row in rows]
    require(states[1] == states[2] and states[4] == states[5]
            and len(set(states)) == len(states) - 2, "contract states")
    validate_competition(report["competition"], rows)
    return rows


def read_extrinsic(row):
    block = AUDIT["rpc"]("chain_getBlock", ["0x" + row["blockHash"]])["block"]
    return AUDIT["binary"](block["extrinsics"][row["extrinsicIndex"]]).hex()


def environment(bundles, parameters, pins):
    return dict(os.environ, NOCTIUM_LAYOUT_MIGRATION_BUNDLES=str(bundles),
                NOCTIUM_LAYOUT_MIGRATION_PINS=json.dumps(pins), MIDNIGHT_PP=str(parameters),
                CARGO_NET_OFFLINE="true")


def check_competition_chain(competition, start):
    """Compare every competing transaction with the finalized chain before the node is removed."""
    COUNTER["check_chain"]([competition["retirement"]], start)
    for name, role in LANDINGS:
        row = competition[name][role]
        require(AUDIT["rpc"]("chain_getBlockHash", [int(row["height"])]) == "0x" + row["blockHash"],
                f"{name} {role} block")
        raw = bytes.fromhex(read_extrinsic(row))
        require(hashlib.blake2b(raw, digest_size=32).hexdigest() == row["extrinsicHash"],
                f"{name} {role} inclusion")


def cargo_test(name, env, *flags):
    return subprocess.run(
        [*STAGED["CARGO"], name, "--", "--ignored", "--format", "pretty", "--color", "never", *flags],
        cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, timeout=1200)


def run_unit(bundles):
    """Exercise every refusal with real proofs on an in-memory ledger."""
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    parameters = cache / "build/verified-params/ledger-9-zkir-321"
    result = cargo_test(UNIT, environment(bundles, parameters, BUILD["ALL_PINS"]))
    require(result.returncode == 0 and "19 passed; 0 failed" in result.stdout, "unit tests:\n" + result.stdout)
    return {"liveLedgerRun": False, "unitTests": 19}


def run_case(case, env, work, endpoint, height):
    """Run one funded test with its own journal and read the report that it wrote."""
    name = case.rsplit("::", 1)[1]
    output, journal = work / f"{name}.json", work / f"{name}.journal"
    journal.mkdir(mode=0o700)
    env = dict(env, NOCTIUM_STAGED_UPGRADE_REPORT=str(output), NOCTIUM_STAGED_UPGRADE_JOURNAL=str(journal),
               NOCTIUM_STAGED_UPGRADE_NODE=endpoint, NOCTIUM_STAGED_UPGRADE_START=height)
    result = cargo_test(case, env, "--exact", "--nocapture")
    require(result.returncode == 0 and result.stdout.splitlines().count(f"test {case} ... ok") == 1,
            "funded test failed or missing:\n" + result.stdout)
    return json.loads(output.read_bytes(), object_pairs_hook=AUDIT["unique"])


def run_live(bundles, work):
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
    for name, pin in BUILD["PARAMETERS"].items():
        source = cache / "build/verified-params/ledger-9-zkir-321" / name
        require(hashlib.sha256(source.read_bytes()).hexdigest() == pin, name)
        if not (work / "params" / name).exists():
            (work / "params" / name).symlink_to(source.resolve(strict=True))
    env = environment(bundles, work / "params", PINS)
    env.update(NOCTIUM_STAGED_UPGRADE_CACHE=str(work / "params"))
    subprocess.run([*STAGED["CARGO"], CASE, "--no-run"], cwd=ROOT, env=env, check=True, timeout=1200)
    with COUNTER["CHAIN"]["disposable_node"]("noctium-layout-", separate_relay_bridge=True) as endpoint:
        start = AUDIT["capture_start"](endpoint)
        data = run_case(CASE, env, work, endpoint, start["height"])
        extrinsics = {name: read_extrinsic(data["receipts"][index]) for name, index in EXTRINSICS.items()}
        competition = run_case(COMPETITION, env, work, endpoint, start["height"])
        competition["extrinsics"] = {
            name: read_extrinsic(competition[race][role]) for name, (race, role) in COMPETING_EXTRINSICS.items()}
        report = {"start": start, "genesis": AUDIT["GENESIS"], "pins": PINS, "releaseCredit": False,
                  "extrinsics": extrinsics, "competition": competition, **data}
        COUNTER["check_chain"](validate(report), start)
        check_competition_chain(competition, start)
    return report


def check_record(raw, pin):
    require(hashlib.sha256(raw).hexdigest() == pin, "record pin")
    rows = validate(json.loads(raw, object_pairs_hook=AUDIT["unique"]))
    return {"releaseCredit": False, "liveLedgerRun": False, "recordSha256": pin,
            "heights": [row["height"] for row in rows], "competingTransactions": len(LANDINGS) + 1}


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
