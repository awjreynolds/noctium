#!/usr/bin/env python3
"""Migrate one contract's stored cells across a signed upgrade on a new local Ledger 10 chain."""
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
IDENTITY = runpy.run_path(str(HERE.parent / "compiler_identity.py"))
is_digest = IDENTITY["is_digest"]
COUNTER, AUDIT = STAGED["COUNTER"], STAGED["AUDIT"]
PINS = BUILD["PINS"]
PREVIOUS_RECEIPT = "f8935cebfec40382f400d04154fb6dc0b771fcbd2ec8115496cc52c4c59bdccb"
RETAINED_PINS = {
    "prior-store": "e9f6d555b4df2ad646caf6d5999f2b9fb6c6817650096f054bdafaa38b7172cf",
    "prior-total": "337019422e6a08a310844e8232b5fed0f69663ba2ace0578ac88b6a72d58a6a0",
    "migration-migrate": "778abb7724f3b0f25f861e0ca573a88a9a73035816dfe7ba51e53881d948c8d9",
    "next-increase": "27880642ecb82f344228f1ef5290baf473e2ad5c6c345d1aa02cdf27b0e7964e",
    "next-total": "2f733a88876ae69f4be9019da8330fe75e26225143d5a7360ad7427589eb5079",
}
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
SUITES = ROOT / "docs/compatibility/runtime-suites.json"
RECORD = ROOT / "docs/development/sdk-layout-migration.json"
TRIAL = False
PIN = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("layout-migration")["sdk-layout-migration"]


def require(ok, label):
    if not ok:
        raise ValueError("layout migration: " + label)


def same(value, expected):
    """Equal values of equal types. JSON true must not pass for 1."""
    return json.dumps(value, sort_keys=True) == json.dumps(expected, sort_keys=True)


def compiler_of(manifests, pins):
    """Return the one compiler digest that all pinned bundle manifests name."""
    require(type(manifests) is dict and set(manifests) == set(pins), "bundle manifests")
    for name, pin in pins.items():
        text = manifests[name]
        require(type(text) is str and hashlib.sha256(text.encode()).hexdigest() == pin,
                name + " manifest")
    return IDENTITY["manifest_compiler"]({
        name: json.loads(text, object_pairs_hook=AUDIT["unique"])
        for name, text in manifests.items()})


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


def committed_code():
    """Name the commit that a live run uses. A run on changed files has no such name."""
    def git(*arguments):
        return subprocess.run(["git", *arguments], cwd=ROOT, check=True, text=True,
                              stdout=subprocess.PIPE, timeout=60).stdout.strip()
    changed = git("status", "--porcelain", "--untracked-files=normal")
    require(not changed, "commit these files before a live run: " + changed)
    return git("rev-parse", "HEAD")


def validate(report, *, retained=False):
    expected = RETAINED_PINS if retained else PINS
    require(type(report) is dict, "scope")
    IDENTITY["check_compiler"](report, compiler_of(report.get("manifests"), expected))
    fields = {"code", "compilerDigest", "manifests", "trial", "start", "genesis",
              "releaseCredit", "pins", "receipts", "refusals", "interruption",
              "extrinsics", "competition"}
    require(set(report) == fields and report["releaseCredit"] is False
            and report["trial"] is TRIAL and type(report["code"]) is str
            and re.fullmatch("[0-9a-f]{40}", report["code"]) is not None
            and report["genesis"] == AUDIT["GENESIS"] and same(report["pins"], expected), "scope")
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


def listed_unit_tests():
    """Return the unit tests that the suite list names."""
    groups = json.loads(SUITES.read_text())["suites"]["--lib"]
    return {name for group in groups for name in group.get("only", ()) if name.startswith(UNIT)}


def check_unit_run(output, listed):
    """Every listed test must have passed, and no other one may have run."""
    passed = set(re.findall(r"^test (\S+) \.\.\. ok$", output, re.MULTILINE))
    lost, new = sorted(listed - passed), sorted(passed - listed)
    require(listed and not lost, "tests that did not pass: " + ", ".join(lost))
    require(not new, f"tests missing from {SUITES.name}: " + ", ".join(new))
    return len(passed)


def run_unit(bundles):
    """Exercise every refusal with real proofs on an in-memory ledger."""
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    parameters = cache / "build/verified-params"
    result = cargo_test(UNIT, environment(bundles, parameters, BUILD["ALL_PINS"]))
    require(result.returncode == 0, "unit tests:\n" + result.stdout)
    return {"liveLedgerRun": False, "unitTests": check_unit_run(result.stdout, listed_unit_tests())}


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
    code = committed_code()
    manifests = {name: (bundles / name / "manifest.json").read_bytes().decode() for name in PINS}
    compiler = IDENTITY["bundled_compiler"](ROOT, {name: bundles / name for name in PINS})
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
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
        report = {"code": code, "compilerDigest": compiler, "manifests": manifests,
                  "trial": TRIAL, "releaseCredit": False,
                  "start": start, "genesis": AUDIT["GENESIS"], "pins": PINS,
                  "extrinsics": extrinsics, "competition": competition, **data}
        COUNTER["check_chain"](validate(report), start)
        check_competition_chain(competition, start)
    return report


def check_record(raw, pin):
    require(hashlib.sha256(raw).hexdigest() == pin, "record pin")
    report = json.loads(raw, object_pairs_hook=AUDIT["unique"])
    rows = validate(report, retained=pin == PREVIOUS_RECEIPT)
    return {"releaseCredit": False, "liveLedgerRun": False, "recordSha256": pin,
            "code": report["code"], "compilerDigest": report["compilerDigest"],
            "trial": report["trial"],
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
