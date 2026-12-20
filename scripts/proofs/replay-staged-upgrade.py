"""Run the same-schema staged verifier change on a new local Ledger 9 chain."""
import argparse
import hashlib
from itertools import combinations
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COUNTER = runpy.run_path(str(HERE / "replay-private-counter-finality.py"))
AUDIT = COUNTER["AUDIT"]
PINS = {
    "prior": "484d94ae9584473fa6cb5d4a0aee9fb440465ae7fca1c11e34ebc6c37826e621",
    "replacement": "d9418909f8ecc3a8e3550636904e21117f7783e9fe6ff6e7dc0e0e4ce9ae1597",
    "sibling": "bc142ba930c5ffade93f332e14520589da2bab166f26f8e12a5e6ec2cdd3ea6c",
}
K6 = "cf2ad6be7d0fedf5bec2aaa35f6be4aca33053d74268fdf5aa54fcb2891ea6df"
CASE = "localnet::tests::staged_upgrade::finalized_calls_survive_staged_replacement_and_lock"
CARGO = ["cargo", "+1.100.0", "test", "--locked", "--offline", "--manifest-path", "runtime/Cargo.toml",
         "--no-default-features", "--features", "zkir-321,localnet", "--lib", CASE]
EVENTS = ("Deploy", "Call", "Maintain", "Call", "Maintain")
RECORD = ROOT / "docs/development/sdk-staged-upgrade.json"
PIN = "99347e730d588c003f1e7d7c24be3cdbe82a873418d626e2880353e12563838e"


def require(ok, label):
    if not ok:
        raise ValueError("staged upgrade: " + label)


def validate(report):
    require(type(report) is dict and set(report) == {"start", "genesis", "releaseCredit", "pins", "receipts"}
            and report["releaseCredit"] is False and report["genesis"] == AUDIT["GENESIS"]
            and report["pins"] == PINS, "scope")
    previous = AUDIT["start_height"](report["start"])
    rows = report["receipts"]
    require(type(rows) is list and len(rows) == len(EVENTS), "receipt count")
    for event, row in zip(EVENTS, rows, strict=True):
        require(type(row) is dict and set(row) == AUDIT["FIELDS"] | {"contractStateHex", "contractStateBytes"},
                "receipt fields")
        text, size = row["contractStateHex"], row["contractStateBytes"]
        require(type(size) is int and 0 < size < 65536 and type(text) is str and len(text) == 2 * size, "state size")
        state = bytes.fromhex(text)
        require(text == state.hex(), "state bytes")
        AUDIT["validate_row"]({k: row[k] for k in AUDIT["FIELDS"]}, event, hashlib.sha256(state).hexdigest())
        require(row["contractAddress"] == rows[0]["contractAddress"] and int(row["height"]) > previous
                and {row["blockHash"], row["finalizedHash"]}.isdisjoint({AUDIT["GENESIS"], report["start"]["blockHash"]}),
                "address or order")
        previous = int(row["finalizedHeight"])
    for first, second in combinations(rows, 2):
        AUDIT["distinct_receipts"](first, second)
    return rows


def run(bundles, work):
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
    k6 = cache / "build/verified-params/ledger-9-zkir-321/bls_midnight_2p6"
    require(hashlib.sha256(k6.read_bytes()).hexdigest() == K6, "K6 parameters")
    (work / "params" / k6.name).symlink_to(k6.resolve(strict=True))
    output = work / "receipts.json"
    env = dict(os.environ, NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES=str(bundles),
               NOCTIUM_VERIFIER_MAINTENANCE_PINS=json.dumps(PINS), NOCTIUM_STAGED_UPGRADE_REPORT=str(output),
               NOCTIUM_STAGED_UPGRADE_CACHE=str(work / "params"), CARGO_NET_OFFLINE="true")
    subprocess.run([*CARGO, "--no-run"], cwd=ROOT, env=env, check=True, timeout=1200)
    with COUNTER["CHAIN"]["disposable_node"]("noctium-upgrade-", separate_relay_bridge=True) as endpoint:
        start = AUDIT["capture_start"](endpoint)
        env["NOCTIUM_STAGED_UPGRADE_NODE"] = endpoint
        result = subprocess.run([*CARGO, "--", "--ignored", "--nocapture", "--exact", "--format", "pretty", "--color", "never"],
                                cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, timeout=1200)
        require(result.returncode == 0 and result.stdout.splitlines().count(f"test {CASE} ... ok") == 1,
                "funded test failed or missing")
        report = {"start": start, "genesis": AUDIT["GENESIS"], "pins": PINS, "releaseCredit": False,
                  "receipts": json.loads(output.read_bytes(), object_pairs_hook=AUDIT["unique"])}
        COUNTER["check_chain"](validate(report), start)
    return report


def main():
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--live", type=Path, metavar="BUNDLE_PARENT")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        raw = RECORD.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == PIN, "record pin")
        rows = validate(json.loads(raw, object_pairs_hook=AUDIT["unique"]))
        result = {"releaseCredit": False, "liveLedgerRun": False, "recordSha256": PIN,
                  "heights": [row["height"] for row in rows]}
    else:
        with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments", prefix="upgrade.") as directory:
            result = run(args.live.resolve(strict=True), Path(directory))
    print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
