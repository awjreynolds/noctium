#!/usr/bin/env python3
"""Settle two PrivateStateCounter calls after losing both submission acknowledgements."""
import argparse
import hashlib
import json
from itertools import combinations
import os
from pathlib import Path
import runpy
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
USE_CHECKOUT_TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]
GUARDED = runpy.run_path(str(HERE / "replay-guarded-witness-finality.py"))
CHAIN = GUARDED["BOUNDED"]
FUNDS = GUARDED["ESCROW"]
AUDIT = runpy.run_path(str(HERE / "check-sdk-scalar-finality.py"))
IDENTITY = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))
MARKER = "NOCTIUM_COUNTER_FINALITY="
CASE = "counter::counter_finality"
CARGO = GUARDED["CARGO"]
PINS = {
    "entrypoint": "NoctiumExamples.PrivateStateCounter.advance",
    "genesis": AUDIT["GENESIS"],
    "parametersSha256": AUDIT["SRS"],
    "circuitSha256": "1a986239b61917a138bcc2b73cc1afb1d39017a0dbf2cc2f342e181a49998d44",
    "impactSha256": "b27e254a8810b53b8000fe000525b4db00ac5a415b2887cba7095779f1f29653",
    "witnessControlSha256": "3f68b4637e4246c0db2ce2d9f86e7d7d9d2070c43ef27a6d99b7cda01a9c4671",
}


# Canonical deployed count values zero, one and two, in transaction order.
STATES = (
    "89cff1d78673826a74cbe1373380e4a3dd678786071333579b95f3af92fb77f2",
    "3cbfa3dad7b91636cd5ebb462e74b3a52bec4b67673c3be2d6ef7d57f9aaf82f",
    "49554aa7d03bf4e1fc7e603e1c2c146895a9b4afb6e090ab8d20966cd985c12f",
)


def require(ok, stage):
    if not ok:
        raise ValueError("unexpected counter " + stage)


digest = IDENTITY["is_digest"]


def validate(report, manifest):
    require(type(report) is dict, "operation")
    IDENTITY["check_compiler"](report)
    require(report.keys() == PINS.keys() | {"compilerDigest", "manifestSha256", "deployment", "calls"}
            and all(report[k] == v for k, v in PINS.items()), "operation")
    require(digest(manifest) and report["manifestSha256"] == manifest, "bundle")
    calls = report["calls"]
    require(type(calls) is list and len(calls) == 2, "call count")
    rows = [report["deployment"]]
    for number, call in enumerate(calls, 1):
        require(type(call) is dict and set(call) == {"receipt", "expected", "privateRevision", "recovery"}
                and call["expected"] == str(number) and call["privateRevision"] == f"r{number+1}", "effects")
        rows.append(call["receipt"])
    for index, row in enumerate(rows):
        require(type(row) is dict and set(row) == AUDIT["FIELDS"] | {"intentId", "contractStateBytes"}
                and digest(row["intentId"]) and type(row["contractStateBytes"]) is int
                and row["contractStateBytes"] == 1488, "receipt")
        AUDIT["validate_row"]({k: row[k] for k in AUDIT["FIELDS"]}, "Call" if index else "Deploy",
                              STATES[index])
        if index:
            require(row["contractAddress"] == rows[0]["contractAddress"]
                    and int(rows[index-1]["finalizedHeight"]) < int(row["height"]), "call order")
            recovery = calls[index-1]["recovery"]
            require(type(recovery) is dict and recovery == {
                "boundary": "clientDroppedBeforeSubmitAck", "broadcasts": 1, "journalReloaded": True,
                "submittedSha256": row["transactionId"], "recoveredSha256": row["transactionId"],
            } and type(recovery["broadcasts"]) is int and recovery["journalReloaded"] is True, "recovery")
    for first, second in combinations(rows, 2):
        AUDIT["distinct_receipts"](first, second)
        require(first["intentId"] != second["intentId"], "repeated intent")
    return rows


def check_chain(rows, start):
    rpc = AUDIT["rpc"]
    tip, _ = AUDIT["finalized_tip"]()
    require(int(start["height"]) < int(rows[0]["height"]) and
            rpc("chain_getBlockHash", [int(start["height"])]) == "0x" + start["blockHash"], "starting head")
    for row in rows:
        require(int(row["finalizedHeight"]) <= tip, "future receipt")
        for height, block in (("height", "blockHash"), ("finalizedHeight", "finalizedHash")):
            block_hash = "0x" + row[block]
            require(rpc("chain_getBlockHash", [int(row[height])]) == block_hash, "canonical block")
            state = AUDIT["binary"](rpc("midnight_contractState", [row["contractAddress"], block_hash]))
            require(len(state) == row["contractStateBytes"]
                    and hashlib.sha256(state).hexdigest() == row["contractStateSha256"], "ledger state")
        block = rpc("chain_getBlock", ["0x" + row["blockHash"]])["block"]
        require(AUDIT["height"](block["header"]) == int(row["height"]), "inclusion height")
        matches = [i for i, raw in enumerate(block["extrinsics"])
                   if hashlib.blake2b(AUDIT["binary"](raw), digest_size=32).hexdigest() == row["extrinsicHash"]]
        require(matches == [row["extrinsicIndex"]], "extrinsic inclusion")


def prepare(work, env):
    cache = Path(env.get("NOCTIUM_CHECKOUT", ROOT))
    USE_CHECKOUT_TARGET(ROOT, env)
    FUNDS["prepare_parameters"](work, cache=cache)
    bundle = work / "bundle"
    subprocess.run(["bash", str(HERE / "build-private-counter-bundle.sh"), str(bundle)],
                   cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE, timeout=1200)
    compiler = IDENTITY["bundled_compiler"](ROOT, {"counter": bundle})
    journal = work / "journal"
    journal.mkdir(mode=0o700)
    env.update(NOCTIUM_TYPED_WITNESS_BUNDLE=str(bundle),
               NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256=FUNDS["digest"](bundle / "manifest.json"),
               NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE=str(work / "params"),
               NOCTIUM_TYPED_WITNESS_JOURNAL=str(journal))
    subprocess.run([*CARGO, "--no-run"], cwd=ROOT, env=env, check=True, timeout=1200)
    return compiler


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    env = dict(os.environ, CARGO_NET_OFFLINE="true")
    base = ROOT / "build/experiments"
    base.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="counter-finality.") as directory:
        compiler = prepare(Path(directory), env)
        if args.preflight:
            return
        with CHAIN["disposable_node"]("noctium-counter-") as url:
            env["NOCTIUM_TYPED_WITNESS_NODE"] = url
            start = AUDIT["capture_start"](url)
            run = subprocess.run([*CARGO, CASE, "--", "--ignored", "--exact", "--nocapture"],
                                 cwd=ROOT, env=env, check=True, text=True, stdout=subprocess.PIPE, timeout=1200)
            require(run.stdout.splitlines().count(f"test {CASE} ... ok") == 1, "counter test selection")
            [raw] = [line.removeprefix(MARKER) for line in run.stdout.splitlines() if line.startswith(MARKER)]
            report = json.loads(raw, object_pairs_hook=AUDIT["unique"])
            report["compilerDigest"] = compiler
            rows = validate(report, env["NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256"])
            check_chain(rows, start)
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, GUARDED["terminate"])
    main()
