#!/usr/bin/env python3
"""Prove and settle both GuardedWitness.claim branches on a disposable development node."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import signal
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BOUNDED = runpy.run_path(str(Path(__file__).with_name("replay-bounded-scalars-finality.py")))
ESCROW = runpy.run_path(str(Path(__file__).with_name("replay-eligibility-escrow-funded.py")))
strict_json = runpy.run_path(str(Path(__file__).with_name("check-source-operation-artifacts.py")))["strict_json"]
MARKER = "NOCTIUM_GUARDED_FINALITY="
CASE = "guarded::guarded_claim_finality"
CARGO = ["cargo", "+1.100.0", "test", "--locked", "--offline",
         "--manifest-path", "runtime/Cargo.toml", "--no-default-features",
         "--features", "localnet,zkir-321", "--test", "typed_witness_localnet"]


def prepare(work, env):
    # Share the pinned funding and dust files through scratch-only links.
    ESCROW["prepare_parameters"](work)
    params = work / "params"
    srs = BOUNDED["CACHE"] / "build/verified-params/ledger-9-zkir-321/bls_midnight_2p7"
    if ESCROW["digest"](srs) != BOUNDED["PINS"]["srsSha256"]:
        raise RuntimeError("guarded witness K7 parameter digest mismatch")
    (params / srs.name).symlink_to(srs.resolve(strict=True))

    bundle = work / "bundle"
    journal = work / "journal"
    journal.mkdir(mode=0o700)
    generated = subprocess.run(
        ["bash", "scripts/proofs/replay-guarded-witness-comparison.sh",
         "--with-proofs", "--bundle-dir", str(bundle)],
        cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE, timeout=1200)
    comparison = strict_json(generated.stdout, "guarded comparison")
    manifest = ESCROW["digest"](bundle / "manifest.json")
    if (comparison.get("operation") != "GuardedWitness.claim"
            or comparison.get("proofsGenerated") is not True
            or comparison.get("nativeProofs", {}).get("bundleManifestSha256") != manifest):
        raise RuntimeError("guarded comparison did not prove this bundle")
    env.update(NOCTIUM_TYPED_WITNESS_BUNDLE=str(bundle),
               NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256=manifest,
               NOCTIUM_TYPED_WITNESS_JOURNAL=str(journal),
               NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE=str(params))
    # Finish compilation before the development chain starts advancing.
    subprocess.run([*CARGO, "--no-run"], cwd=ROOT, env=env, check=True,
                   stdout=subprocess.PIPE, timeout=1200)


def hash_field(row, key):
    value = row.get(key)
    if not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value):
        raise RuntimeError(f"invalid guarded receipt {key}")
    return value


def height_field(row, key):
    value = row.get(key)
    if not isinstance(value, str) or not re.fullmatch("[1-9][0-9]{0,19}", value):
        raise RuntimeError(f"invalid guarded receipt {key}")
    return int(value)


def check_chain(deployment, calls):
    if not isinstance(deployment, dict):
        raise RuntimeError("expected one guarded witness deployment receipt")
    address = hash_field(deployment, "contractAddress")
    rpc = BOUNDED["rpc"]
    head = rpc("chain_getFinalizedHead")
    tip = int(rpc("chain_getHeader", [head])["number"], 16)
    transactions = set()
    previous = 0
    for event, row in (("Deploy", deployment), ("Call", calls[0].get("receipt")),
                       ("Call", calls[1].get("receipt"))):
        if (not isinstance(row, dict) or row.get("event") != event
                or row.get("contractAddress") != address or "outcome" in row):
            raise RuntimeError(f"unexpected guarded witness {event} receipt")
        transaction = hash_field(row, "transactionId")
        if transaction in transactions:
            raise RuntimeError("repeated guarded witness transaction")
        transactions.add(transaction)
        height = height_field(row, "height")
        finalized = height_field(row, "finalizedHeight")
        if not previous < height <= finalized <= tip:
            raise RuntimeError("guarded witness receipts were not finalized in sequence")
        block = rpc("chain_getBlockHash", [height])
        final_block = block if finalized == height else rpc("chain_getBlockHash", [finalized])
        if (block != "0x" + hash_field(row, "blockHash")
                or final_block != "0x" + hash_field(row, "finalizedHash")):
            raise RuntimeError("guarded witness receipt differs from the finalized chain")
        previous = finalized


def receipt(output, manifest):
    rows = [line.removeprefix(MARKER) for line in output.splitlines() if line.startswith(MARKER)]
    if len(rows) != 1:
        raise RuntimeError("expected exactly one guarded witness finality report")
    report = strict_json(rows[0].encode(), "guarded finality")
    if report.get("manifestSha256") != manifest:
        raise RuntimeError("guarded witness manifest mismatch")
    if (report.get("entrypoint") != "GuardedWitness.claim"
            or report.get("genesis") != BOUNDED["GENESIS"]
            or report.get("parametersSha256") != BOUNDED["PINS"]["srsSha256"]):
        raise RuntimeError("guarded witness operation, chain or parameter mismatch")
    calls = report.get("calls")
    if not isinstance(calls, list) or len(calls) != 2 or any(not isinstance(c, dict) for c in calls):
        raise RuntimeError("expected two guarded witness call receipts")
    for call, expected in zip(calls, [("7", "r2"), ("0", "r3")], strict=True):
        if (call.get("expected"), call.get("privateRevision")) != expected:
            raise RuntimeError("unexpected guarded witness value or journal revision")
    check_chain(report.get("deployment"), calls)
    return report


def main():
    env = os.environ.copy()
    env.setdefault("CARGO_TARGET_DIR", str(BOUNDED["CACHE"] / "runtime/target"))
    env["CARGO_NET_OFFLINE"] = "true"
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="guarded-finality.") as directory:
        prepare(Path(directory), env)
        with BOUNDED["disposable_node"]("noctium-guarded-") as url:
            env["NOCTIUM_TYPED_WITNESS_NODE"] = url
            result = subprocess.run([*CARGO, CASE, "--", "--exact", "--ignored", "--nocapture"],
                                    cwd=ROOT, env=env, text=True, check=True,
                                    stdout=subprocess.PIPE, timeout=1200)
            report = receipt(result.stdout, env["NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256"])
    print(MARKER + json.dumps(report, separators=(",", ":"), sort_keys=True, allow_nan=False))


def terminate(signum, _frame):
    raise SystemExit(128 + signum)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    signal.signal(signal.SIGTERM, terminate)
    main()
