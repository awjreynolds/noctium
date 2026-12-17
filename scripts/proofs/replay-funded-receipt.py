#!/usr/bin/env python3
"""Create private evidence for a new deep List deployment on an isolated ledger."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
HELPERS = runpy.run_path(str(ROOT / "scripts/proofs/replay-bounded-scalars-finality.py"))
PINS = {
    "initializeOwners": "a24863de66d9461a4990a246c6f52354b0c800582eec598e91e33c291d9b6ef5",
    "tip": "153210dd022cb140b2ed8c2812b3e241edb95e65cc0db4ffcae303db715c5d15",
}
SOURCE = "tests/FundedFourParentQualifiedCoinList.lean"
SOURCE_SHA = "61352dc691236b3f5a9118bbcc8ee866bbed71b68567c83e4ca8b50b3a4c10be"
TEST = "localnet::shielded_receive::tests::funded_shielded_receive_localnet"
CARGO = ["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
         "runtime/Cargo.toml", "--no-default-features", "--features", "zkir-321,localnet", "--lib"]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def revision():
    clean = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=all", "--", "runtime", SOURCE,
         "scripts/proofs/replay-funded-receipt.py", "scripts/proofs/replay-bounded-scalars-finality.py"],
        cwd=ROOT)
    require(not clean, "Commit the tested runtime and driver before recording a capture revision")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundles", type=Path, required=True)
    parser.add_argument("--parameters", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    output = args.output.absolute()
    experiments = ROOT / "build/experiments"
    experiments.mkdir(parents=True, exist_ok=True)
    require(experiments.resolve() == experiments and output.parent == experiments
            and not output.exists() and not output.is_symlink(),
            "Use a new direct child of build/experiments")
    require(digest(ROOT / SOURCE) == SOURCE_SHA, "Unexpected deep List source")
    for key, pin in PINS.items():
        require(digest(args.bundles / key / "manifest.json") == pin, "Unexpected operation bundle")
    for k, pin in {10: HELPERS["FUNDING_SRS"][10],
                   14: "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244"}.items():
        require(digest(args.parameters / f"bls_midnight_2p{k}") == pin, "Unexpected parameter file")
    head = revision()
    env = os.environ.copy()
    for key in ("NOCTIUM_RECEIPT_REPLAY_RESUME_DIR", "NOCTIUM_FUNDED_MAP_OVERWRITE",
                "NOCTIUM_FUNDED_TWO_PARENT_MAP", "NOCTIUM_FUNDED_SIX_PARENT_MAP"):
        env.pop(key, None)
    env.update(NOCTIUM_RECEIVE_PARAMETER_CACHE=str(args.parameters.resolve()),
               NOCTIUM_NESTED_QUALIFIED_COIN_COLLECTIONS_BUNDLES=str(args.bundles.resolve()),
               NOCTIUM_NESTED_QUALIFIED_COIN_COLLECTIONS_MANIFESTS=json.dumps(PINS),
               NOCTIUM_RECEIPT_REPLAY_DIR=str(output))
    # The native test prints contract data. Keep all raw output owner-only.
    log_path = output.with_name(output.name + ".private.log")
    with log_path.open("xb") as log:
        subprocess.run([*CARGO, "--no-run"], cwd=ROOT, env=env, stdout=log,
                       stderr=subprocess.STDOUT, check=True, timeout=1800)
        with HELPERS["disposable_node"]("noctium-receipt-") as endpoint:
            env["NOCTIUM_RECEIVE_NODE"] = endpoint
            subprocess.run([*CARGO, TEST, "--", "--ignored", "--exact"], cwd=ROOT,
                           env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=2400)
    require(head == revision(), "Capture revision changed during replay")
    require(b"test result: ok. 1 passed;" in log_path.read_bytes(), "Expected one funded test")
    manifest = output / "run-manifest.json"
    data = json.loads(manifest.read_bytes())
    steps = data["receiptSteps"]
    require(len(steps) == 4 and (output / "journal/state.json").is_file(), "Incomplete journal capture")
    slots = []
    for row, name in zip(steps, ("deploy", "initializeOwners", "tip", "tip"), strict=True):
        journal = row["clientJournal"]
        observation = row["verifiedObservation"]
        inclusion = row["inclusion"]
        require(journal == {"submission": journal["submission"], "submitCount": 1,
                            "recoveredBeforeObservation": True, "observedReceipt": "full",
                            "reloadedAfterObservation": True, "phase": "awaitingCas"}
                and journal["submission"] in ("broadcast", "uncertain"), "Incomplete recovery")
        require(observation["operation"] == name and observation["outcome"] == "TxApplied"
                and observation["authorPayloadBlake2b256"] == inclusion["extrinsicHash"],
                "Wrong action or inclusion")
        slots.append((inclusion["height"], inclusion["extrinsicIndex"]))
    require(slots == sorted(set(slots)), "Unexpected receipt order")
    fresh = data["freshReplay"]
    require(fresh["nodeSoftwareVersion"], "Missing node software version")
    controls = ["transactionId", "inclusionBlock", "finalizationBlock", "chargedState"]
    require(fresh["rejectedChanges"] == {"firstCall": controls, "secondCall": controls,
                                         "replay": ["zswapLeafCommitment"]},
            "Incomplete negative-control record")
    capture = {"revision": head, "nodeImage": HELPERS["NODE_IMAGE"], "bundles": PINS,
               "sourceSha256": SOURCE_SHA, "runManifestSha256": digest(manifest)}
    with (output / "capture.json").open("x") as dest:
        json.dump(capture, dest, indent=2, sort_keys=True)
    print(json.dumps(capture, sort_keys=True))


if __name__ == "__main__":
    main()
