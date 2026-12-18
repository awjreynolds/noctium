#!/usr/bin/env python3
"""Create private evidence for a new deep List deployment on an isolated ledger."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess

from receipt_archive import restore_database, save_database

ROOT = Path(__file__).resolve().parents[2]
HELPERS = runpy.run_path(str(ROOT / "scripts/proofs/replay-bounded-scalars-finality.py"))
PINS = {
    "initializeOwners": "a24863de66d9461a4990a246c6f52354b0c800582eec598e91e33c291d9b6ef5",
    "tip": "153210dd022cb140b2ed8c2812b3e241edb95e65cc0db4ffcae303db715c5d15",
}
SOURCE = "tests/FundedFourParentQualifiedCoinList.lean"
SOURCE_SHA = "61352dc691236b3f5a9118bbcc8ee866bbed71b68567c83e4ca8b50b3a4c10be"
RESTORED = "localnet::shielded_receive::tests::restored_node::replay_retained_fork"
DUST = {
    "bzkir": "d211cacb22391b9db60f945787d98c16d344cbb4790246132117084c080399c1",
    "prover": "3dff9f54add761350ad02621a425d67fe3d656c8145fef8ef147870489ffdc81",
    "verifier": "d15a1295780549f534287a39c938005e1faa3232be21861573bd0cdb148949cb",
}
TEST = "localnet::shielded_receive::tests::funded_shielded_receive_localnet"
CARGO = ["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
         "runtime/Cargo.toml", "--no-default-features", "--features", "zkir-321,localnet", "--lib"]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def revision():
    clean = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=all", "--", "runtime", SOURCE,
         "scripts/proofs/receipt_archive.py", "scripts/proofs/replay-funded-receipt.py", "scripts/proofs/replay-bounded-scalars-finality.py"],
        cwd=ROOT)
    require(not clean, "Commit the tested runtime and driver before recording a capture revision")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()


def replay_archive(output, pin, log):
    with HELPERS["disposable_node"](
            "noctium-restore-",
            before_start=lambda node: restore_database(node, output / "ledger.tar", pin)) as endpoint:
        env = {k: v for k, v in os.environ.items() if not k.startswith("NOCTIUM_")}
        env.update(NOCTIUM_RECEIVE_NODE=endpoint, NOCTIUM_RECEIPT_REPLAY_DIR=str(output))
        subprocess.run([*CARGO, RESTORED, "--", "--ignored", "--exact"], cwd=ROOT,
                       env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=900)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundles", type=Path)
    parser.add_argument("--parameters", type=Path)
    parser.add_argument("--restore-sha256", help="replay existing private output with a reviewed archive pin")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    output = args.output.absolute()
    experiments = ROOT / "build/experiments"
    experiments.mkdir(parents=True, exist_ok=True)
    require(experiments.resolve() == experiments and output.parent == experiments
            and not output.is_symlink() and output.name != "..", "Invalid output directory")
    if args.restore_sha256:
        require(output.is_dir() and output.stat().st_mode & 0o077 == 0, "Expected private evidence")
        archive = output / "ledger.tar"
        require(archive.is_file() and not archive.is_symlink() and archive.stat().st_mode & 0o077 == 0,
                "Expected private archive")
        import tempfile
        with tempfile.TemporaryFile(dir=output) as log:
            replay_archive(output, args.restore_sha256, log)
            log.seek(0)
            require(log.read().count(b"test result: ok. 1 passed;") == 1, "Expected restored test")
        print("PASS: restored retained receipt fork")
        return
    require(args.bundles and args.parameters, "Provide both bundles and parameters for capture")
    require(not output.exists(),
            "Use a new direct child of build/experiments")
    require(digest(ROOT / SOURCE) == SOURCE_SHA, "Unexpected deep List source")
    for key, pin in PINS.items():
        require(digest(args.bundles / key / "manifest.json") == pin, "Unexpected operation bundle")
    for k, pin in {10: HELPERS["FUNDING_SRS"][10],
                   13: HELPERS["FUNDING_SRS"][13],
                   14: "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244"}.items():
        require(digest(args.parameters / f"bls_midnight_2p{k}") == pin, "Unexpected parameter file")
    for suffix, pin in DUST.items():
        require(digest(args.parameters / "dust/10" / f"spend.{suffix}") == pin, "Unexpected DUST file")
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
        archive = output / "ledger.tar"
        with HELPERS["disposable_node"](
                "noctium-receipt-", after_stop=lambda node: save_database(node, archive)) as endpoint:
            env["NOCTIUM_RECEIVE_NODE"] = endpoint
            subprocess.run([*CARGO, TEST, "--", "--ignored", "--exact"], cwd=ROOT,
                           env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=2400)
        archive_pin = digest(archive)
        require(head == revision(), "Capture revision changed before restoration")
        with (output / "inputs.json").open("x") as file:
            json.dump({"revision": head, "archiveSha256": archive_pin,
                       "runManifestSha256": digest(output / "run-manifest.json")}, file)
        replay_archive(output, archive_pin, log)
    require(head == revision(), "Capture revision changed during replay")
    require(log_path.read_bytes().count(b"test result: ok. 1 passed;") == 2, "Expected both tests")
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
    capture = {"revision": head, "archiveSha256": archive_pin, "restoredTest": RESTORED, "nodeImage": HELPERS["NODE_IMAGE"], "bundles": PINS,
               "sourceSha256": SOURCE_SHA, "runManifestSha256": digest(manifest)}
    with (output / "capture.json").open("x") as dest:
        json.dump(capture, dest, indent=2, sort_keys=True)
    print(json.dumps(capture, sort_keys=True))


if __name__ == "__main__":
    main()
