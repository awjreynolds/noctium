"""Build identity shared by live qualification and the ledger-free comparison."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

from installed.archive import verify_archive
import pair_builds
from replay_corpus import (
    EDITION as edition, PACKED, PROTOCOLS, ROOT as root,
    verify_replay_bootstrap, verify_replay_browser_adapter, verify_replay_node_adapter, verify_replay_workers,
)
from replay_evidence import OPERATION_SHA256
from replay_graph import checked_live_graph


def build_identity(work, target):
    boundary = work / "sdk-boundaries.json"
    auditor = target / "examples/sdk_scalar_receipt_audit"
    suffix = "dylib" if sys.platform == "darwin" else "so"
    package = work / "node_modules/@noctium/sdk"
    files = {
        "archive": work / "sdk.tgz" if (work / "sdk.tgz").exists() else next(work.glob("*.tgz")),
        "nodeProofWorker": package / "node/proof-worker.mjs",
        "browserProofWorker": package / "web/proof-worker.mjs",
        "nodeAdapter": package / "node/transaction.mjs",
        "transactionCore": package / "typescript/dist/transaction.js",
        "transactionHost": package / "typescript/dist/transaction-host.js",
        "nodeAddon": package / "node/noctium_node.node",
        "receiptAuditor": auditor,
        "browserProvider": target / "examples/browser_localnet_provider",
        "nativeRuntime": target / f"libnoctium_runtime.{suffix}",
        "wasm": work / "web/noctium_witness_bg.wasm",
        "nodeWorker": work / "native.mjs",
        "nodeRunner": work / "replay-worker.mjs",
        "wasmLoader": work / "web/noctium_witness.js",
        "browserWorker": work / "web/witness-smoke.js",
        "browserBootstrap": work / "web/witness-smoke.html",
        "browserController": root / "sdk/web/tests/run-localnet.py",
        "browserJournal": work / "web/browser-localnet.js",
        "clientDescriptor": work / "web/client.json",
        "proofParameters": work / "web/srs",
        "fixture": work / "scalar-fixture.mjs",
        "application": work / "app.ts",
        "recovery": work / "recover.ts",
        "binding": work / "TypedWitness.ScalarWitness.claim.ts",
    }
    pins = {"installedFiles": verify_archive(work, files["archive"])}
    for name, path, expected in (
        ("sdkBoundaryReport", boundary, edition["BOUNDARY"]["REPORT"]),
        ("scalarDevelopmentEdition", edition["CURRENT_RECORD"], edition["CURRENT_RECORD_PIN"]),
    ):
        pins[name] = hashlib.sha256(path.read_bytes()).hexdigest()
        if pins[name] != expected:
            raise ValueError("unreviewed SDK evidence")
    for name, file in files.items():
        with file.open("rb") as stream:
            pins[name] = hashlib.file_digest(stream, "sha256").hexdigest()
    verify_replay_workers(pins)
    verify_replay_node_adapter(pins)
    verify_replay_bootstrap(pins)
    pins["browserAdapter"] = verify_replay_browser_adapter(work / "web/transaction.mjs")
    if ((work / "web/scalar-fixture.mjs").read_bytes() != files["fixture"].read_bytes()
            or pins["clientDescriptor"] != "71127628dcd07a0b50a5fb20cccdcde7364a6262bcc90110fd94aa7ce75b3850"
            or pins["proofParameters"] != "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd"):
        raise ValueError("changed client or proving inputs")
    pins.update(checked_live_graph(work, pins))
    return pins


def build_digests(pins, protocols, operation):
    """Select what only a build can fix. Every other input has its own source pin."""
    if hashlib.sha256(operation).hexdigest() != OPERATION_SHA256:
        raise ValueError("changed operation profile")
    if protocols != PROTOCOLS or any(type(value) is not int for value in protocols.values()):
        raise ValueError("unexpected installed SDK protocol versions")
    if any(pins[name] != pins["installedFiles"][member] for name, member in PACKED.items()):
        raise ValueError("the served SDK files differ from the archive")
    return {name: pins[name] for name in pair_builds.RUNS["scalar-sdk"]}


def compare_build(pins, protocols, operation):
    """Require the digests of two independent builds. Never take them from a run."""
    digests = build_digests(pins, protocols, operation)
    pair_builds.check("scalar-sdk", digests)
    return digests


def main():
    parser = argparse.ArgumentParser(description="Name the digests of one prepared SDK build. No ledger takes part.")
    parser.add_argument("work", type=Path, help="directory containing the prepared build")
    args = parser.parse_args()
    work = args.work.resolve()
    target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
    digests = build_digests(build_identity(work, target), json.loads((work / "protocols.json").read_bytes()),
                            (work / "operation.json").read_bytes())
    print(json.dumps(pair_builds.describe("scalar-sdk", digests, target), sort_keys=True))


if __name__ == "__main__":
    main()
