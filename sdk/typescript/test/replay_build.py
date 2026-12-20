"""Build identity shared by live qualification and the ledger-free comparison."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys

from installed.archive import verify_archive
from replay_corpus import (
    BOOTSTRAP, CRASH_NAME, EDITION as edition, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME, ROOT as root,
    retained_receipt_fields,
    verify_replay_browser_adapter, verify_replay_node_adapter, verify_replay_workers,
)
from replay_evidence import OPERATION_SHA256
from replay_graph import checked_live_graph
from replay_versions import capture_versions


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
        "wasmLoader": work / "web/noctium_witness.js",
        "browserWorker": work / "web/witness-smoke.js",
        "browserBootstrap": work / "web/witness-smoke.html",
        "browserController": root / "sdk/web/tests/run-localnet.py",
        "browserJournal": work / "web/browser-localnet.js",
        "clientDescriptor": work / "web/client.json",
        "proofParameters": work / "web/srs",
        "fixture": work / "k7.mjs",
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
    pins["browserAdapter"] = verify_replay_browser_adapter(work / "web/transaction.mjs")
    if ((work / "web/k7.mjs").read_bytes() != files["fixture"].read_bytes()
            or pins["clientDescriptor"] != "a32ed6eddda9926fcfde806d11f5e80b0f374c323c87a39fa81be2205659d6bd"
            or pins["proofParameters"] != "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d"):
        raise ValueError("changed K7 client or proving inputs")
    if any(pins[key] != value for key, value in BOOTSTRAP.items()):
        raise ValueError("unexpected browser restart controller")
    pins.update(checked_live_graph(work, pins))
    return pins


def compare_build(pins, protocols, versions, operation, *, name=NAMED_CRASH_NAME):
    checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
    raw = checker["head_report"](name)
    digest = hashlib.sha256(raw).hexdigest()
    if digest != checker["HEAD_REPORTS"][name]:
        raise ValueError("unreviewed development ledger record")
    record = json.loads(raw)
    retained_receipt_fields(record, expected=name)
    if hashlib.sha256(operation).hexdigest() != OPERATION_SHA256:
        raise ValueError("changed operation profile")
    for key, actual in (("buildSha256", pins), ("protocolVersions", protocols), ("toolVersions", versions)):
        # JSON distinguishes booleans, floats and integer protocol numbers.
        if json.dumps(actual, sort_keys=True) != json.dumps(record[key], sort_keys=True):
            raise ValueError(f"replay differs from retained {key}")
    return {"scope": "build-comparison", "operation": record["operation"], "recordSha256": digest,
            "archiveSha256": pins["archive"], "buildInputs": len(pins), "installedFiles": len(pins["installedFiles"]),
            "liveLedgerRun": False, "releaseApproved": False}


def main(argv=None):
    parser = argparse.ArgumentParser(description="Compare a prepared SDK build with a retained ledger record.")
    parser.add_argument("work", type=Path, help="directory containing the prepared build")
    parser.add_argument("--record", choices=(CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME),
                        default=NAMED_CRASH_NAME)
    args = parser.parse_args(argv)
    work = args.work.resolve()
    target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
    result = compare_build(build_identity(work, target), json.loads((work / "protocols.json").read_bytes()),
                           capture_versions(), (work / "operation.json").read_bytes(), name=args.record)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
