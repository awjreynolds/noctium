"""Check the public result of a live SDK run without starting a node or loading a native library."""
import hashlib
from pathlib import Path
import re
import runpy

from installed.archive import validate_archive_pins
from replay_graph import LIVE_GRAPH_SDK
from replay_versions import validate_versions

ROOT = Path(__file__).resolve().parents[3]
PROOFS = ROOT / "scripts/proofs"
FINALITY = runpy.run_path(str(PROOFS / "check-sdk-scalar-finality.py"))
EDITION = runpy.run_path(str(PROOFS / "check-sdk-scalar-edition.py"))
PROTOCOLS = {"abiVersion": 1, "hostContextVersion": 1, "sdkVersion": 1, "witnessProtocolVersion": 2}
PACKED = {
    "nodeAdapter": "node/transaction.mjs", "nodeProofWorker": "node/proof-worker.mjs",
    "browserProofWorker": "web/proof-worker.mjs", "transactionCore": "typescript/dist/transaction.js",
    "nodeAddon": "node/noctium_node.node", "wasm": "web/noctium_witness_bg.wasm",
    "wasmLoader": "web/noctium_witness.js",
    "transactionHost": "typescript/dist/transaction-host.js",
}
PUBLIC = {
    "archive", "application", "binding", "browserAdapter", "browserJournal", "browserProvider",
    "browserWorker", "clientDescriptor", "fixture", "nativeRuntime", "nodeRunner", "nodeWorker",
    "proofParameters", "receiptAuditor", "recovery", "scalarDevelopmentEdition", "sdkBoundaryReport",
    "web/app.js", "web/recover.js", "web/TypedWitness.ScalarWitness.claim.js", *PACKED,
}


def require(ok, reason):
    if not ok:
        raise ValueError(f"invalid SDK audit corpus: {reason}")


def digest(data):
    return hashlib.sha256(data).hexdigest()


REPLAY_BOOTSTRAP = {
    "browserBootstrap": "300c92503031851e9cb594bc8ea24ef62f41cfe75cf4586f2a74b24aa8c8ed50",
    "browserController": "511395efb63d30050e74cbec9bad2396b04f5c74d5c1d18ef5331a4fb2037a4a",
}

REPLAY_WORKERS = {
    "nodeWorker": "826ae6cfce9ed9ed0e560e2eab58f90d5f518ca582a501ead6b5068352b85fbd",
    "nodeRunner": "9f4c9cb9c765d8a8581eaa9459383c0989db7846221e5b07eb9a8868e6633039",
    "browserWorker": "b1a327a562edc88b8b7e8f2769e077fe75314f297fe568cb63f8782ee7aa5d0d",
}


def verify_replay_workers(build):
    if any(build.get(name) != expected for name, expected in REPLAY_WORKERS.items()):
        raise ValueError("unexpected SDK replay worker")


def verify_replay_bootstrap(build):
    if any(build.get(name) != expected for name, expected in REPLAY_BOOTSTRAP.items()):
        raise ValueError("unexpected browser restart controller")


REPLAY_BROWSER_ADAPTER = "fea3de1803bdfcd76df5dfc32c42c7be62c508f61b352ef3d4f06887e59e17ff"
REPLAY_NODE_ADAPTER = "a36afcf16d9a5b192ce274ad3e3ad473bf11b1c0c7a411156362ca36575101f0"


def verify_replay_node_adapter(build):
    if build.get("nodeAdapter") != REPLAY_NODE_ADAPTER:
        raise ValueError("unexpected SDK replay Node adapter")


def verify_replay_browser_adapter(path):
    with path.open("rb") as stream:
        pin = hashlib.file_digest(stream, "sha256").hexdigest()
    if pin != REPLAY_BROWSER_ADAPTER:
        raise ValueError("unexpected SDK replay browser adapter")
    return pin


def live_fields(summary):
    """Join the receipts, tools and build of one run to the pins of the current SDK."""
    heads, starts, receipts = summary["finalizedHeads"], summary["startHeads"], summary["publicReceipts"]
    FINALITY["validate_fresh_corpus"](receipts, heads, starts)
    versions = validate_versions(summary["toolVersions"])
    protocols = summary["protocolVersions"]
    require(protocols == PROTOCOLS, "protocol versions")
    require(all(type(v) is int for v in protocols.values()), "protocol types")
    validate_live_build(summary["buildSha256"])
    return {"publicReceipts": receipts, "startHeads": starts, "toolVersions": versions,
            "protocolVersions": protocols, **followup_fields(summary)}


def validate_live_build(summary_build):
    build = dict(summary_build)
    files = validate_archive_pins(build.pop("installedFiles"))
    for field, expected in REPLAY_BOOTSTRAP.items():
        require(build.pop(field, None) == expected, field)
    extras = build.keys() - PUBLIC
    # The live publication checker also requires the exact reviewed chunk names and bytes.
    require(build.keys() >= PUBLIC, "build fields")
    require(len(extras) == 2, "chunk count")
    require(all(re.fullmatch(r"web/chunk-[A-Z0-9]{8}\.js", name) for name in extras), "chunk names")
    require(all(type(v) is str and re.fullmatch("[a-f0-9]{64}", v) for v in build.values()), "build digests")
    require(all(build[k] == files[name] for k, name in PACKED.items()), "packed files")
    require(files["typescript/dist/binding.js"] == LIVE_GRAPH_SDK["typescript/dist/binding.js"], "binding")
    require(build["proofParameters"] == FINALITY["SRS"], "proofParameters")
    require(build["scalarDevelopmentEdition"] == EDITION["CURRENT_RECORD_PIN"]
            == digest(EDITION["CURRENT_RECORD"].read_bytes()), "scalarDevelopmentEdition")
    require(build["sdkBoundaryReport"] == EDITION["BOUNDARY"]["REPORT"], "sdkBoundaryReport")


def followup_fields(summary):
    """Join each new Call to its original deployment and first Call."""
    groups = summary.get("followupReceipts")
    require(type(groups) is dict and set(groups) == {"normal", "dropped"}, "followup scenarios")
    transactions, extrinsics, addresses = set(), set(), set()
    for scenario, hosts in groups.items():
        require(type(hosts) is dict and set(hosts) == {"node", "browser"}, "followup hosts")
        for name, receipt in hosts.items():
            pair = summary["publicReceipts"][scenario][name]
            triple = FINALITY["validate_continuation"]({**pair, "secondCall": receipt})
            FINALITY["after_start"](triple, summary["startHeads"][scenario][name])
            addresses.add(triple["deployment"]["contractAddress"])
            for row in triple.values():
                transactions.add(row["transactionId"])
                extrinsics.add(row["extrinsicHash"])
    require(len(addresses) == 4, "followup addresses")
    require(len(transactions) == 12, "followup transactions")
    require(len(extrinsics) == 12, "followup extrinsics")
    return {"followupReceipts": groups}


# Only these reviewed workers complete the dropped path after the terminal retry and the
# unchanged-journal checks. Another worker needs its own review here, not only a new replay pin.
TERMINAL_WORKERS = {
    "nodeWorker": "826ae6cfce9ed9ed0e560e2eab58f90d5f518ca582a501ead6b5068352b85fbd",
    "browserWorker": "b1a327a562edc88b8b7e8f2769e077fe75314f297fe568cb63f8782ee7aa5d0d",
}
TERMINAL_LOSS_CLAIM = "lostTerminalPersistAcknowledgementRecoveredOnBothHosts"


def verify_terminal_workers(pins):
    """Check the terminal retry assertions before starting any ledger."""
    verify_replay_workers(pins)
    if any(pins.get(key) != value for key, value in TERMINAL_WORKERS.items()):
        raise ValueError("unreviewed SDK terminal recovery workers")


def live_scenario(raw, node, browser, drop, pins):
    """Project only controls checked by both workers for this scenario."""
    from replay_evidence import REFUSALS, evidence

    verify_terminal_workers(pins)
    result = evidence(raw, node, browser, drop)
    if drop:
        keys = ("lostInitialPersistAcknowledgementRecovered", "lostPrivateCommitAcknowledgementRecovered",
                "staleJournalRevisionRejected", "stalePrivateRevisionRejected")
    else:
        keys = ("stagedWitnessRefused", "stagedWitnessCancelled", "crossedApprovalsRefused",
                "preparedCancellationDurable", "preparedProgressInterrupted", "committedProgressInterrupted")
    claims = {key + "OnBothHosts": node[key] is True and browser[key] is True
              for key in (*keys, *REFUSALS, "recoveredTargetReused", "followupCommitted")}
    for name, verified in claims.items():
        require(verified, name)
    if drop:
        claims[TERMINAL_LOSS_CLAIM] = True
    return result, claims
