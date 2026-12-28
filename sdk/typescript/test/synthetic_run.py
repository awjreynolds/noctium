"""Make the public result of an SDK run for tests of its checks. No ledger and no host made it."""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
from unittest.mock import patch

from installed.archive import FILES
import replay_corpus as corpus
import replay_evidence
from replay_graph import LIVE_GRAPH_OUTPUTS, LIVE_GRAPH_SDK, LIVE_GRAPH_SOURCES
import scalar_review

RUNS = runpy.run_path(str(corpus.ROOT / "tests/synthetic_scalar_runs.py"))
digest = RUNS["digest"]
HOSTS = ("node", "browser")
OPERATION = {name: digest("operation", name) for name in (
    "manifestSha256", "metadataSha256", "planSha256", "registrySha256", "sourceSha256",
    "targetSha256")}
OPERATION.update(schemaVersion=2, scope="development-replay",
                 excludedOperations=["TypedWitness.PairWitness.claim"], operation="TypedWitness.ScalarWitness.claim", declaration="TypedWitness.ScalarWitness",
                 entrypointIndex=0, bindingSha256=LIVE_GRAPH_SOURCES["binding"])
VERSIONS = {"scope": "replay-environment", "node": "24.1.0", "platform": "linux", "arch": "x64", "npm": "11.0.0",
            "chrome": "140.0.0.0", "python": "3.13.0", "lean": "4.35.0", "rustc": "1.100.0", "cargo": "1.100.0",
            "wasmBindgen": "0.2.130", "typescript": "5.9.3", "esbuild": "0.28.2"}


SOURCES = ("proofs/SDKScalarPolicy.lean", "contracts/WitnessSource.lean")
SIGNATURE = {"schemaVersion": 2, "operation": scalar_review.OPERATION, "state": "signed", "releaseApproved": False,
             "reviewer": {"kind": "agent", "name": "no reviewer", "model": "no model"},
             "scope": "nothing, for a test", "limits": "everything", "findings": []}
SOURCE_PART = {
    **SIGNATURE, "part": "source", "reviewedRevision": "0" * 40, "policy": "none", "entrypointIndex": 0,
    "sourceSha256": {name: scalar_review.sha((corpus.ROOT / name).read_bytes()) for name in SOURCES},
    "proofProfileSha256": digest("proofs"), "operationProfileSha256": digest("operation"), "modelSha256": {}}
SOURCE_REVIEW = hashlib.sha256(json.dumps(SOURCE_PART).encode()).hexdigest()
OLDER_SOURCE_PART = {**SOURCE_PART, "sourceSha256": {**SOURCE_PART["sourceSha256"], SOURCES[0]: "0" * 64}}
UNSIGNED = {"schemaVersion": 2, "part": "source", "operation": scalar_review.OPERATION, "state": "not signed",
            "releaseApproved": False, "reason": "a test"}


def operation_raw(operation=None):
    return json.dumps(OPERATION if operation is None else operation, separators=(",", ":")).encode()


def build():
    """Name the reviewed files of this checkout and give every compiled program a synthetic digest."""
    pins = {name: digest("build", name) for name in corpus.PUBLIC}
    pins.update(corpus.REPLAY_BOOTSTRAP | corpus.REPLAY_WORKERS | LIVE_GRAPH_SOURCES | LIVE_GRAPH_OUTPUTS)
    pins.update(nodeAdapter=corpus.REPLAY_NODE_ADAPTER, browserAdapter=corpus.REPLAY_BROWSER_ADAPTER,
                proofParameters=corpus.FINALITY["SRS"], scalarDevelopmentEdition=corpus.EDITION["CURRENT_RECORD_PIN"],
                sdkBoundaryReport=corpus.EDITION["BOUNDARY"]["REPORT"],
                transactionHost=LIVE_GRAPH_SDK["typescript/dist/transaction-host.js"])
    installed = {name: digest("installed", name) for name in FILES} | LIVE_GRAPH_SDK
    installed.update({member: pins[name] for name, member in corpus.PACKED.items()})
    return pins | {"installedFiles": installed}


def summary(label="run", operation=None):
    """Make the receipts, heights and build of a run with the claims that its workers would make."""
    receipts, followups, starts, heads = {}, {}, {}, {}
    for scenario in ("normal", "dropped"):
        chains = {host: RUNS["continuation"](f"{label}/{scenario}/{host}") for host in HOSTS}
        followups[scenario] = {host: rows.pop("secondCall") for host, rows in chains.items()}
        receipts[scenario] = chains
        starts[scenario] = {host: RUNS["start"](f"{label}/{scenario}/{host}") for host in HOSTS}
        heads[scenario] = {host: [rows["call"]["height"], rows["call"]["height"] if scenario == "normal" else None,
                                  rows["call"]["finalizedHeight"]] for host, rows in chains.items()}
    return {"operationProfile": OPERATION if operation is None else operation, "publicReceipts": receipts,
            "followupReceipts": followups, "startHeads": starts, "finalizedHeads": heads,
            "toolVersions": dict(VERSIONS), "protocolVersions": dict(corpus.PROTOCOLS), "buildSha256": build()}


@contextmanager
def pinned_operation(checker, raw):
    """Let one test use its own operation in the evidence module and in a loaded checker."""
    pin = hashlib.sha256(raw).hexdigest()
    with patch.object(replay_evidence, "OPERATION_SHA256", pin), \
            patch.dict(checker["compare"].__globals__, OPERATION_SHA256=pin):
        yield pin


@contextmanager
def signed_parts(source=SOURCE_PART, runs=None):
    """Sign both parts for one test only. This is no review, and it leaves the committed parts alone."""
    with TemporaryDirectory() as folder, patch.dict(scalar_review.FILES), patch.dict(scalar_review.PINS):
        for part, record in (("source", source), ("run", {**SIGNATURE, "part": "run", "runSha256": runs or {}})):
            if part == "run":
                record["sourceReviewSha256"] = scalar_review.PINS["source"]
            raw = json.dumps(record).encode()
            path = Path(folder) / f"{part}.json"
            path.write_bytes(raw)
            scalar_review.FILES[part], scalar_review.PINS[part] = str(path), hashlib.sha256(raw).hexdigest()
        yield


@contextmanager
def signed_runs(raws, source=SOURCE_PART):
    """Keep these runs in temporary files and sign both parts for them, for one test only."""
    with TemporaryDirectory() as folder, patch.dict(scalar_review.RUNS):
        for run in scalar_review.RUNS:
            scalar_review.RUNS[run] = str(Path(folder) / f"{run}.json")
        for run, raw in raws.items():
            Path(scalar_review.RUNS[run]).write_bytes(raw)
        with signed_parts(source, {scalar_review.RUNS[run]: hashlib.sha256(raw).hexdigest()
                                       for run, raw in raws.items()}):
            yield
