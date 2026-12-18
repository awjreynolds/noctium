"""Public projection for the pinned ScalarWitness development replay."""
import hashlib
import json
import re

OPERATION_SHA256 = "b388c76c9f1a5a1f21c3d32a946f4e7134422837c6ff237723b6f545bdd032fa"
STATE = "f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600"
PROFILE = "midnight-ledger-9-zkir-3.2.1"


def height(value):
    if (type(value) is not str or not re.fullmatch(r"[1-9][0-9]{0,19}", value)
            or int(value) >= 2**64):
        raise ValueError("invalid finalized height")
    return value


def valid_heads(included, acknowledged, observed, drop):
    start, tip = int(height(included)), int(height(observed))
    if drop:
        return acknowledged is None and start <= tip
    return start <= int(height(acknowledged)) < tip


def evidence(raw, node, browser, drop):
    # Pin the exact public projection, including its scope and exclusions, before
    # decoding. Never include arbitrary metadata or host error strings in output.
    if hashlib.sha256(raw).hexdigest() != OPERATION_SHA256:
        raise ValueError("unexpected development operation profile")
    operation = json.loads(raw)
    try:
        retry = node["retryCommit"]
        valid = (
            type(drop) is bool
            and all((key not in host if drop else host.get(key) is True)
                    for host in (node, browser)
                    for key in ("crossedApprovalsRefused", "preparedCancellationDurable", "preparedProgressInterrupted"))
            and all(host.get("committedProgressInterrupted") is True for host in (node, browser))
            and node["finalizedStateSha256"] == node["callReceipt"]["contractStateSha256"] == browser["digest"] == STATE
            and node["profile"] == PROFILE
            and node["fixture"]["manifestSha256"] == browser["manifestSha256"] == operation["manifestSha256"]
            and browser["planSha256"] == operation["planSha256"]
            and node["lostSubmissionAcknowledgementRecovered"] is drop
            and node["privateCommitted"] is True and node["recoveredInFreshProcess"] is True
            and retry["privateRevision"] == node["privateRevisionAfterCommit"] == "r2"
            and retry["privateCommitted"] is True and retry["phase"] == "Committed"
            and browser["passed"] is True and browser["workerRestarted"] is True
            and browser["recovered"] is True and browser["staleRejected"] is drop
            and node["lostInitialPersistAcknowledgementRecovered"] is drop
            and browser["lostInitialPersistAcknowledgementRecovered"] is drop
            and node["lostPrivateCommitAcknowledgementRecovered"] is drop
            and browser["lostPrivateCommitAcknowledgementRecovered"] is drop
            and node["stalePrivateRevisionRejected"] is drop
            and browser["stalePrivateRevisionRejected"] is drop
            and node["staleJournalRevisionRejected"] is drop
            and browser["staleJournalRevisionRejected"] is drop
            and browser["dropAck"] is drop
            and type(browser["privateCommits"]) is int and browser["privateCommits"] == 1
        )
        native_height = height(node["callReceipt"]["height"])
        browser_height = height(browser["finalizedHeight"])
        valid &= valid_heads(native_height, node["acknowledgedHead"], node["callReceipt"]["finalizedHeight"], drop)
        valid &= valid_heads(browser_height, browser["acknowledgedHead"], browser["observedHead"], drop)
    except (KeyError, TypeError):
        raise ValueError("malformed host recovery report") from None
    if not valid:
        raise ValueError("cross-host recovery or finality mismatch")
    return {
        "operationProfile": operation, "profile": PROFILE, "manifestSha256": operation["manifestSha256"],
        "nodeFinalizedHeight": native_height, "browserFinalizedHeight": browser_height,
        "contractStateSha256": STATE, "recovered": True, "privateCommitsPerCall": 1,
        "droppedAcknowledgement": drop,
    }


def shared_graph(work):
    graph = json.loads((work / "shared-outputs.json").read_bytes())
    entries = {"web/app.js", "web/recover.js", "web/TypedWitness.ScalarWitness.claim.js"}
    chunks = {path.relative_to(work).as_posix() for path in (work / "web").glob("chunk-*.js")}
    if (not isinstance(graph, dict) or graph.keys() != entries | chunks
            or any(not re.fullmatch(r"web/chunk-[A-Z0-9]{8}\.js", name) for name in chunks)):
        raise ValueError("unexpected shared client graph")
    for name in sorted(graph):
        actual = hashlib.sha256((work / name).read_bytes()).hexdigest()
        if actual != graph[name]:
            raise ValueError("shared client changed after bundling")
    return graph
