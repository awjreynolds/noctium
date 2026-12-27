"""Public projection for the pinned ScalarWitness development replay."""
import hashlib
import json
from pathlib import Path
import re

OPERATION_SHA256 = "099979ef6950f11ff65ef34e3b2d813e78947a4fdebc543439d093edc8e45175"
ROOT = Path(__file__).resolve().parents[3]
STATE = json.loads((ROOT / "tests/fixtures/scalar-witness/states.json").read_bytes())["callSha256"]
# Each host must refuse these in both scenarios.
REFUSALS = ("signingRefused", "crossedIdRefused", "noRecordRefused", "staleStateRefused",
            "changedParametersRefused")
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"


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


def operation_profile(raw):
    # Pin the exact public projection, including its scope and exclusions, before
    # decoding. Never include arbitrary metadata or host error strings in output.
    if hashlib.sha256(raw).hexdigest() != OPERATION_SHA256:
        raise ValueError("unexpected development operation profile")
    return json.loads(raw)


def check_node_interruption(host, drop, mode):
    """Accept a process termination only on the requested lost-acknowledgement run."""
    if mode not in ("0", "1") or type(host) is not dict:
        raise ValueError("invalid Node interruption mode")
    key = "followupRecoveryProcessKilled"
    if drop and mode == "1":
        if host.get(key) is not True or host.get("followupPrivateCommitInterrupted") is not True:
            raise ValueError("missing Node process termination")
    elif key in host:
        raise ValueError("unexpected Node process termination")


def host_height(operation, name, host, drop):
    """Reject a failed recovery as soon as its worker exits."""
    if type(host) is not dict or type(drop) is not bool or name not in ("node", "browser"):
        raise ValueError("malformed host recovery report")
    try:
        valid = (
            host["stagedWitnessRefused"] is True and host["stagedWitnessCancelled"] is True
            and all(host[key] is True for key in REFUSALS)
            and host["recoveredTargetReused"] is True and host["followupCommitted"] is True
            and host["followupPrivateCommitInterrupted"] is drop
            and all((key not in host if drop else host.get(key) is True)
                for key in ("crossedApprovalsRefused", "preparedCancellationDurable", "preparedProgressInterrupted"))
            and host["committedProgressInterrupted"] is True
            and all(host[key] is drop for key in (
                "lostInitialPersistAcknowledgementRecovered", "lostPrivateCommitAcknowledgementRecovered",
                "stalePrivateRevisionRejected", "staleJournalRevisionRejected"))
        )
        if name == "node":
            retry = host["retryCommit"]
            receipt = host["callReceipt"]
            included, observed = receipt["height"], receipt["finalizedHeight"]
            valid &= (
                host["finalizedStateSha256"] == receipt["contractStateSha256"] == STATE
                and host["profile"] == PROFILE
                and host["fixture"]["manifestSha256"] == operation["manifestSha256"]
                and host["lostSubmissionAcknowledgementRecovered"] is drop
                and host["privateCommitted"] is True and host["recoveredInFreshProcess"] is True
                and retry["privateRevision"] == host["privateRevisionAfterCommit"] == "r2"
                and retry["privateCommitted"] is True and retry["phase"] == "Committed"
            )
        else:
            included, observed = host["finalizedHeight"], host["observedHead"]
            valid &= (
                host["digest"] == STATE and host["manifestSha256"] == operation["manifestSha256"]
                and host["planSha256"] == operation["planSha256"]
                and host["passed"] is True and host["workerRestarted"] is True
                and host["recovered"] is True and host["staleRejected"] is drop
                and host["dropAck"] is drop
                and type(host["privateCommits"]) is int and host["privateCommits"] == 1
            )
        valid &= valid_heads(included, host["acknowledgedHead"], observed, drop)
    except (KeyError, TypeError):
        raise ValueError("malformed host recovery report") from None
    if not valid:
        raise ValueError(f"{name} recovery or finality mismatch")
    return included


def check_live_host(raw, name, host, drop, pins, validate):
    """Check worker projections before the independent chain and Rust audit."""
    included = host_height(operation_profile(raw), name, host, drop)
    try:
        pair = validate(host["finality"])
        if name == "node":
            rejection = host["alteredArtifactRejected"]
            valid = (host["fixture"]["addonSha256"] == pins["nodeAddon"]
                     and host["fixture"]["runtimeSha256"] == pins["nativeRuntime"]
                     and host["fixture"]["srsSha256"] == pins["proofParameters"]
                     and host["contractAddress"] == pair["deployment"]["contractAddress"]
                     and host["providerCalls"] == ["cache", "cache", "lookup", "cache", "lookup"]
                     and type(rejection["status"]) is int
                     and rejection == {"status": 1, "message": "artifact_mismatch"})
            for label, key in (("deployment", "deploymentReceipt"), ("call", "callReceipt")):
                valid &= all(type(host[key][k]) is type(v) and host[key][k] == v
                             for k, v in pair[label].items())
        else:
            call = pair["call"]
            valid = (call["contractStateSha256"] == host["digest"] and call["height"] == included
                     and call["finalizedHeight"] == host["observedHead"])
    except (KeyError, TypeError, ValueError):
        raise ValueError(f"malformed {name} finality report") from None
    if not valid:
        raise ValueError(f"inconsistent {name} receipt or build projection")
    return pair


def projection(operation, node_height, browser_height, drop):
    """State the public result that the pinned operation, target and state allow for one scenario."""
    return {
        "operationProfile": operation, "profile": PROFILE, "manifestSha256": operation["manifestSha256"],
        "nodeFinalizedHeight": node_height, "browserFinalizedHeight": browser_height,
        "contractStateSha256": STATE, "recovered": True, "privateCommitsPerCall": 1,
        "droppedAcknowledgement": drop,
    }


def evidence(raw, node, browser, drop):
    operation = operation_profile(raw)
    return projection(operation, host_height(operation, "node", node, drop),
                      host_height(operation, "browser", browser, drop), drop)


def expected_scenarios(raw, heads):
    """Rebuild both scenarios of a run from the pinned operation and the audited receipt heights."""
    operation = operation_profile(raw)
    if set(heads) != {"normal", "dropped"}:
        raise ValueError("missing replay scenario")
    rows = []
    for scenario, drop in (("normal", False), ("dropped", True)):
        hosts = heads[scenario]
        if set(hosts) != {"node", "browser"}:
            raise ValueError("missing replay host")
        if any(type(values) is not list or len(values) != 3 or not valid_heads(*values, drop)
               for values in hosts.values()):
            raise ValueError("wrong receipt heights")
        rows.append(projection(operation, hosts["node"][0], hosts["browser"][0], drop))
    return rows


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
