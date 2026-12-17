"""Public projection for the pinned ScalarWitness development replay."""
import hashlib
import json
import re

OPERATION_SHA256 = "0eb0f53753c4265f517fdf23dbad52fb40b34683253b842b7cacf2cdb6b336a2"
STATE = "f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600"
PROFILE = "midnight-ledger-9-zkir-3.2.1"


def height(value):
    if (type(value) is not str or not re.fullmatch(r"[1-9][0-9]{0,19}", value)
            or int(value) >= 2**64):
        raise ValueError("invalid finalized height")
    return value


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
            and node["finalizedStateSha256"] == browser["digest"] == STATE
            and node["profile"] == PROFILE
            and node["fixture"]["manifestSha256"] == browser["manifestSha256"] == operation["manifestSha256"]
            and browser["planSha256"] == operation["planSha256"]
            and node["lostSubmissionAcknowledgementRecovered"] is drop
            and node["privateCommitted"] is True and node["recoveredInFreshProcess"] is True
            and retry["privateRevision"] == node["privateRevisionAfterCommit"] == "r2"
            and retry["privateCommitted"] is True and retry["phase"] == "Committed"
            and browser["passed"] is True and browser["workerRestarted"] is True
            and browser["recovered"] is True and browser["staleRejected"] is drop
            and browser["dropAck"] is drop
            and type(browser["privateCommits"]) is int and browser["privateCommits"] == 1
        )
        native_height = height(node["callReceipt"]["finalizedHeight"])
        browser_height = height(browser["finalizedHeight"])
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
