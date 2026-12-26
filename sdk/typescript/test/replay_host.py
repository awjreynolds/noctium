"""Run a local qualification worker without forwarding native diagnostics."""
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[3]
BROWSER_STAGES = {
    "browser_setup_failed": "setup",
    "browser_preflight_failed": "preflight",
    "browser_deployment_failed": "deployment",
    "browser_witness_failed": "witness",
    "browser_signing_failed": "signing",
    "browser_submission_failed": "submission",
    "browser_finality_failed": "finality",
    "browser_conflict_failed": "conflict",
    "browser_recovery_failed": "recovery",
    "browser_retry_failed": "retry",
    "browser_followup_failed": "followup",
    "browser_crossed_id_failed": "crossed_id",
    "browser_no_record_failed": "no_record",
    "browser_stale_state_failed": "stale_state",
    "browser_changed_parameters_failed": "changed_parameters",
}

FRAME = rb"[\w-]+(?:\.[\w-]+)*\.m?js:\d+:\d+"
VALUE = rb"(?:[0-9a-f]{64}|\d{1,9})"
CAUSE = (rb"(?:\ncause: ([A-Za-z]{1,40}(?: \w{1,64})?(?: expected " + VALUE + rb" got " + VALUE
         + rb")?(?: at " + FRAME + rb"(?:, " + FRAME + rb")*)?))?")


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("ambiguous worker record")
    return result


def proof_passed(result, mode):
    """Keep installed host refusals separate from successful proof results."""
    if type(result) is not dict or result.get("passed") is not True:
        return False
    if mode == "--installed-broken":
        return result == {"passed": True, "rejected": "unavailable_capability"}
    size = result.get("publicBytes")
    if type(size) is not int or size <= 0:
        return False
    expected = {"passed": True, "publicBytes": size,
                "calls": ["cache", "cache", "lookup", "cache", "lookup"]}
    if mode == "--installed-normal":
        return result == dict(expected, refusedCallbacks=[
            "cache-1", "cache-2", "cache-3", "lookup-1", "lookup-2", "lookup-both",
        ])
    if mode != "--proof":
        return False
    return (result.get("staleReplyRejected") is True and result.get("pendingCancellation") is True
            and result == dict(expected, staleReplyRejected=True, pendingCancellation=True))


def journal_passed(result):
    """Only publish a complete synthetic IndexedDB replay with exact JSON types."""
    counts = {
        "submittedWriters": 1, "firstPersistRetries": 3, "revisionRefusals": 17, "retained": 2,
        "crossedRejected": 6, "competingRetries": 4, "competingRefusals": 6,
        "terminalRefusals": 12, "workerRecoveries": 2,
    }
    return (type(result) is dict and result.keys() == {"passed", *counts}
            and result["passed"] is True
            and all(type(result[k]) is int and result[k] == n for k, n in counts.items()))


def browser_failure(stdout):
    try:
        result = json.loads(stdout, object_pairs_hook=unique)
    except (ValueError, RecursionError):
        return None
    if (type(result) is dict and result.keys() == {"passed", "workerRestarted", "error"}
            and result["passed"] is False and type(result["workerRestarted"]) is bool
            and type(result["error"]) is str):
        return BROWSER_STAGES.get(result["error"])
    return None


def replay(args, **env):
    # Native providers may write arbitrary diagnostics outside the JS reporters.
    host = "node" if env else "browser"
    try:
        result = subprocess.run(
            args, cwd=root, env={**os.environ, **env}, check=True,
            capture_output=True, timeout=480,
        )
        return json.loads(result.stdout, object_pairs_hook=unique)
    except subprocess.CalledProcessError as error:
        label, cause = browser_failure(error.stdout) if host == "browser" else None, ""
        if label is None:
            stage = re.fullmatch(
                host.encode()
                + rb"_(setup|deployment|witness|provider_refusal|signing|submission|finality|conflict"
                + rb"|recovery|retry|crossed_id|no_record|stale_state|changed_parameters|worker)_failed" + CAUSE,
                error.stderr.strip(),
            )
            label = stage[1].decode() if stage else "worker"
            cause = f": {stage[2].decode()}" if stage and stage[2] else ""
        raise RuntimeError(f"{host} {label} failed{cause}") from None
    except (OSError, subprocess.TimeoutExpired, ValueError, RecursionError):
        raise RuntimeError(f"{host} replay unavailable or malformed") from None
