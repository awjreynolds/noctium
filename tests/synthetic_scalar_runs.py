"""Make public ScalarWitness receipts for tests of their checks. No ledger made them."""
import hashlib
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
FINALITY = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-finality.py"))


def digest(*labels):
    return hashlib.sha256("/".join(map(str, ("synthetic", *labels))).encode()).hexdigest()


def start(label):
    return {"height": "3", "blockHash": digest(label, "start")}


def receipt(label, role, event, height, state):
    return {"event": event, "contractAddress": digest(label, "contract"), "contractStateSha256": state,
            "transactionId": digest(label, role, "transaction"), "extrinsicHash": digest(label, role, "extrinsic"),
            "extrinsicIndex": 2, "height": str(height), "blockHash": digest(label, role, "block"),
            "finalizedHeight": str(height + 1), "finalizedHash": digest(label, role, "finalized")}


def continuation(label):
    states = FINALITY["STATES"]
    return {"deployment": receipt(label, "deployment", "Deploy", 5, states["Deploy"]),
            "call": receipt(label, "call", "Call", 8, states["Call"]),
            "secondCall": receipt(label, "second", "Call", 11, FINALITY["SECOND_CALL_STATE"])}


def pair(label):
    receipts = continuation(label)
    del receipts["secondCall"]
    return receipts


def native_audit(identity, label, platforms=None, *, lost=False):
    """Make a native audit of Rust, C++ and the named mobile packages."""
    hosts = ["rust", "cpp", *(platforms or ())]
    names = ["auditor", "rust", "runtime", "cpp"]
    record = {**identity, "preflightOnly": False, "privateValueMatchedAfterFinality": True,
              "starts": {host: start(f"{label}/{host}") for host in hosts},
              "receipts": {host: pair(f"{label}/{host}") for host in hosts}}
    if platforms is None:
        record.update(callbacksPerHost=5, recoveredSameTransactionAfterLostAcknowledgement=True)
    else:
        kinds = {"swift": ("Runtime", "Tests"), "android": ("Aar", "Apk")}
        names += [host + ("Loss" if lost else "") + kind for host in platforms for kind in kinds[host]]
        recovery = {host: {"boundary": "lostSubmitAcknowledgement", "callbacks": 5} for host in hosts[:2]}
        for host, platform in platforms.items():
            recovery[host] = {"boundary": "acknowledgedSubmit", "platform": platform, "seedless": True}
            if lost:
                recovery[host].update(boundary="lostSubmitAcknowledgement", callSubmitDispatches=1)
        record.update(recoveredSameTransaction=True, recovery=recovery)
    record["binaries"] = {name: digest(label, "binary", name) for name in names}
    return record


def raw_pair(label):
    """Add the fields that a native host reports and that the public audit leaves out."""
    receipts = pair(label)
    for role, row in receipts.items():
        row.update(intentId=digest(label, role, "intent"), contractStateBytes=FINALITY["STATE_BYTES"])
    return receipts


def rust_report(label):
    receipts = raw_pair(label)
    call = receipts["call"]
    return {"deployment": receipts["deployment"], "receipt": call,
            "providerCalls": ["cache", "cache", "lookup", "cache", "lookup"],
            "recovery": {"boundary": "clientDroppedBeforeSubmitAck", "journalReloaded": True, "broadcasts": 1,
                         "submittedSha256": call["transactionId"], "recoveredSha256": call["transactionId"]},
            "privateCommitAfterFinality": True, "privateCommits": 1, "privateRevision": "r2",
            "privateValue": "14", "sourceResult": "14",
            "exactState": {"bytes": FINALITY["STATE_BYTES"], "sha256": FINALITY["STATES"]["Call"]}}


def cpp_report(label):
    receipts = raw_pair(label)
    return {**receipts, "abiVersion": 1, "contractAddress": receipts["call"]["contractAddress"],
            "recoveredTransactionId": receipts["call"]["transactionId"], "providerCallCount": 5,
            "recoveredAfterLostAck": True, "sameTransactionBytes": True, "sourcePrivateValueMatched": True}
