"""Check a record of the Rust and Chrome recovery against the target, the key and the states.

The circuit size comes from the verifier key, and the state sizes and digests come from
`tests/fixtures/scalar-witness/states.json`. The record holds the states that the node returned.
"""
import json
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
PROFILE = runpy.run_path(str(ROOT / "scripts/midnight_targets.py"))["CURRENT"].name
STATES = ROOT / "tests/fixtures/scalar-witness/states.json"
RECORD = ROOT / "docs/development/k7-host-recovery-receipt.json"
KEY_TAG = b"midnight:verifier-key[v8]:"
MAX_DUST = str(10 ** 22)
CALLBACKS = ["cache", "cache", "lookup", "cache", "lookup"]
DIGEST = re.compile("[0-9a-f]{64}")


class RecoveryError(ValueError):
    """The record does not show the recovery of one bundle on both hosts."""


def key_size(key):
    """Read the circuit size, which a verifier key states before and inside its inner key."""
    if not key.startswith(KEY_TAG) or len(key) < 60 or key[53] != key[59]:
        raise RecoveryError("the verifier key has an unknown header")
    return key[53]


def same(subject, *values):
    """Refuse values that differ in type or content. The error names the subject only."""
    if len({json.dumps(value, sort_keys=True) for value in values}) != 1:
        raise RecoveryError(f"the record has another {subject}")


def digests(subject, *values):
    if not all(type(value) is str and DIGEST.fullmatch(value) for value in values):
        raise RecoveryError(f"the record has no digest for the {subject}")


def later(subject, first, second):
    if not all(type(value) is str and re.fullmatch("[0-9]{1,20}", value)
               for value in (first, second)) or int(first) >= int(second):
        raise RecoveryError(f"the record has another order of the {subject}")


def check_subject(record, rust, browser, states):
    """Both hosts ran the recorded bundle of the current target on the development ledger."""
    same("issue", record["issue"], 1657)
    same("ledger", rust["genesis"], record["browserClientGenesis"], CHAIN["GENESIS"])
    same("node image", record["nodeImage"], CHAIN["NODE_IMAGE"])
    same("profile", rust["profile"], browser["profile"], PROFILE)
    same("operation", rust["entrypoint"], "TypedWitness.ScalarWitness.claim")
    same("entrypoint", browser["entrypoint"], "claim")
    same("circuit size", rust["k"], browser["k"], record["k"])
    same("verifier key", record["bundleVerifierKeySha256"], states["verifierKeySha256"])
    same("circuit", rust["circuitSha256"], record["bundleCircuitSha256"], states["circuitSha256"])
    same("plan", rust["impactSha256"], record["bundleImpactSha256"])
    same("bundle", rust["manifestSha256"], browser["manifestSha256"],
         record["bundleManifestSha256"])
    same("parameters", rust["parametersSha256"], browser["parametersSha256"],
         record["proofParametersSha256"])
    digests("measured files", *(record[name] for name in (
        "browserWasmSha256", "providerSha256", "bundleManifestSha256", "bundleImpactSha256",
        "proofParametersSha256")))


def check_transactions(host, deployment, call, observed, states):
    """The deployment and call finalized in order, and the node holds the recorded states."""
    for event, receipt, name in (("Deploy", deployment, "deployment"), ("Call", call, "call")):
        same(f"{host} {name} event", receipt["event"], event)
        same(f"{host} {name} block", receipt["blockHash"], receipt["finalizedHash"])
        same(f"{host} {name} state", receipt["contractStateSha256"], observed[name]["sha256"],
             states[f"{name}Sha256"])
        same(f"{host} {name} state size", observed[name]["bytes"], states["stateBytes"])
        digests(f"{host} {name}", receipt["transactionId"], receipt["blockHash"],
                receipt["contractAddress"])
    same(f"{host} contract", deployment["contractAddress"], call["contractAddress"])
    later(f"{host} transactions", deployment["finalizedHeight"], call["finalizedHeight"])


def check_node_rows(host, deployment, call, rows):
    """The finalized events name the same inclusion as each receipt."""
    for event, receipt, name in (("Deploy", deployment, "deployment"), ("Call", call, "call")):
        row = rows[name]
        same(f"{host} {name} finalized event", row["event"], f"Contract{event}")
        same(f"{host} {name} finalized outcome", row["outcome"], "TxApplied")
        same(f"{host} {name} finalized height", str(row["height"]), str(receipt["height"]))
        same(f"{host} {name} finalized state", row["stateSha256"], receipt["contractStateSha256"])
        same(f"{host} {name} finalized state size", row["stateBytes"],
             receipt["contractStateBytes"])
        for field in ("transactionId", "contractAddress", "blockHash", "extrinsicHash",
                      "extrinsicIndex"):
            same(f"{host} {name} finalized {field}", row[field], receipt[field])


def check_approval(rust):
    """The declined approval named its attempt and the deployed contract, and nothing else."""
    request = rust["approvalRequest"]
    fields = sorted(request) if type(request) is dict else request
    same("Rust approval request", fields, ["attemptId", "contractAddress"])
    digests("Rust approval request", request["attemptId"], request["contractAddress"])
    if request["attemptId"] == request["contractAddress"]:
        raise RecoveryError("the approval request names one value for both fields")
    same("Rust approval contract", request["contractAddress"], rust["receipt"]["contractAddress"])


def check_rust(rust, states):
    """Rust lost the acknowledgement, recovered its own transaction and committed it once."""
    recovery = rust["recovery"]
    same("Rust recovery", recovery["boundary"], "clientDroppedBeforeSubmitAck")
    digests("submitted Rust transaction", recovery["submittedSha256"])
    same("recovered Rust transaction", recovery["recoveredSha256"], recovery["submittedSha256"])
    same("Rust journal reload", recovery["journalReloaded"], True)
    same("Rust broadcast count", recovery["broadcasts"], 1)
    same("Rust exact state", rust["exactState"],
         {"bytes": states["stateBytes"], "sha256": states["callSha256"]})
    same("Rust commit order", rust["privateCommitAfterFinality"], True)
    same("Rust private revision", rust["privateRevision"], "r2")
    same("Rust callbacks", rust["providerCalls"], CALLBACKS)


def check_browser(browser, localnet):
    """Chrome restarted its worker while the call was pending and refused an altered state."""
    same("browser callbacks", browser["callbacks"], len(CALLBACKS))
    for name in ("passed", "workerRestarted"):
        same(f"browser {name}", browser[name], True)
    for name in ("pendingBeforeRestart", "recoveredWithoutReproof", "exactState",
                 "alteredStateRefused"):
        same(f"browser {name}", localnet[name], True)
    same("browser broadcast count", localnet["broadcasts"], 1)


def compare(record, states):
    rust, browser = record["rust"], record["browserResult"]
    localnet = browser["localnet"]
    check_subject(record, rust, browser, states)
    environment = record["environment"]
    if type(environment) is not dict:
        raise RecoveryError("invalid browser environment")
    same("browser version", record["browser"], environment["chrome"])
    patterns = {"system": "macOS|Linux", "architecture": "arm64|aarch64|x86_64",
                "version": r"[0-9]+(?:\.[0-9]+){1,3}(?:[-+][\w.-]+)?",
                "chrome": r"Google Chrome(?: for Testing)? [0-9]+(?:\.[0-9]+){3}"}
    same("environment fields", sorted(environment), sorted(patterns))
    for field, pattern in patterns.items():
        if type(environment[field]) is not str or not re.fullmatch(pattern, environment[field]):
            raise RecoveryError(f"invalid browser environment {field}")
    check_transactions("Rust", rust["deployment"], rust["receipt"],
                       record["nodeStates"]["rust"], states)
    check_transactions("browser", localnet["deployment"], localnet["receipt"],
                       record["nodeStates"]["browser"], states)
    for name in ("transactionId", "contractAddress"):
        if rust["receipt"][name] == localnet["receipt"][name]:
            raise RecoveryError(f"both hosts name one {name}")
    check_node_rows("Rust", rust["deployment"], rust["receipt"], record["nodeTransactions"]["rust"])
    check_node_rows("browser", localnet["deployment"], localnet["receipt"],
                    record["nodeTransactions"]["browser"])
    check_approval(rust)
    check_rust(rust, states)
    check_browser(browser, localnet)
    same("private result", rust["sourceResult"], rust["privateValue"], str(browser["result"]))
    for host, report in (("Rust", rust), ("browser", localnet)):
        same(f"{host} declined approval", report["approvalDenied"], True)
        same(f"{host} commit count", report["privateCommits"], 1)
        same(f"{host} funding limit", report["maxDust"], MAX_DUST)


def check(record, states=None):
    """Refuse a record that lacks a field or that does not show the recovery on both hosts."""
    try:
        compare(record, states or json.loads(STATES.read_bytes()))
    except KeyError as error:
        raise RecoveryError(f"the record has no {error.args[0]}") from None


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else RECORD
    check(json.loads(path.read_bytes()))
    print("The Rust and Chrome recovery agrees with the target, the key and the states")


if __name__ == "__main__":
    try:
        main()
    except RecoveryError as error:
        sys.exit(str(error))
