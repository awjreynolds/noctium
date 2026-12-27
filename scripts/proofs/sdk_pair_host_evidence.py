#!/usr/bin/env python3
"""Validate public Node and browser PairWitness recovery evidence."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
REPLAY = runpy.run_path(str(HERE / "replay-sdk-pair-witness-call.py"))
PUBLIC_AUDIT = runpy.run_path(str(HERE / "audit-sdk-pair-witness.py"))
ROOT = REPLAY["ROOT"]
AUDIT = REPLAY["AUDIT"]
FIELDS = AUDIT["FIELDS"]
HOST_FIELDS = {"deployment", "call", "broadcasts", "recoveries"}
BROWSER_FIELDS = HOST_FIELDS | {"passed", "workerRestarted"}
RETAINED_AUDIT = "docs/development/sdk-pair-witness-audit.json"
RETAINED_AUDIT_PIN = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("pairs")["sdk-pair-witness-audit"]


def require(condition, message):
    if not condition:
        raise ValueError("invalid PairWitness host evidence: " + message)


def retained_runs():
    """Load and validate both signed-off native runs, returning their public pairs and state pins."""
    retained = PUBLIC_AUDIT["retained_report"]()
    operation = REPLAY["OPERATION"]
    source = {
        "sourceSha256": retained["sourceSha256"],
        "manifestSha256": retained["compilerManifestSha256"],
        "files": {
            operation + ".impact.json": retained["impactSha256"],
            operation + ".zkir": retained["circuitSha256"],
            operation + ".witness.json": retained["witnessBindingSha256"],
            operation + ".witness.control.json": retained["witnessControlSha256"],
        },
    }
    native = REPLAY["check_retained"](source)
    native_pair = PUBLIC_AUDIT["project"](native)

    raw = REPLAY["SDK"]["ART"]["safe_artifact"](ROOT, RETAINED_AUDIT, "retained PairWitness audit")[1]
    require(sha256(raw).hexdigest() == RETAINED_AUDIT_PIN, "changed retained PairWitness audit")
    audit_report = REPLAY["SDK"]["ART"]["strict_json"](raw, RETAINED_AUDIT)
    audited_pair = PUBLIC_AUDIT["validate_audit_report"](audit_report)

    state_pins = {
        "Deploy": native["deployment"]["contractStateSha256"],
        "Call": native["receipt"]["contractStateSha256"],
    }
    state_bytes = {
        "Deploy": native["deployment"]["contractStateBytes"],
        "Call": native["receipt"]["contractStateBytes"],
    }
    return native_pair, audited_pair, state_pins, state_bytes


def validate_host(report, browser, start):
    """Validate one host report and return only the public rows accepted by the Rust auditor."""
    require(type(browser) is bool, "browser selector")
    expected = BROWSER_FIELDS if browser else HOST_FIELDS
    require(type(report) is dict and set(report) == expected, "host fields")
    if browser:
        require(report["passed"] is True and report["workerRestarted"] is True, "browser restart")
    require(type(report["broadcasts"]) is int and report["broadcasts"] == 1, "broadcast count")
    require(type(report["recoveries"]) is int and report["recoveries"] == 1, "recovery count")

    _, _, state_pins, state_bytes = retained_runs()
    rows = (report["deployment"], report["call"])
    projected = []
    for row, event in zip(rows, ("Deploy", "Call"), strict=True):
        require(type(row) is dict and set(row) == FIELDS | {"contractStateBytes"},
                "receipt fields")
        public_row = {field: row[field] for field in FIELDS}
        AUDIT["validate_row"](public_row, event, state_pins[event])
        require(type(row["contractStateBytes"]) is int
                and row["contractStateBytes"] == state_bytes[event], "contract state length")
        projected.append(public_row)

    pair = {"deployment": projected[0], "call": projected[1]}
    AUDIT["after_start"](pair, start)
    AUDIT["distinct_receipts"](pair["deployment"], pair["call"])
    require(pair["deployment"]["contractAddress"] == pair["call"]["contractAddress"]
            and AUDIT["number"](pair["deployment"]["finalizedHeight"])
            < AUDIT["number"](pair["call"]["height"]), "deployment and call order")
    return pair


def validate_distinct(pairs):
    """Reject reused contracts or receipt identities across hosts and retained native runs."""
    require(type(pairs) is list, "pairs must be a list")
    native_pair, audited_pair, state_pins, _ = retained_runs()
    all_pairs = [*pairs, native_pair, audited_pair]
    addresses = []
    receipts = []
    for pair in all_pairs:
        require(type(pair) is dict and set(pair) == {"deployment", "call"}, "pair fields")
        deployment, call = pair["deployment"], pair["call"]
        for row, event in ((deployment, "Deploy"), (call, "Call")):
            require(type(row) is dict and set(row) == FIELDS, "projected receipt fields")
            AUDIT["validate_row"](row, event, state_pins[event])
            receipts.append(row)
        require(deployment["contractAddress"] == call["contractAddress"]
                and AUDIT["number"](deployment["finalizedHeight"]) < AUDIT["number"](call["height"]),
                "deployment and call order")
        addresses.append(deployment["contractAddress"])

    require(len(addresses) == len(set(addresses)), "reused contract address across pairs")
    for first, second in combinations(receipts, 2):
        AUDIT["distinct_receipts"](first, second)


if __name__ == "__main__":
    raise SystemExit("import validate_host and validate_distinct from this module")
