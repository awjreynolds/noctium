#!/usr/bin/env python3
"""Check the shape and externally reviewed pins of a public K9 SDK receipt report offline."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys


import private_claim_handoff as handoff
from private_claim_handoff import CALL_RECOVERY


# The funded Rust client links its runtime into the executable. The offline
# proof report supplies a separate Rust runtime pin under its own schema.
RECEIPT_BINARIES = handoff.K9["BINARIES"] | {"rust": {"rustTests"}}
SUFFIX_MODES = {f"{host}-recovery-suffix": {host} for host in RECEIPT_BINARIES}
RECOVERY_MODES = {f"{host}-recovery": {host} for host in RECEIPT_BINARIES} | SUFFIX_MODES
HOSTS = {
    "both": {"swift", "android"},
    "swift": {"swift"},
    "android": {"android"},
    "rust-cpp": {"rust", "cpp"},
    "rust": {"rust"},
    "cpp": {"cpp"},
    "all": {"swift", "android", "rust", "cpp"},
    **RECOVERY_MODES,
}
REPORT_FIELDS = {"mode", "operation", "k", "manifestSha256", "compilerDigest", "auditorSha256", "hosts"}
HOST_FIELDS = {"start", "receipts", "binaries"}
INVALID = "invalid retained PrivateClaim K9 SDK receipt report"
MAX_REPORT = 16 * 1024


def require(ok):
    if not ok:
        raise ValueError(INVALID)


def exact_keys(value, fields):
    require(type(value) is dict and value.keys() == fields)


def supported_binaries(hosts):
    return set().union(*(RECEIPT_BINARIES[host] for host in hosts))


def review_with_pairs(raw, pin, *, mode, auditor_pin, binary_pins):
    """Bind a report to reviewed digests and return its summary and validated receipt pairs."""
    try:
        require(type(raw) is bytes and len(raw) <= MAX_REPORT)
        require(handoff.digest(pin) and sha256(raw).hexdigest() == pin and handoff.digest(auditor_pin))
        hosts = HOSTS[mode]
        recovery = mode in RECOVERY_MODES
        exact_keys(binary_pins, supported_binaries(hosts))
        require(all(handoff.digest(value) for value in binary_pins.values()))
        report = json.loads(raw.decode("utf-8"), object_pairs_hook=handoff.K7["unique"])
        exact_keys(report, REPORT_FIELDS)
        exact_keys(report["hosts"], hosts)

        reference = handoff.reviewed_record()
        require(report["mode"] == "disposableDevelopmentReplay"
                and report["operation"] == reference["operation"] == "PrivateClaim.claim"
                and type(report["k"]) is int and report["k"] == 9
                and report["manifestSha256"] == reference["material"]["manifestSha256"]
                and report["auditorSha256"] == auditor_pin
                and handoff.digest(report["compilerDigest"])
                and report["compilerDigest"] == reference["specification"]["compilerDigest"]
                and reference["specification"]["policy"]["genesis"] == handoff.K7["GENESIS"])
        states = {row["event"]: row["contractStateSha256"] for row in reference["audit"]["observations"]}

        pairs = []
        for host, result in report["hosts"].items():
            if recovery:
                extra = {"publicStatementSuffix"} if mode in SUFFIX_MODES else set()
                exact_keys(result, HOST_FIELDS | {"recovery"} | extra)
                if mode in SUFFIX_MODES:
                    require(handoff.encode(result["publicStatementSuffix"]) == handoff.encode(handoff.PUBLIC_SUFFIX))
                require(handoff.encode(result["recovery"]) == handoff.encode(CALL_RECOVERY))
            else:
                exact_keys(result, HOST_FIELDS)
            fields = RECEIPT_BINARIES[host]
            exact_keys(result["binaries"], fields)
            require(result["binaries"] == {name: binary_pins[name] for name in fields})
            pair = handoff.project(result["receipts"], result["start"])
            require(handoff.digest(result["start"]["blockHash"]))
            require(all(row["contractStateSha256"] == states[row["event"]] for row in pair.values()))
            pairs.append(pair)
        require(len({pair["call"]["contractAddress"] for pair in pairs}) == len(pairs))
        for name in ("transactionId", "extrinsicHash", "intentId"):
            require(len({row[name] for pair in pairs for row in pair.values()}) == 2 * len(pairs))
    except (OSError, ValueError, TypeError, LookupError, RecursionError):
        raise ValueError(INVALID) from None
    summary = {"reportSha256": pin, "checkedHosts": sorted(hosts), "checkedReceipts": 2 * len(pairs)}
    if recovery:
        summary["checkedRecovery"] = dict(CALL_RECOVERY)
    if mode in SUFFIX_MODES:
        summary["publicStatementSuffix"] = dict(handoff.PUBLIC_SUFFIX)
    return summary, pairs


def review(raw, pin, *, mode, auditor_pin, binary_pins):
    summary, _ = review_with_pairs(raw, pin, mode=mode, auditor_pin=auditor_pin, binary_pins=binary_pins)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path)
    parser.add_argument("--sha256", required=True, help="caller-reviewed SHA-256 of the report bytes")
    parser.add_argument("--mode", choices=HOSTS, required=True, help="expected set of recorded SDK hosts")
    parser.add_argument("--auditor-sha256", required=True, help="caller-reviewed receipt auditor SHA-256")
    parser.add_argument("--binary-sha256", action="append", required=True, metavar="NAME=SHA256",
                        help="caller-reviewed SHA-256 for each selected host binary")
    args = parser.parse_args()
    try:
        binary_pins = {}
        for item in args.binary_sha256:
            name, separator, value = item.partition("=")
            require(separator and name not in binary_pins)
            binary_pins[name] = value
        require(args.report.is_file())
        with args.report.open("rb") as stream:
            raw = stream.read(MAX_REPORT + 1)
        result = review(raw, args.sha256, mode=args.mode, auditor_pin=args.auditor_sha256, binary_pins=binary_pins)
    except (OSError, ValueError):
        sys.exit(INVALID)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
