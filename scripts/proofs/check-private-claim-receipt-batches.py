#!/usr/bin/env python3
"""Check distinct public K9 receipt identities across retained development batches."""

import argparse
import json
from pathlib import Path
import runpy

import private_claim_handoff as handoff


RECEIPT = runpy.run_path(str(handoff.PROOFS / "check-private-claim-receipt-report.py"))
INVALID = "invalid retained PrivateClaim K9 receipt batch comparison"


def require(condition):
    if not condition:
        raise ValueError(INVALID)


def compare(mobile_raw, desktop_raw, *, mobile_pin, desktop_pin, mobile_auditor_pin,
            desktop_auditor_pin, mobile_binary_pins, desktop_binary_pins,
            recovery_raw=None, recovery_pin=None, recovery_auditor_pin=None, recovery_binary_pins=None):
    try:
        mobile = RECEIPT["review"](mobile_raw, mobile_pin, mode="both",
                                   auditor_pin=mobile_auditor_pin, binary_pins=mobile_binary_pins)
        desktop = RECEIPT["review"](desktop_raw, desktop_pin, mode="rust-cpp",
                                    auditor_pin=desktop_auditor_pin, binary_pins=desktop_binary_pins)
        batches = {"mobile": mobile, "desktop": desktop}
        raw_reports = [mobile_raw, desktop_raw]
        recovery_args = (recovery_raw, recovery_pin, recovery_auditor_pin, recovery_binary_pins)
        if any(value is not None for value in recovery_args):
            require(all(value is not None for value in recovery_args))
            batches["recovery"] = RECEIPT["review"](
                recovery_raw, recovery_pin, mode="rust-recovery", auditor_pin=recovery_auditor_pin,
                binary_pins=recovery_binary_pins,
            )
            raw_reports.append(recovery_raw)
        reports = [json.loads(raw, object_pairs_hook=handoff.K7["unique"]) for raw in raw_reports]
        pairs = [host["receipts"] for report in reports for host in report["hosts"].values()]
        addresses = {pair["deployment"]["contractAddress"] for pair in pairs}
        rows = [row for pair in pairs for row in pair.values()]
        expected_pairs = sum(len(batch["checkedHosts"]) for batch in batches.values())
        expected_rows = 2 * expected_pairs
        require(len(addresses) == expected_pairs and len(rows) == expected_rows)
        for field in ("transactionId", "intentId", "extrinsicHash"):
            require(len({row[field] for row in rows}) == expected_rows)
    except (OSError, ValueError, TypeError, LookupError, RecursionError):
        raise ValueError(INVALID) from None
    return {
        **batches,
        "checkedAddresses": len(addresses),
        "checkedReceipts": len(rows),
        "publicStateSha256": {event: pin for event, (_, pin) in handoff.STATE.items()},
        "publicStateBytes": {event: size for event, (size, _) in handoff.STATE.items()},
    }


def read_report(path):
    require(path.is_file() and not path.is_symlink())
    with path.open("rb") as stream:
        return stream.read(RECEIPT["MAX_REPORT"] + 1)


def binary_pins(items):
    pins = {}
    for item in items:
        name, separator, pin = item.partition("=")
        require(separator and name not in pins)
        pins[name] = pin
    return pins


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for batch in ("mobile", "desktop", "recovery"):
        required = batch != "recovery"
        parser.add_argument(f"--{batch}-receipts", type=Path, required=required)
        parser.add_argument(f"--{batch}-receipts-sha256", required=required)
        parser.add_argument(f"--{batch}-auditor-sha256", required=required)
        parser.add_argument(f"--{batch}-binary-sha256", action="append", metavar="NAME=SHA256", required=required)
    args = parser.parse_args()
    try:
        recovery = (args.recovery_receipts, args.recovery_receipts_sha256,
                    args.recovery_auditor_sha256, args.recovery_binary_sha256)
        require(all(value is None for value in recovery) or all(value is not None for value in recovery))
        result = compare(
            read_report(args.mobile_receipts), read_report(args.desktop_receipts),
            mobile_pin=args.mobile_receipts_sha256, desktop_pin=args.desktop_receipts_sha256,
            mobile_auditor_pin=args.mobile_auditor_sha256, desktop_auditor_pin=args.desktop_auditor_sha256,
            mobile_binary_pins=binary_pins(args.mobile_binary_sha256),
            desktop_binary_pins=binary_pins(args.desktop_binary_sha256),
            recovery_raw=read_report(args.recovery_receipts) if args.recovery_receipts is not None else None,
            recovery_pin=args.recovery_receipts_sha256, recovery_auditor_pin=args.recovery_auditor_sha256,
            recovery_binary_pins=binary_pins(args.recovery_binary_sha256)
            if args.recovery_binary_sha256 is not None else None,
        )
    except (OSError, ValueError):
        raise SystemExit(INVALID) from None
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
