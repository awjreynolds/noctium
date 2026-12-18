#!/usr/bin/env python3
"""Check distinct public K9 receipt identities across the desktop and mobile batches."""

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
            desktop_auditor_pin, mobile_binary_pins, desktop_binary_pins):
    try:
        mobile = RECEIPT["review"](mobile_raw, mobile_pin, mode="both",
                                   auditor_pin=mobile_auditor_pin, binary_pins=mobile_binary_pins)
        desktop = RECEIPT["review"](desktop_raw, desktop_pin, mode="rust-cpp",
                                    auditor_pin=desktop_auditor_pin, binary_pins=desktop_binary_pins)
        reports = [json.loads(raw, object_pairs_hook=handoff.K7["unique"])
                   for raw in (mobile_raw, desktop_raw)]
        pairs = [host["receipts"] for report in reports for host in report["hosts"].values()]
        addresses = {pair["deployment"]["contractAddress"] for pair in pairs}
        rows = [row for pair in pairs for row in pair.values()]
        require(len(addresses) == 4 and len(rows) == 8)
        for field in ("transactionId", "intentId", "extrinsicHash"):
            require(len({row[field] for row in rows}) == 8)
    except (OSError, ValueError, TypeError, LookupError, RecursionError):
        raise ValueError(INVALID) from None
    return {
        "mobile": mobile,
        "desktop": desktop,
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
    for batch in ("mobile", "desktop"):
        parser.add_argument(f"--{batch}-receipts", type=Path, required=True)
        parser.add_argument(f"--{batch}-receipts-sha256", required=True)
        parser.add_argument(f"--{batch}-auditor-sha256", required=True)
        parser.add_argument(f"--{batch}-binary-sha256", action="append", metavar="NAME=SHA256", required=True)
    args = parser.parse_args()
    try:
        result = compare(
            read_report(args.mobile_receipts), read_report(args.desktop_receipts),
            mobile_pin=args.mobile_receipts_sha256, desktop_pin=args.desktop_receipts_sha256,
            mobile_auditor_pin=args.mobile_auditor_sha256, desktop_auditor_pin=args.desktop_auditor_sha256,
            mobile_binary_pins=binary_pins(args.mobile_binary_sha256),
            desktop_binary_pins=binary_pins(args.desktop_binary_sha256),
        )
    except (OSError, ValueError):
        raise SystemExit(INVALID) from None
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
