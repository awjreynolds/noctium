#!/usr/bin/env python3
"""Check distinct public K9 receipt identities across retained development batches."""

import argparse
import json
from pathlib import Path
import runpy

import private_claim_handoff as handoff


RECEIPT = runpy.run_path(str(handoff.PROOFS / "check-private-claim-receipt-report.py"))
INVALID = "invalid retained PrivateClaim K9 receipt batch comparison"


class ComparisonError(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise ComparisonError(f"{INVALID}: {reason}")


def compare(mobile_raw, desktop_raw, *, mobile_pin, desktop_pin, mobile_auditor_pin,
            desktop_auditor_pin, mobile_binary_pins, desktop_binary_pins, recovery_reports=(),
            require_all_public_suffixes=False):
    try:
        review = RECEIPT["review_with_pairs"]
        mobile, pairs = review(mobile_raw, mobile_pin, mode="both",
                               auditor_pin=mobile_auditor_pin, binary_pins=mobile_binary_pins)
        desktop, desktop_pairs = review(desktop_raw, desktop_pin, mode="rust-cpp",
                                        auditor_pin=desktop_auditor_pin, binary_pins=desktop_binary_pins)
        pairs.extend(desktop_pairs)
        batches = {"mobile": mobile, "desktop": desktop}
        recovery = {}
        suffix_auditors = {}
        for mode, raw, pin, auditor_pin, binary_pins in recovery_reports:
            require(mode in RECEIPT["RECOVERY_MODES"], "recovery mode")
            require(mode not in recovery, "duplicate recovery mode")
            recovery[mode], recovered_pairs = review(raw, pin, mode=mode, auditor_pin=auditor_pin,
                                                     binary_pins=binary_pins)
            pairs.extend(recovered_pairs)
            if mode in RECEIPT["SUFFIX_MODES"]:
                suffix_auditors[mode] = auditor_pin
        if recovery:
            batches["recoveryReports"] = recovery
        if require_all_public_suffixes:
            require(suffix_auditors.keys() == RECEIPT["SUFFIX_MODES"].keys(), "suffix hosts")
            require(len(set(suffix_auditors.values())) == 1, "suffix auditor")
            checked = [recovery[mode] for mode in suffix_auditors]
            suffix = checked[0]["publicStatementSuffix"]
            require(all(summary["publicStatementSuffix"] == suffix for summary in checked), "suffix mismatch")
            batches["checkedPublicStatementSuffixHosts"] = sorted(host for summary in checked
                                                                  for host in summary["checkedHosts"])
            batches["publicStatementSuffix"] = suffix
        addresses = {pair["deployment"]["contractAddress"] for pair in pairs}
        rows = [row for pair in pairs for row in pair.values()]
        require(len(addresses) == len(pairs), "reused contractAddress")
        for field in ("transactionId", "intentId", "extrinsicHash"):
            require(len({row[field] for row in rows}) == len(rows), f"reused {field}")
    except ComparisonError:
        raise
    except RECEIPT["ReportError"] as error:
        raise ComparisonError(f"{INVALID}: {error.reason}") from None
    except (OSError, ValueError, TypeError, LookupError, RecursionError):
        raise ComparisonError(f"{INVALID}: batch inputs") from None
    return {
        **batches,
        "checkedAddresses": len(addresses),
        "checkedReceipts": len(rows),
        "publicStateSha256": {event: pin for event, (_, pin) in handoff.STATE.items()},
        "publicStateBytes": {event: size for event, (size, _) in handoff.STATE.items()},
    }


def read_report(path):
    require(path.is_file(), "batch file")
    require(not path.is_symlink(), "batch link")
    with path.open("rb") as stream:
        return stream.read(RECEIPT["MAX_REPORT"] + 1)


def binary_pins(items):
    pins = {}
    for item in items:
        name, separator, pin = item.partition("=")
        require(separator, "binary argument")
        require(name not in pins, "duplicate binary")
        pins[name] = pin
    return pins


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for batch in ("mobile", "desktop"):
        parser.add_argument(f"--{batch}-receipts", type=Path, required=True)
        parser.add_argument(f"--{batch}-receipts-sha256", required=True)
        parser.add_argument(f"--{batch}-auditor-sha256", required=True)
        parser.add_argument(f"--{batch}-binary-sha256", action="append", metavar="NAME=SHA256", required=True)
    parser.add_argument("--recovery-report", action="append", nargs="+", default=[], metavar="FIELD",
                        help="repeat with MODE PATH REPORT_SHA256 AUDITOR_SHA256 NAME=SHA256 [NAME=SHA256 ...]")
    parser.add_argument("--require-all-public-suffixes", action="store_true",
                        help="require audited public statement suffixes from all four recovery hosts using one auditor")
    args = parser.parse_args()
    try:
        recovery = []
        for fields in args.recovery_report:
            require(len(fields) >= 5, "recovery arguments")
            mode, path, pin, auditor_pin, *binaries = fields
            recovery.append((mode, read_report(Path(path)), pin, auditor_pin, binary_pins(binaries)))
        result = compare(
            read_report(args.mobile_receipts), read_report(args.desktop_receipts),
            mobile_pin=args.mobile_receipts_sha256, desktop_pin=args.desktop_receipts_sha256,
            mobile_auditor_pin=args.mobile_auditor_sha256, desktop_auditor_pin=args.desktop_auditor_sha256,
            mobile_binary_pins=binary_pins(args.mobile_binary_sha256),
            desktop_binary_pins=binary_pins(args.desktop_binary_sha256),
            recovery_reports=recovery, require_all_public_suffixes=args.require_all_public_suffixes,
        )
    except (OSError, ValueError):
        raise SystemExit(INVALID) from None
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
