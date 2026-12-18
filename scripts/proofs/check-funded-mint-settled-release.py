#!/usr/bin/env python3
"""Check independently pinned public evidence for the funded mint release."""
import argparse
from pathlib import Path
import runpy


DUST = runpy.run_path(str(Path(__file__).with_name("check-funded-mint-dust.py")))
ADAPTER = DUST["ADAPTER"]
ReplayError = DUST["ReplayError"]
require = DUST["require"]
sha256 = DUST["sha256"]
canonical_bytes = DUST["canonical_bytes"]
MAX_CAPTURE_BYTES = DUST["MAX_CAPTURE_BYTES"]
RELEASE_MARKER = b"NOCTIUM_MINT_SETTLED_RELEASE_PUBLIC"
RECEIPT_IDENTITIES = ("transactionId", "extrinsicBlake2b256", "intentId")
RELEASE_CHECKS = ("claimChecked", "membershipChecked")


def check_capture(raw: bytes, expected_pin: str) -> dict:
    require(0 < len(raw) <= MAX_CAPTURE_BYTES, "invalid public mint capture size")
    ADAPTER["checked_hex"](expected_pin, "capture SHA-256")
    require(sha256(raw) == expected_pin, "public mint capture pin mismatch")

    lines = raw.split(b"\n")
    require(len(lines) == 4 and lines[-1] == b"", "expected three public mint records")
    release_marker, _, release_payload = lines[0].partition(b"=")
    require(release_marker == RELEASE_MARKER and
            lines[1].startswith(DUST["DUST_MARKER"] + b"=") and
            lines[2].startswith(DUST["FUNDED_MARKER"] + b"="),
            "wrong funded mint release marker or order")

    # The full capture pin authenticates this exact suffix. Reuse the existing
    # historical format validator for the DUST and funded receipt association.
    suffix = b"\n".join(lines[1:])
    report, _ = DUST["read_capture"](suffix, sha256(suffix))
    report_pin = report["canonicalReportSha256"]
    release = DUST["marker_object"](release_payload)
    require(release.keys() == {"schemaVersion", "reportSha256", *RECEIPT_IDENTITIES, *RELEASE_CHECKS} and
            type(release["schemaVersion"]) is int and release["schemaVersion"] == 1,
            "public settled mint release schema mismatch")
    require(release["reportSha256"] == report_pin, "settled release names a different funded report")

    mint = report["receipts"]["claimMintAndMint"]
    for field in RECEIPT_IDENTITIES:
        expected = ADAPTER["checked_hex"](mint.get(field), "linked mint " + field)
        require(release[field] == expected, "settled release names a different mint " + field)
    for field in RELEASE_CHECKS:
        require(release[field] is True, "settled release check did not pass: " + field)
    return {
        "status": "passed",
        "scope": "offline verification of pinned funded mint release checks and receipt linkage",
        "releaseApproved": False,
        "captureSha256": expected_pin,
        "reportSha256": report_pin,
        **{field: True for field in RELEASE_CHECKS},
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("capture", type=Path, help="stdout from the funded producer with --include-release --include-dust")
    parser.add_argument("--sha256", required=True, help="independently reviewed SHA-256 of the complete capture")
    args = parser.parse_args()
    try:
        with args.capture.open("rb") as source:
            raw = source.read(MAX_CAPTURE_BYTES + 1)
    except OSError:
        parser.error("cannot read public mint capture")
    try:
        result = check_capture(raw, args.sha256)
    except ReplayError as error:
        parser.error(str(error))
    print(canonical_bytes(result).decode("utf-8"))


if __name__ == "__main__":
    main()
