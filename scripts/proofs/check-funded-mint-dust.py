#!/usr/bin/env python3
"""Check a pinned DUST observation against its mint receipt without validating finality."""
import argparse
import json
from pathlib import Path
import runpy


ADAPTER = runpy.run_path(str(Path(__file__).with_name("replay-confidential-token-funded-public.py")))
ReplayError = ADAPTER["ReplayError"]
require = ADAPTER["require"]
sha256 = ADAPTER["sha256"]
canonical_bytes = ADAPTER["canonical_bytes"]
FUNDED_MARKER = b"NOCTIUM_MINT_FUNDED_PUBLIC"
DUST_MARKER = b"NOCTIUM_MINT_DUST_PUBLIC"
DUST_FIELDS = {
    "transactionId", "extrinsicBlake2b256", "fundingSegment",
    "dustSpendCount", "dustSpentSpecks", "reportSha256",
}
MAX_CAPTURE_BYTES = 64 * 1024


def unique_fields(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate public mint JSON key")
    return result


def reject_constant(_value):
    raise ReplayError("non-finite number in public mint JSON")


def marker_object(payload):
    try:
        parsed = json.loads(payload, object_pairs_hook=unique_fields, parse_constant=reject_constant)
        require(type(parsed) is dict and canonical_bytes(parsed) == payload,
                "expected canonical public mint JSON object")
    except (ValueError, RecursionError) as error:
        raise ReplayError("malformed public mint JSON") from error
    return parsed


def read_capture(raw: bytes, expected_pin: str) -> tuple[dict, dict]:
    """Read the two projections after checking their capture pin and correspondence."""
    require(0 < len(raw) <= MAX_CAPTURE_BYTES, "invalid public mint capture size")
    ADAPTER["checked_hex"](expected_pin, "capture SHA-256")
    require(sha256(raw) == expected_pin, "public mint capture pin mismatch")

    lines = [line.partition(b"=") for line in raw.splitlines()]
    require(len(lines) == 2 and {marker for marker, _, _ in lines} == {FUNDED_MARKER, DUST_MARKER},
            "expected one funded report and one DUST observation")
    objects = {marker: marker_object(payload) for marker, _, payload in lines}
    report, dust = objects[FUNDED_MARKER], objects[DUST_MARKER]
    require(type(report.get("schemaVersion")) is int and report["schemaVersion"] == 1,
            "unknown funded public report schema version")
    report_pin = ADAPTER["checked_hex"](report.get("canonicalReportSha256"), "funded report SHA-256")
    require(ADAPTER["canonical_report_sha256"](report) == report_pin,
            "funded public report canonical digest mismatch")
    require(dust.keys() == DUST_FIELDS, "public DUST observation schema mismatch")
    require(dust["reportSha256"] == report_pin, "DUST observation names a different funded report")

    receipts = report.get("receipts")
    mint = receipts.get("claimMintAndMint") if type(receipts) is dict else None
    require(type(mint) is dict and mint.get("event") == "Call",
            "missing linked mint call receipt")
    for field in ("transactionId", "extrinsicBlake2b256"):
        ADAPTER["checked_hex"](mint.get(field), "linked mint " + field)

    # The public projection adds the report digest to the producer's five fields.
    observation = {key: value for key, value in dust.items() if key != "reportSha256"}
    ADAPTER["validate_dust_observation"](
        "NOCTIUM_FUNDED_MINT_DUST=" + canonical_bytes(observation).decode("utf-8"), mint)
    return report, dust


def check_capture(raw: bytes, expected_pin: str) -> dict:
    report, _ = read_capture(raw, expected_pin)
    return {"status": "passed", "captureSha256": expected_pin,
            "scope": "DUST capture and receipt linkage only", "releaseApproved": False,
            "reportSha256": report["canonicalReportSha256"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("capture", type=Path, help="stdout from the funded producer with --include-dust")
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
