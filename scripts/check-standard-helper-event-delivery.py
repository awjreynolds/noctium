#!/usr/bin/env python3
"""Replay retained finalized helper logs at the offline consumer boundary."""

import argparse
import copy
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
STEM = "StandardEvents.Token.logHelperSpend"
ORDER = {"active": [8, 0, 9], "inactive": [8, 9]}


class ReplayError(ValueError):
    pass


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ReplayError(reason)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_json(path: Path) -> dict:
    return json.loads(path.read_text())


def check_artifacts(receipt: dict, artifact_dir: Path) -> None:
    require(receipt["profile"] == "midnight-ledger-9-zkir-3.2.1", "wrong profile")
    require(receipt["artifacts"]["entrypoint"] == "logHelperSpend", "wrong entrypoint")
    require(receipt["checks"]["exactFinalizedEventBytesChecked"] is True,
            "finalized bytes were not checked at capture")
    source = ROOT / receipt["compiler"]["leanSource"]
    require(sha256(source.read_bytes()) == receipt["compiler"]["sourceSha256"],
            "source digest differs from finalized receipt")
    for suffix, pin in [
        ("impact.json", receipt["artifacts"]["impactPlanSha256"]),
        ("zkir", receipt["artifacts"]["circuitSha256"]),
    ]:
        artifact = artifact_dir / f"{STEM}.{suffix}"
        require(sha256(artifact.read_bytes()) == pin, f"{suffix} digest differs from receipt")


def check_delivery(receipt: dict, delivery: dict) -> None:
    require(delivery["schemaVersion"] == 1, "wrong delivery schema")
    require(delivery["contractAddress"] == receipt["receipts"]["contractAddress"],
            "wrong contract address")
    require(delivery["entrypoint"] == receipt["artifacts"]["entrypoint"],
            "wrong delivered entrypoint")
    for outcome, tags in ORDER.items():
        captured = receipt["receipts"][outcome]
        delivered = delivery["calls"][outcome]
        for field in ("height", "blockHash", "transactionId"):
            require(delivered[field] == captured[field],
                    f"{outcome} finalization {field} differs")
        actual = delivered["events"]
        expected = captured["events"]
        require(len(actual) == len(expected) == len(tags),
                f"{outcome} event count differs")
        for index, (event, pin, tag) in enumerate(zip(actual, expected, tags, strict=True)):
            prefix = f"{outcome} event {index}"
            require(event["version"] == pin["version"] == 1,
                    f"{prefix} version differs")
            require(event["tag"] == pin["tag"] == tag,
                    f"{prefix} tag or order differs")
            payload_hex = event["payloadHex"]
            require(isinstance(payload_hex, str), f"{prefix} payload is not hex")
            try:
                payload = bytes.fromhex(payload_hex)
            except ValueError as error:
                raise ReplayError(f"{prefix} payload is not hex") from error
            require(payload.hex() == payload_hex, f"{prefix} payload hex is not canonical")
            require(len(payload) == pin["payloadLength"], f"{prefix} payload width differs")
            require(sha256(payload) == pin["payloadSha256"],
                    f"{prefix} full payload digest differs")


def expect_rejection(receipt: dict, delivery: dict, reason: str) -> None:
    try:
        check_delivery(receipt, delivery)
    except ReplayError as error:
        require(reason in str(error), f"wrong rejection: {error}")
    else:
        raise ReplayError(f"mutation accepted: {reason}")


def check_mutations(receipt: dict, original: dict) -> None:
    changed = copy.deepcopy(original)
    changed["calls"]["active"]["events"][1]["payloadHex"] = "ff" + (
        changed["calls"]["active"]["events"][1]["payloadHex"][2:]
    )
    expect_rejection(receipt, changed, "full payload digest")

    for field, replacement in [
        ("transactionId", "0" * 64),
        ("blockHash", "0" * 64),
        ("height", 64919),
    ]:
        changed = copy.deepcopy(original)
        changed["calls"]["active"][field] = replacement
        expect_rejection(receipt, changed, f"finalization {field}")

    changed = copy.deepcopy(original)
    changed["calls"]["active"]["events"][0:2] = reversed(
        changed["calls"]["active"]["events"][0:2]
    )
    expect_rejection(receipt, changed, "tag or order")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifacts", type=Path, required=True,
                        help="fresh StandardEvents Lean artifact directory")
    parser.add_argument("--receipt", type=Path,
                        default=ROOT / "tests/standard-helper-event-localnet-evidence.json")
    parser.add_argument("--delivery", type=Path,
                        default=ROOT / "tests/standard-helper-event-delivery.json")
    args = parser.parse_args()
    receipt_bytes = args.receipt.read_bytes()
    receipt = json.loads(receipt_bytes)
    delivery = read_json(args.delivery)
    require(sha256(receipt_bytes) == delivery["sourceReceiptSha256"],
            "retained receipt digest differs")
    check_artifacts(receipt, args.artifacts)
    check_delivery(receipt, delivery)
    check_mutations(receipt, delivery)
    print("Finalized helper replay: active 3 logs, inactive 2 logs, exact identities and digests; 5 mutations rejected")


if __name__ == "__main__":
    main()
