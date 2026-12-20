#!/usr/bin/env python3
"""Check externally pinned native K7 receipts and optional SDK receipts offline.

The reviewed file digests bind each host to its recorded binaries and receipts.
No offline check replays a node, verifies inclusion, or observes private commits.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
TESTS = HERE.parents[1] / "sdk/typescript/test"
sys.path.insert(0, str(TESTS))
try:
    from replay_corpus import (
        CALL_HOST_NAME, CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME, EDITION, FINALITY,
        FOLLOWUP_NAME, INTERRUPTED_NAME, PROCESS_NAME,
        TARGET_REUSE_NAME, TRANSACTION_HOST_NAME,
        receipt_chains, retained_receipt_scenario,
    )
    from scalar_review import PIN as REVIEW_PIN
    SDK = runpy.run_path(str(TESTS / "check-scalar-profile.py"))
finally:
    sys.path.pop(0)

BASE = {"rust", "cpp"}
MOBILE = {"swift": "macOS arm64", "android": "AOSP Android 35 ARM64 emulator"}
BINARIES = {"auditor", "rust", "runtime", "cpp"}
PACKAGES = {"swiftRuntime", "swiftTests", "androidAar", "androidApk"}
LOSS_PACKAGES = {"swiftLossRuntime", "swiftLossTests", "androidLossAar", "androidLossApk"}
OP = "TypedWitness.ScalarWitness.claim"


def require(ok):
    if not ok:
        raise ValueError("invalid retained K7 audit")


def pinned(raw, pin):
    require(type(raw) is bytes and type(pin) is str and hashlib.sha256(raw).hexdigest() == pin)
    return json.loads(raw.decode("utf-8"), object_pairs_hook=FINALITY["unique"])


def exact(record, fixed, others=()):
    require(type(record) is dict and record.keys() == fixed.keys() | set(others))
    require(all(type(record[k]) is type(v) and record[k] == v for k, v in fixed.items()))


def subject():
    # Read independent development pins, never the live producer's constants.
    edition = pinned(EDITION["TRANSACTION_HOST_RECORD"].read_bytes(), EDITION["TRANSACTION_HOST_RECORD_PIN"])
    rows = pinned(SDK["RECORD"].read_bytes(), SDK["REPLAY_PIN"])
    operation = rows[0]["operationProfile"]
    artifacts = edition["artifacts"]["sha256"]
    require(edition["releaseApproved"] is False and edition["operation"] == operation["operation"] == OP
            and edition["target"]["name"] == "midnight-ledger-9-zkir-3.2.1"
            and operation["targetSha256"] == edition["target"]["sha256"]
            and operation["registrySha256"] == edition["registrySha256"]
            and operation["planSha256"] == artifacts[OP + ".impact.json"]
            and edition["processorComparison"]["k"] == 7)
    identity = dict(profile=edition["target"]["name"], entrypoint=OP, k=7,
                    genesis=FINALITY["GENESIS"], parametersSha256=FINALITY["SRS"],
                    manifestSha256=operation["manifestSha256"], impactSha256=operation["planSha256"],
                    circuitSha256=artifacts[OP + ".zkir"],
                    witnessControlSha256=artifacts[OP + ".witness.control.json"])
    return identity, edition["profileSha256"], rows


def native_pairs(record, identity, base_only, drop_package_submit, single_mobile):
    mobile = MOBILE if single_mobile is None else {single_mobile: MOBILE[single_mobile]}
    hosts = BASE if base_only else BASE | mobile.keys()
    expected = dict(identity, preflightOnly=False, privateValueMatchedAfterFinality=True)
    fields = {"starts", "receipts", "binaries"}
    if base_only:
        expected.update(callbacksPerHost=5, recoveredSameTransactionAfterLostAcknowledgement=True)
    else:
        expected.update(recoveredSameTransaction=True)
        fields.add("recovery")
    exact(record, expected, fields)
    for key in fields - {"binaries"}:
        exact(record[key], {}, hosts)
    if not base_only:
        for host in BASE:
            exact(record["recovery"][host], dict(boundary="lostSubmitAcknowledgement", callbacks=5))
        for host, platform in mobile.items():
            expected = dict(boundary="acknowledgedSubmit", platform=platform, seedless=True)
            if drop_package_submit:
                expected.update(boundary="lostSubmitAcknowledgement", callSubmitDispatches=1)
            exact(record["recovery"][host], expected)
    binaries = record["binaries"]
    packages = LOSS_PACKAGES if drop_package_submit else PACKAGES
    if single_mobile is not None:
        packages = {key for key in packages if key.startswith(single_mobile)}
    exact(binaries, {}, BINARIES if base_only else BINARIES | packages)
    require(all(type(v) is str and re.fullmatch("[0-9a-f]{64}", v) and v != "0" * 64
                for v in binaries.values()) and len(set(binaries.values())) == len(binaries))
    pairs = []
    for host in hosts:
        pair = FINALITY["validate"](record["receipts"][host])
        FINALITY["after_start"](pair, record["starts"][host])
        pairs.append(pair)
    return pairs


def sdk_pairs(record, auditor, profile, rows, *, pin=None):
    require(type(record) is dict)
    name, fields = retained_receipt_scenario(record)
    if name in {
        TRANSACTION_HOST_NAME, TARGET_REUSE_NAME, FOLLOWUP_NAME, CALL_HOST_NAME, INTERRUPTED_NAME, PROCESS_NAME,
        CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME,
    }:
        require(pin == SDK["HEAD_REPORTS"][name])
    else:
        fields.update(lostInitialPersistAcknowledgementRecoveredOnBothHosts=True,
                      lostPrivateCommitAcknowledgementRecoveredOnBothHosts=True,
                      preparedCancellationDurableOnBothHosts=True, crossedApprovalsRefusedOnBothHosts=True,
                      stalePrivateRevisionRejectedOnBothHosts=True)
    build = record["buildSha256"]
    require(build["receiptAuditor"] == auditor)
    SDK["check_qualification_inputs"](build, rows[0]["operationProfile"]["bindingSha256"], historical=True, name=name)
    for row, mode in zip(rows, ("normal", "dropped"), strict=True):
        for host in ("node", "browser"):
            row[host + "FinalizedHeight"] = record["finalizedHeads"][mode][host][0]
    projection = (json.dumps(rows, indent=2) + "\n").encode()
    exact(record, dict(fields, scope="development-replay", operation=OP, releaseApproved=False,
                       proofProfileSha256=profile, developmentReviewSha256=REVIEW_PIN,
                       localnetProjectionSha256=hashlib.sha256(projection).hexdigest()),
          {"buildSha256", "finalizedHeads"})
    return list(receipt_chains(fields))


def review(raw, pin, *, sdk_raw=None, sdk_pin=None, base_only=False, drop_package_submit=False,
           single_mobile=None):
    """Require caller-supplied SHA-256 for every file. Default to acknowledged package submissions."""
    try:
        require(type(base_only) is bool and type(drop_package_submit) is bool and not (base_only and drop_package_submit))
        require(single_mobile is None or
                (not base_only and not drop_package_submit and single_mobile in MOBILE))
        require((sdk_raw is None) == (sdk_pin is None))
        native = pinned(raw, pin)
        identity, profile, rows = subject()
        pairs = native_pairs(native, identity, base_only, drop_package_submit, single_mobile)
        result = dict(nativeAuditSha256=pin, nativeHosts=sorted(native["receipts"]), releaseApproved=False)
        if sdk_raw is not None:
            sdk = pinned(sdk_raw, sdk_pin)
            pairs.extend(sdk_pairs(sdk, native["binaries"]["auditor"], profile, rows, pin=sdk_pin))
            result["sdkAuditSha256"] = sdk_pin
        require(len({pair["call"]["contractAddress"] for pair in pairs}) == len(pairs))
        receipts = [row for pair in pairs for row in pair.values()]
        for key in ("transactionId", "extrinsicHash"):
            require(len({row[key] for row in receipts}) == len(receipts))
        return dict(result, comparedDeployments=len(pairs), comparedReceipts=len(receipts))
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, RecursionError):
        raise ValueError("invalid retained K7 audit") from None


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path)
    parser.add_argument("--sha256", required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--base-only", action="store_true", help="require the Rust and C++ report only")
    mode.add_argument("--single-mobile", choices=sorted(MOBILE),
                      help="require Rust, C++ and exactly the named mobile package")
    mode.add_argument("--drop-package-submit", action="store_true",
                      help="require lost call submission acknowledgements on Swift and Android")
    parser.add_argument("--sdk", type=Path)
    parser.add_argument("--sdk-sha256")
    args = parser.parse_args()
    try:
        result = review(args.report.read_bytes(), args.sha256, base_only=args.base_only,
                        drop_package_submit=args.drop_package_submit, single_mobile=args.single_mobile,
                        sdk_raw=args.sdk.read_bytes() if args.sdk else None, sdk_pin=args.sdk_sha256)
    except (OSError, ValueError):
        sys.exit("invalid retained K7 audit")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
