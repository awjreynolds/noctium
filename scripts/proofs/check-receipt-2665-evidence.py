#!/usr/bin/env python3
"""Build or verify the sanitized report for the pinned #2665 localnet run.

The raw replay artifacts stay in the caller's private build directory. This
script reads them only to validate byte counts, hashes and state continuity.
The manifest hash is fixed. It writes a new public report or checks that report.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
import stat
import sys
from pathlib import Path
from typing import Any, BinaryIO


STEPS = ("deployment", "initialization", "first-call", "second-call")
EVENTS = ("Deploy", "Call", "Call", "Call")
ARTIFACTS = (
    ("sealed-transaction.bin", "sealedTransaction"),
    ("pre-state.bin", "preState"),
    ("bound-predicted-state.bin", "boundPredictedState"),
    ("receipt-state.bin", "receiptState"),
)
EXPECTED_MANIFEST_SHA256 = "ff66342abfbe4758ffbefc34510e862729037323854574adacb3086a4aab2645"
CAPTURE_SHA256 = "60651ab1f5d2cd81e16e4c276aad5f968d644c8e9c9d71b18b20f5e17ddc53a3"
JOURNAL_SHA256 = "21d032223bc493965a4a4c38fa543e379e490f22d0788c7f1c082238651316e1"
REVISION = "f65cae8dc5ae56a6280701d43522f07580849dbb"
OPERATIONS = ("deploy", "initializeOwners", "tip", "tip")
CALL_REJECTIONS = ["transactionId", "inclusionBlock", "finalizationBlock", "chargedState"]


class EvidenceError(Exception):
    """A retained artifact or report failed a bounded evidence check."""


def require(condition: bool, code: str) -> None:
    if not condition:
        raise EvidenceError(code)


def parse_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        require(key not in result, "duplicate_json_key")
        result[key] = value
    return result


def open_regular(
    path: Path, code: str, expected_mode: int | None = 0o600
) -> tuple[BinaryIO, os.stat_result]:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        descriptor = os.open(path, flags)
    except OSError as error:
        raise EvidenceError(code) from error
    try:
        info = os.fstat(descriptor)
        require(stat.S_ISREG(info.st_mode), code)
        if expected_mode is not None:
            require(stat.S_IMODE(info.st_mode) == expected_mode, "unexpected_artifact_permissions")
        return os.fdopen(descriptor, "rb"), info
    except Exception:
        os.close(descriptor)
        raise


def safe_json(path: Path, code: str, expected_mode: int | None = 0o600) -> dict[str, Any]:
    try:
        content = private_bytes(path, code, expected_mode)
        value = json.loads(content.decode("utf-8"), object_pairs_hook=parse_object)
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        raise EvidenceError(code) from error
    require(isinstance(value, dict), code)
    return value


def safe_directory(path: Path, code: str) -> None:
    try:
        info = path.lstat()
    except OSError as error:
        raise EvidenceError(code) from error
    require(stat.S_ISDIR(info.st_mode), code)
    require(stat.S_IMODE(info.st_mode) == 0o700, "unexpected_directory_permissions")


def private_bytes(path: Path, code: str, expected_mode: int | None = 0o600) -> bytes:
    stream, info = open_regular(path, code, expected_mode)
    try:
        with stream:
            content = stream.read()
    except OSError as error:
        raise EvidenceError(code) from error
    require(len(content) == info.st_size, "artifact_changed_while_reading")
    return content


def pinned_json(path: Path, expected: str) -> dict[str, Any]:
    data = private_bytes(path, "missing_capture_file")
    require(hashlib.sha256(data).hexdigest() == expected, "capture_file_pin_mismatch")
    return json.loads(data, object_pairs_hook=parse_object)


def journal_attempts(evidence: Path) -> dict[str, Any]:
    safe_directory(evidence / "journal", "journal_directory_invalid")
    state = pinned_json(evidence / "journal/state.json", JOURNAL_SHA256)
    require(len(state["attempts"]) == len(STEPS) and not state["receipts"], "journal_count")
    attempts = {}
    for key, row in state["attempts"].items():
        raw = bytes(row["bytes"])
        require(hashlib.sha256(raw).hexdigest() == row["digest"], "journal_digest")
        attempt = json.loads(raw, object_pairs_hook=parse_object)
        identity = attempt["identity"]
        bound = attempt["bound"]
        require(row["phase"] == "AwaitingCas" and row["revision"] == 3
                and attempt["phase"] == "Accepted" and attempt["cas"] is None,
                "journal_phase")
        require(key == identity["attemptId"] and identity["transactionId"] == bound["transactionId"]
                and bound["transactionId"] not in attempts, "journal_identity")
        attempts[bound["transactionId"]] = bound
    return attempts


def build_report(evidence: Path) -> dict[str, Any]:
    safe_directory(evidence, "evidence_root_unavailable")
    capture = pinned_json(evidence / "capture.json", CAPTURE_SHA256)
    require(capture["revision"] == REVISION and capture["runManifestSha256"] == EXPECTED_MANIFEST_SHA256,
            "capture_provenance")
    require(safe_json(evidence / "inputs.json", "capture_inputs") ==
            {key: capture[key] for key in ("revision", "archiveSha256", "runManifestSha256")},
            "capture_inputs_mismatch")
    stream, info = open_regular(evidence / "ledger.tar", "missing_ledger_archive")
    with stream:
        require(hashlib.file_digest(stream, "sha256").hexdigest() == capture["archiveSha256"],
                "archive_pin_mismatch")
    require(capture["restoredTest"] ==
            "localnet::shielded_receive::tests::restored_node::replay_retained_fork", "restore_test")
    attempts = journal_attempts(evidence)
    manifest_path = evidence / "run-manifest.json"
    manifest_bytes = private_bytes(manifest_path, "run_manifest_invalid")
    manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()
    require(manifest_sha == EXPECTED_MANIFEST_SHA256, "run_manifest_pin_mismatch")
    try:
        manifest = json.loads(manifest_bytes.decode("utf-8"), object_pairs_hook=parse_object)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise EvidenceError("run_manifest_invalid") from error
    require(isinstance(manifest, dict), "run_manifest_invalid")
    require(manifest.get("schemaVersion") == 1
            and manifest.get("scope") == "funded two-call receipt and cold charged-state replay",
            "run_manifest_scope_mismatch")
    manifest_records = manifest.get("receiptSteps")
    require(isinstance(manifest_records, list) and len(manifest_records) == len(STEPS),
            "run_manifest_receipts_invalid")
    fresh = manifest.get("freshReplay")
    require(isinstance(fresh, dict), "run_manifest_fresh_replay_invalid")

    records: list[dict[str, Any]] = []
    artifact_rows: list[dict[str, Any]] = []
    state_bytes: dict[tuple[str, str], bytes] = {}

    for step, event, manifest_record in zip(STEPS, EVENTS, manifest_records, strict=True):
        directory = evidence / step
        safe_directory(directory, "receipt_step_directory_invalid")
        record = safe_json(directory / "receipt.json", "receipt_record_invalid")
        require(report_matches(record, manifest_record), "receipt_record_differs_from_pinned_manifest")
        require(record.get("schemaVersion") == 1 and record.get("step") == step,
                "receipt_record_identity_mismatch")
        require(record.get("event") == event, "receipt_event_order_mismatch")
        policy = record.get("networkPolicy")
        require(isinstance(policy, dict), "receipt_network_policy_missing")
        require(isinstance(policy.get("maxDust"), str), "max_dust_must_be_decimal_text")
        require(record.get("chain") == {key: value for key, value in policy.items() if key != "maxDust"},
                "receipt_chain_policy_mismatch")
        if records:
            require(record.get("contractAddress") == records[0]["contractAddress"],
                    "contract_address_changed_between_receipts")
        require(isinstance(record.get("transactionId"), str) and len(record["transactionId"]) == 64,
                "transaction_id_malformed")
        require(isinstance(record.get("intentId"), str) and len(record["intentId"]) == 64,
                "intent_id_malformed")

        bound = attempts.get(record["transactionId"])
        require(bound is not None and all(bound[key] == record[key]
                for key in ("event", "intentId", "contractAddress"))
                and report_matches(bound["policy"], dict(policy, maxDust=int(policy["maxDust"]))),
                "journal_binding")
        require(report_matches(record["clientJournal"], {
            "observedReceipt": "full", "phase": "awaitingCas", "recoveredBeforeObservation": True,
            "reloadedAfterObservation": True, "submission": "broadcast", "submitCount": 1,
        }), "journal_recovery")
        observation = record["verifiedObservation"]
        require(observation["actionIndex"] == 0 and observation["outcome"] == "TxApplied"
                and observation["operation"] == OPERATIONS[len(records)]
                and observation["outerExtrinsic"] == "unsigned-v4"
                and observation["authorPayloadBlake2b256"] == record["inclusion"]["extrinsicHash"]
                and len(bytes.fromhex(observation["authorPayloadBlake2b256"])) == 32,
                "unexpected_action")
        require(record["inclusion"]["height"] <= record["finalization"]["height"]
                and (not records or records[-1]["inclusion"]["height"] < record["inclusion"]["height"]),
                "receipt_order")
        files = record.get("files")
        require(isinstance(files, dict), "receipt_artifact_index_missing")
        artifact_report: dict[str, dict[str, Any]] = {}
        for filename, key in ARTIFACTS:
            path = directory / filename
            content = private_bytes(path, "receipt_artifact_unavailable")
            if key == "sealedTransaction":
                require(bytes(bound["transaction"]) == content, "journal_transaction")
            if key == "receiptState":
                require(bytes(bound["expectedState"]) == content, "journal_prediction")
            actual_sha, actual_size = hashlib.sha256(content).hexdigest(), len(content)
            described = files.get(key)
            require(isinstance(described, dict), "receipt_artifact_index_invalid")
            require(described.get("name") == filename and described.get("bytes") == actual_size,
                    "receipt_artifact_size_mismatch")
            require(described.get("sha256") == actual_sha, "receipt_artifact_digest_mismatch")
            artifact_report[key] = {"bytes": actual_size, "sha256": actual_sha}
            if key in ("boundPredictedState", "receiptState", "preState"):
                state_bytes[(step, key)] = content

        require(state_bytes[(step, "boundPredictedState")] == state_bytes[(step, "receiptState")],
                "predicted_state_differs_from_receipt")
        records.append(record)
        artifact_rows.append(artifact_report)

    require(len({record["transactionId"] for record in records}) == len(STEPS),
            "receipt_transaction_ids_not_unique")
    require(all(record["networkPolicy"] == records[0]["networkPolicy"] for record in records),
            "receipt_network_policies_differ")
    for previous, following in zip(STEPS, STEPS[1:]):
        require(state_bytes[(previous, "receiptState")] == state_bytes[(following, "preState")],
                "receipt_state_chain_discontinuous")

    require(fresh["rejectedChanges"] == {
        "firstCall": CALL_REJECTIONS, "secondCall": CALL_REJECTIONS,
        "replay": ["zswapLeafCommitment"],
    }, "replay_rejections")

    fresh_record = safe_json(evidence / "fresh-replay.json", "fresh_replay_record_invalid")
    require(report_matches(fresh_record, fresh), "fresh_replay_differs_from_pinned_manifest")
    final = records[-1]
    final_state = final["files"]["receiptState"]["sha256"]
    final_block = final["finalization"]["blockHash"]
    chain = final["chain"]
    require(fresh.get("freshNodeConnection") is True and fresh.get("cacheWasEmptyAtReplayStart") is True
            and fresh.get("replayedFromGenesis") is True, "fresh_replay_not_cold_from_genesis")
    require(fresh.get("finalizedHeight") == fresh.get("receiptFinalizedHeight")
            == final["finalization"]["height"], "fresh_replay_height_mismatch")
    require(fresh.get("finalizedBlockHash") == fresh.get("receiptFinalizedBlockHash") == final_block,
            "fresh_replay_block_mismatch")
    require(fresh.get("contractAddress") == final["contractAddress"], "fresh_replay_contract_mismatch")
    require(fresh.get("chain") == chain, "fresh_replay_chain_mismatch")
    require(fresh.get("runtimeCodeHash") == final["runtimeCodeHash"], "fresh_replay_runtime_mismatch")
    require(fresh.get("metadataSha256") == final["metadataSha256"], "fresh_replay_metadata_mismatch")
    require(fresh.get("receiptStateSha256") == fresh.get("replayedChargedContractStateSha256") == final_state,
            "fresh_replay_contract_state_mismatch")
    require(fresh.get("nodeLedgerStateRootSha256") == fresh.get("replayedLedgerStateRootSha256"),
            "fresh_replay_ledger_root_mismatch")
    require(fresh.get("nativeStoredLedgerRootMatchedRuntime") is True
            and fresh.get("bothZswapLeavesBelongToContract") is True,
            "fresh_replay_root_or_leaf_check_failed")
    require(isinstance(fresh.get("firstOutputIndex"), int)
            and isinstance(fresh.get("secondOutputIndex"), int)
            and fresh["firstOutputIndex"] != fresh["secondOutputIndex"], "zswap_leaf_indices_invalid")
    for key in ("firstOutputCommitment", "secondOutputCommitment"):
        value = fresh.get(key)
        require(isinstance(value, str) and len(value) == 64, "zswap_commitment_invalid")

    require(manifest.get("chainPolicy") == records[0]["networkPolicy"], "run_manifest_policy_mismatch")

    policy = records[0]["networkPolicy"]
    steps = []
    for record, artifacts in zip(records, artifact_rows, strict=True):
        steps.append({
            "step": record["step"],
            "clientJournal": record["clientJournal"],
            "verifiedObservation": record["verifiedObservation"],
            "event": record["event"],
            "transactionId": record["transactionId"],
            "intentId": record["intentId"],
            "contractAddress": record["contractAddress"],
            "inclusion": record["inclusion"],
            "finalization": record["finalization"],
            "runtimeCodeSha256": record["runtimeCodeHash"],
            "metadataSha256": record["metadataSha256"],
            "artifacts": artifacts,
            "boundPredictionMatchesReceipt": True,
        })

    return {
        "schemaVersion": 1,
        "issue": "awjreynolds/noctium#2665",
        "classification": "development evidence",
        "sourceEvidence": {
            "runManifestSha256": manifest_sha,
            "captureSha256": CAPTURE_SHA256,
            "archiveSha256": capture["archiveSha256"],
            "archiveBytes": info.st_size,
            "restoredTest": capture["restoredTest"],
            "captureCommit": REVISION,
            "bundleManifestSha256": capture["bundles"],
            "sourceSha256": capture["sourceSha256"],
        },
        "environmentPins": {
            "qualificationTarget": "Ledger 9.1.0.1 / ZKIR 3.2.1",
            "contractProfile": policy["profile"],
            "networkId": policy["networkId"],
            "genesisHash": policy["genesis"],
            "runtimeSpecVersion": policy["specVersion"],
            "transactionVersion": policy["transactionVersion"],
            "runtimeCodeSha256": final["runtimeCodeHash"],
            "metadataSha256": final["metadataSha256"],
            "rustToolchain": "1.100.0",
            "cargoFeatures": ["zkir-321", "localnet"],
            "cargoOffline": True,
            "cargoLocked": True,
            "nodeSoftwareVersion": fresh["nodeSoftwareVersion"],
            "nodeImage": capture["nodeImage"],
        },
        "receipts": {
            "networkPolicy": policy,
            "steps": steps,
            "transactionCount": len(records),
            "uniqueTransactionIds": True,
            "stateContinuity": True,
            "reloadedJournalMatchesTransactionsAndStates": True,
        },
        "coldReplay": {
            "freshNodeConnection": True,
            "restoredDatabaseReplay": True,
            "fullChargedLedgerStateSha256": fresh["fullChargedLedgerStateSha256"],
            "emptyCacheAtReplayStart": True,
            "replayedFromGenesis": True,
            "finalizedHeight": fresh["finalizedHeight"],
            "finalizedBlockHash": fresh["finalizedBlockHash"],
            "chargedContractStateSha256": fresh["replayedChargedContractStateSha256"],
            "nodeLedgerStateRootSha256": fresh["nodeLedgerStateRootSha256"],
            "replayedLedgerStateRootSha256": fresh["replayedLedgerStateRootSha256"],
            "nativeStoredLedgerRootMatchedRuntime": True,
            "zswapLeaves": [
                {"index": fresh["firstOutputIndex"], "commitment": fresh["firstOutputCommitment"],
                 "belongsToContract": True},
                {"index": fresh["secondOutputIndex"], "commitment": fresh["secondOutputCommitment"],
                 "belongsToContract": True},
            ],
        },
        "negativeChecks": fresh["rejectedChanges"],
        "privacy": {
            "rawTransactionsPublished": False,
            "rawStatesPublished": False,
            "privateJournalPublished": False,
            "onlyArtifactHashesAndByteCountsPublished": True,
        },
        "reproduction": {
            "artifactCheckCommand": "python3 scripts/proofs/check-receipt-2665-evidence.py "
                "--evidence-dir \"$NOCTIUM_RECEIPT_EVIDENCE_DIR\" "
                "--check docs/development/receipt-2665-replay.json",
            "freshLocalnetDriver": "scripts/proofs/replay-funded-receipt.py",
        },
        "limitations": [
            "The unsigned outer extrinsic binds the submitted payload without authenticating a signer.",
            "Each transaction contains one action. The journal stops before private CAS.",
            "The original node supplies finality and verifies historical proofs and signatures.",
        ],
    }


def report_matches(actual: dict[str, Any], expected: dict[str, Any]) -> bool:
    # JSON booleans must stay distinct from integer flags and version numbers.
    return json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True)


def check_report(report_path: Path, expected: dict[str, Any]) -> None:
    actual = safe_json(report_path, "sanitized_report_unavailable", expected_mode=None)
    require(report_matches(actual, expected), "sanitized_report_mismatch")
    for path, replacement in (
        (("schemaVersion",), True),
        (("receipts", "steps", 0, "clientJournal", "submitCount"), True),
        (("receipts", "steps", 1, "verifiedObservation", "operation"), "tip"),
        (("negativeChecks", "secondCall"), []),
        (("sourceEvidence", "archiveSha256"), "0" * 64),
        (("coldReplay", "restoredDatabaseReplay"), False),
        (("receipts", "steps", 0, "transactionId"), "0" * 64),
        (("receipts", "steps", 0, "inclusion", "blockHash"), "0" * 64),
        (("receipts", "steps", 0, "finalization", "blockHash"), "0" * 64),
        (("receipts", "steps", 3, "artifacts", "receiptState", "sha256"), "0" * 64),
        (("coldReplay", "zswapLeaves", 0, "commitment"), "0" * 64),
    ):
        altered = copy.deepcopy(actual)
        parent: Any = altered
        for key in path[:-1]:
            parent = parent[key]
        parent[path[-1]] = replacement
        require(not report_matches(altered, expected), "mutated_report_control_failed")
    print("PASS: sanitized report matches the locally retained receipt and replay evidence")
    print("PASS: altered transaction, block, state and Zswap fields fail the pinned report comparison")


def write_report(path: Path, report: dict[str, Any]) -> None:
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    try:
        descriptor = os.open(path, flags, 0o644)
    except OSError as error:
        raise EvidenceError("report_output_must_be_new_regular_file") from error
    payload = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode("utf-8")
    try:
        with os.fdopen(descriptor, "wb") as stream:
            stream.write(payload)
            stream.flush()
    except OSError as error:
        raise EvidenceError("report_write_failed") from error


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-dir", type=Path, required=True,
                        help="private retained replay directory; raw artifacts are not printed")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", type=Path, help="write a sanitized report to this path")
    mode.add_argument("--check", type=Path, help="verify a sanitized report at this path")
    args = parser.parse_args()

    evidence = args.evidence_dir.absolute()
    try:
        report = build_report(evidence)
        if args.write:
            write_report(args.write, report)
            print("WROTE: sanitized receipt evidence report")
        else:
            check_report(args.check, report)
    except EvidenceError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    except OSError:
        print("FAIL: evidence report I/O error", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
