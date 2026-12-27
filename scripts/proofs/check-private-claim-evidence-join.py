#!/usr/bin/env python3
"""Compare retained K9 receipt, offline proof, and deployment records."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy

import private_claim_handoff as handoff


RECEIPT = runpy.run_path(str(handoff.PROOFS / "check-private-claim-receipt-report.py"))
PROOF = runpy.run_path(str(handoff.ROOT / "tests/check-private-claim-hosts.py"))
AUDIT = handoff.K9["AUDIT"]
LIMIT = RECEIPT["MAX_REPORT"]
INVALID = "invalid retained PrivateClaim K9 evidence comparison"


class ComparisonError(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise ComparisonError(f"{INVALID}: {reason}")


def check_inputs(receipt_raw, proof_raw, deployment_raw, receipt_pin, proof_pin, deployment_pin):
    require(all(type(raw) is bytes and len(raw) <= LIMIT for raw in (receipt_raw, proof_raw, deployment_raw)), "input bytes")
    require(all(handoff.digest(pin) for pin in (receipt_pin, proof_pin, deployment_pin)), "pin format")
    require(sha256(deployment_raw).hexdigest() == deployment_pin == handoff.K9["RECORD"], "deployment pin")
    require(sha256(proof_raw).hexdigest() == proof_pin, "proof pin")
    require(sha256(receipt_raw).hexdigest() == receipt_pin, "report pin")


def join(receipt_raw, proof_raw, deployment_raw, *, receipt_pin, proof_pin, deployment_pin,
         receipt_mode, proof_mode, auditor_pin, binary_pins, proof_android_pin=None, proof_cpp_pin=None):
    try:
        check_inputs(receipt_raw, proof_raw, deployment_raw, receipt_pin, proof_pin, deployment_pin)
        deployment = PROOF["parse"](deployment_raw)
        AUDIT["check"](deployment, AUDIT["read"](AUDIT["LEDGER"], AUDIT["LEDGER_PIN"]))
        reviewed = RECEIPT["review"](receipt_raw, receipt_pin, mode=receipt_mode,
                                     auditor_pin=auditor_pin, binary_pins=binary_pins)
        try:
            PROOF["check"](proof_raw, mode=proof_mode, report_sha256=proof_pin,
                           android_aar_sha256=proof_android_pin, cpp_library_sha256=proof_cpp_pin)
        except ValueError:
            raise ComparisonError(f"{INVALID}: offline proof report") from None
        receipts = PROOF["parse"](receipt_raw)
        proofs = PROOF["parse"](proof_raw)
        require(set(receipts["hosts"]) <= set(proofs["hosts"]), "host overlap")

        material = deployment["material"]
        policy = deployment["specification"]["policy"]
        archived = deployment["audit"]
        state = {row["event"]: row["contractStateSha256"] for row in archived["observations"]}
        require(deployment["operation"] == receipts["operation"] == proofs["operation"], "operation")
        require(receipts["k"] == proofs["k"] == 9, "k value")
        require(proofs["profile"] == policy["profile"] == handoff.K9["PROFILE"], "profile")
        require(receipts["manifestSha256"] == proofs["nativeManifestSha256"] == material["manifestSha256"], "manifest")
        require(proofs["reviewedRecordSha256"] == deployment_pin, "reviewed record")
        require(proofs["deploymentSha256"] == deployment["deploymentSha256"], "deployment digest")
        require(proofs["auditedSourceCommit"] == archived["sourceAudit"]["sourceCommit"], "source commit")
        require(proofs["stateReplay"]["initialStateSha256"] == state["Deploy"], "initial state")
        require(proofs["stateReplay"]["finalStateSha256"] == state["Call"], "final state")
        archive_transactions = {row["transactionId"] for row in archived["observations"]}
        archive_extrinsics = {row["extrinsicHash"] for row in archived["observations"]}
        compared = {}
        for host, item in receipts["hosts"].items():
            proof = proofs["hosts"][host]
            require(proof["operation"] == deployment["operation"], "host operation")
            require(proof["k"] == receipts["k"], "host k")
            require(proof["profile"] == policy["profile"], "host profile")
            require(proof["manifestSha256"] == material["manifestSha256"], "host manifest")
            require(proof["proofParametersSha256"] == material["srsSha256"], "host parameters")
            for row in item["receipts"].values():
                require(row["contractStateSha256"] == state[row["event"]], "receipt state")
                require(row["contractAddress"] != archived["address"], "archived contractAddress")
                require(row["transactionId"] not in archive_transactions, "archived transactionId")
                require(row["extrinsicHash"] not in archive_extrinsics, "archived extrinsicHash")
            compared[host] = {
                "platform": proof["platform"],
                "offlineProof": {key: proof[key] for key in
                                 ("verification", "funded", "submitted", "binaries", "publicIntentSha256")},
                "receiptRun": {"mode": receipts["mode"], "binaries": item["binaries"],
                               "receiptCount": len(item["receipts"])},
            }
    except ComparisonError:
        raise
    except RECEIPT["ReportError"] as error:
        raise ComparisonError(f"{INVALID}: {error.reason}") from None
    except (OSError, ValueError, TypeError, LookupError, RecursionError):
        raise ComparisonError(f"{INVALID}: evidence inputs") from None
    return {
        "scope": "retained K9 public identity and state comparison",
        "operation": deployment["operation"], "profile": policy["profile"], "k": 9,
        "manifestSha256": material["manifestSha256"], "circuitSha256": material["callCircuitSha256"],
        "planSha256": material["planSha256"], "proverKeySha256": material["proverKeySha256"],
        "verifierKeySha256": material["verifierKeySha256"],
        "auditedSourceCommit": proofs["auditedSourceCommit"], "syntheticInputsSha256": proofs["syntheticInputsSha256"],
        "proofParametersSha256": material["srsSha256"], "publicStateSha256": state,
        "receiptReportSha256": reviewed["reportSha256"], "receiptAuditorSha256": auditor_pin,
        "offlineProofReportSha256": proof_pin, "deploymentEvidenceSha256": deployment_pin,
        "archivedDeploymentSha256": deployment["deploymentSha256"],
        "offlineProofScope": proofs["scope"], "offlineProofHosts": sorted(proofs["hosts"]),
        "comparedHosts": compared, "checkedReceipts": reviewed["checkedReceipts"],
        "liveNodeInvoked": False, "proofsReverified": False, "statementEquivalenceChecked": False,
        "sharedBinaryIdentityChecked": False, "releaseApproved": False,
    }


def read_public(path):
    require(path.is_file(), "evidence file")
    require(not path.is_symlink(), "evidence link")
    with path.open("rb") as stream:
        return stream.read(LIMIT + 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--receipts", required=True, type=Path)
    parser.add_argument("--receipts-sha256", required=True)
    parser.add_argument("--receipt-mode", required=True, choices=RECEIPT["HOSTS"])
    parser.add_argument("--auditor-sha256", required=True)
    parser.add_argument("--binary-sha256", action="append", required=True, metavar="NAME=SHA256")
    parser.add_argument("--offline-proofs", required=True, type=Path)
    parser.add_argument("--offline-proofs-sha256", required=True)
    parser.add_argument("--proof-mode", required=True, choices=PROOF["MODES"])
    parser.add_argument("--proof-android-aar-sha256")
    parser.add_argument("--proof-cpp-library-sha256")
    parser.add_argument("--deployment-evidence", required=True, type=Path)
    parser.add_argument("--deployment-evidence-sha256", required=True)
    args = parser.parse_args()
    try:
        binary = {}
        for item in args.binary_sha256:
            name, separator, value = item.partition("=")
            require(separator, "binary argument")
            require(name not in binary, "duplicate binary")
            binary[name] = value
        result = join(
            read_public(args.receipts), read_public(args.offline_proofs), read_public(args.deployment_evidence),
            receipt_pin=args.receipts_sha256, proof_pin=args.offline_proofs_sha256,
            deployment_pin=args.deployment_evidence_sha256, receipt_mode=args.receipt_mode,
            proof_mode=args.proof_mode, auditor_pin=args.auditor_sha256, binary_pins=binary,
            proof_android_pin=args.proof_android_aar_sha256, proof_cpp_pin=args.proof_cpp_library_sha256,
        )
    except (OSError, ValueError):
        raise SystemExit(INVALID) from None
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
