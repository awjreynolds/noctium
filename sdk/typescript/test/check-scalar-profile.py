"""Compare both reviewed four-run projections to the fresh kernel replay report."""
import hashlib
import json
from pathlib import Path
import runpy
import sys

from scalar_review import REVIEW, verify_review
from replay_evidence import OPERATION_SHA256, PROFILE, STATE, height

ROOT = Path(__file__).resolve().parents[3]
SCALAR = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar.py"))
RECORD = ROOT / "docs/development/sdk-scalar-localnet-2026-12-17.json"
REPLAY_PIN = "4a5d65e4ff215597e214799d7febb32ee684f77e6fa90dfd56cd61ab2842a257"
RECOVERY = ROOT / "docs/development/sdk-scalar-recovery-2026-12-17.json"
RECOVERY_PIN = "be3132a2257176d84efafe8ca923814a1c74268f0e87ecdaac1f020b9c29f9ef"
VERIFY = runpy.run_path(str(ROOT / "scripts/proofs/verify-proof-profile.py"))
REPORT_PIN = VERIFY["PINS"][SCALAR["OP"]][0]
require = SCALAR["require"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reviewed_policy(report):
    return verify_review(REVIEW.read_bytes(), report, REPORT_PIN, OPERATION_SHA256,
                         [REPLAY_PIN, RECOVERY_PIN])


def check(report_bytes, record_bytes, recovery_bytes):
    require(sha(record_bytes) == REPLAY_PIN, "unreviewed localnet projection")
    require(sha(recovery_bytes) == RECOVERY_PIN, "unreviewed recovery projection")
    require(sha(report_bytes) == REPORT_PIN, "unreviewed proof profile")
    report = json.loads(report_bytes)
    compare(report, json.loads(record_bytes))
    compare(report, json.loads(recovery_bytes), normal_height="9")
    return {"scope": "development-replay", "operation": SCALAR["OP"],
            "developmentReviewSha256": reviewed_policy(report),
            "proofProfileSha256": REPORT_PIN, "localnetProjectionSha256": REPLAY_PIN,
            "recoveryProjectionSha256": RECOVERY_PIN,
            "registrySha256": SCALAR["SDK"]["registry_pin"], "releaseApproved": False}


def check_live(directory, records):
    report = VERIFY["verify"](SCALAR["OP"], directory)
    compare(report, records, normal_height=None)
    return {"scope": "development-replay", "operation": SCALAR["OP"],
            "developmentReviewSha256": reviewed_policy(report),
            "proofProfileSha256": REPORT_PIN, "releaseApproved": False,
            "localnetProjectionSha256": sha((json.dumps(records, indent=2) + "\n").encode())}


def compare(report, records, normal_height="8"):
    require(len(records) == 2, "expected normal and dropped acknowledgement scenarios")
    for record, drop in zip(records, (False, True)):
        require(set(record) == {"operationProfile", "profile", "manifestSha256", "recovered",
                                "droppedAcknowledgement", "privateCommitsPerCall",
                                "nodeFinalizedHeight", "browserFinalizedHeight", "contractStateSha256"},
                "unexpected public field")
        op = record["operationProfile"]
        native, browser = height(record["nodeFinalizedHeight"]), height(record["browserFinalizedHeight"])
        # Independent ledgers need not finalize at the same height. Historical
        # projections must still match their reviewed block numbers exactly.
        if normal_height is not None:
            require(native == browser == ("8" if drop else normal_height), "wrong localnet outcome")
        require(sha(json.dumps(op, separators=(",", ":")).encode()) == OPERATION_SHA256,
                "unexpected K7 operation")
        require(record["profile"] == PROFILE == report["profile"]["name"] and
                record["manifestSha256"] == op["manifestSha256"] and record["recovered"] is True and
                record["droppedAcknowledgement"] is drop and type(record["privateCommitsPerCall"]) is int and
                record["privateCommitsPerCall"] == 1 and
                record["contractStateSha256"] == STATE, "wrong localnet outcome")
        require(report["operation"] == op["operation"] == SCALAR["OP"] and
                report["profile"]["sha256"] == op["targetSha256"], "wrong operation or target")
        roles = SCALAR["ROLES"] + SCALAR["NATIVE_ROLES"]
        require([r["role"] for r in report["roles"]] == [r["role"] for r in roles], "missing role")
        for row in report["roles"]:
            pins = row["provenance"]
            artifacts = pins["artifactSha256"]
            require(pins["relatedEvidenceSha256"]["sdk-registry.json"] == op["registrySha256"] and
                    pins["sourceSha256"]["tests/WitnessSource.lean"] == op["sourceSha256"] and
                    artifacts["noctium.json"] == op["metadataSha256"] and
                    artifacts["bindings/typescript/" + SCALAR["OP"] + ".ts"] == op["bindingSha256"] and
                    artifacts[SCALAR["OP"] + ".impact.json"] == op["planSha256"], "crossed SDK identity")


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    VERIFY["verify"](SCALAR["OP"], directory)
    print(json.dumps(check((directory / "proof-profile.json").read_bytes(), RECORD.read_bytes(),
                           RECOVERY.read_bytes()), sort_keys=True))
