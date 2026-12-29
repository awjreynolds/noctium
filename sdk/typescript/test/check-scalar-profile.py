"""Check the ScalarWitness proof report, its review and the public result of a live run."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

from replay_corpus import REPLAY_BROWSER_ADAPTER, live_fields, verify_replay_node_adapter, verify_terminal_workers
from replay_evidence import OPERATION_SHA256, PROFILE, REFUSALS, STATE, expected_scenarios, height, operation_profile
from replay_graph import verify_live_graph
import scalar_review

ROOT = Path(__file__).resolve().parents[3]
SCALAR = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar.py"))
VERIFY = runpy.run_path(str(ROOT / "scripts/proofs/verify-proof-profile.py"))
REPORT_PIN = VERIFY["PINS"][SCALAR["OP"]][0]
CONTROLS = (
    "crossedApprovalsRefused", "preparedCancellationDurable", "preparedProgressInterrupted",
    "committedProgressInterrupted", "lostInitialPersistAcknowledgementRecovered",
    "lostPrivateCommitAcknowledgementRecovered", "lostTerminalPersistAcknowledgementRecovered",
    "staleJournalRevisionRejected", "stalePrivateRevisionRejected", "stagedWitnessRefused",
    "stagedWitnessCancelled", "recoveredTargetReused", "followupCommitted", *REFUSALS,
)
require = SCALAR["require"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reviewed_policy(report, registry):
    return scalar_review.verify_source_review(report, REPORT_PIN, OPERATION_SHA256, registry)


def check_live(directory, records):
    """Join both scenarios of a run to the proofs and to the signed source review."""
    report = VERIFY["verify"](SCALAR["OP"], directory)
    compare(report, records)
    return {"scope": "development-replay", "operation": SCALAR["OP"],
            "sourceReviewSha256": reviewed_policy(report, (directory / "sdk-registry.json").read_bytes()),
            "runReview": "not signed", "proofProfileSha256": REPORT_PIN, "releaseApproved": False,
            "operationProfile": records[0]["operationProfile"],
            "localnetProjectionSha256": sha((json.dumps(records, indent=2) + "\n").encode())}


def published_scenarios(summary):
    """Rebuild both scenarios from the operation and the audited heights that a summary names."""
    raw = json.dumps(summary["operationProfile"], separators=(",", ":")).encode()
    return expected_scenarios(raw, summary["finalizedHeads"])


def check_publication(directory, summary, *, terminated=False):
    """Rebuild the permitted public summary from the audited receipts and the build."""
    fields = live_fields(summary)
    rows = published_scenarios(summary)
    expected = check_live(directory, rows)
    if terminated:
        expected["nodeTerminatedAfterAcceptance"] = True
    build = summary["buildSha256"]
    verify_terminal_workers(build)
    verify_replay_node_adapter(build)
    require(build["binding"] == rows[0]["operationProfile"]["bindingSha256"], "changed operation binding")
    verify_live_graph(build)
    require(build["browserAdapter"] == REPLAY_BROWSER_ADAPTER, "unexpected browser adapter")
    supplement = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-supplement.py"))["REPORT"]
    require(sha((directory / "sdk-supplement.json").read_bytes()) == supplement, "changed SDK supplement")
    expected.update(fields, finalizedHeads=summary["finalizedHeads"], buildSha256=build,
                    sdkSupplementSha256=supplement, **{control + "OnBothHosts": True for control in CONTROLS})
    require(summary.keys() <= expected.keys(), "unexpected live SDK summary: extra fields")
    for name, value in expected.items():
        require(name in summary, f"unexpected live SDK summary: missing {name}")
        require(json.dumps(summary[name], sort_keys=True) == json.dumps(value, sort_keys=True),
                f"unexpected live SDK summary: {name}")
    return rows


def check_operation(report, op):
    require(report["operation"] == op["operation"] == SCALAR["OP"] and
            report["profile"]["sha256"] == op["targetSha256"], "wrong operation or target")
    roles = SCALAR["ROLES"] + SCALAR["NATIVE_ROLES"]
    require([r["role"] for r in report["roles"]] == [r["role"] for r in roles], "missing role")
    for row in report["roles"]:
        pins = row["provenance"]
        artifacts = pins["artifactSha256"]
        require(pins["relatedEvidenceSha256"]["sdk-registry.json"] == op["registrySha256"] and
                pins["sourceSha256"]["contracts/WitnessSource.lean"] == op["sourceSha256"] and
                artifacts["noctium.json"] == op["metadataSha256"] and
                artifacts["bindings/typescript/" + SCALAR["OP"] + ".ts"] == op["bindingSha256"] and
                artifacts[SCALAR["OP"] + ".impact.json"] == op["planSha256"], "crossed SDK identity")


def compare(report, records):
    require(len(records) == 2, "expected normal and dropped acknowledgement scenarios")
    for record, drop in zip(records, (False, True)):
        require(set(record) == {"operationProfile", "profile", "manifestSha256", "recovered",
                                "droppedAcknowledgement", "privateCommitsPerCall",
                                "nodeFinalizedHeight", "browserFinalizedHeight", "contractStateSha256"},
                "unexpected public field")
        op = record["operationProfile"]
        height(record["nodeFinalizedHeight"])
        height(record["browserFinalizedHeight"])
        require(sha(json.dumps(op, separators=(",", ":")).encode()) == OPERATION_SHA256,
                "unexpected operation profile")
        require(record["profile"] == PROFILE == report["profile"]["name"] and
                record["manifestSha256"] == op["manifestSha256"] and record["recovered"] is True and
                record["droppedAcknowledgement"] is drop and type(record["privateCommitsPerCall"]) is int and
                record["privateCommitsPerCall"] == 1 and
                record["contractStateSha256"] == STATE, "wrong localnet outcome")
        check_operation(report, op)


def checked_operation_subject(report, registry, raw):
    check_operation(report, operation_profile(raw))
    return scalar_review.source_subject(report, REPORT_PIN, sha(raw), registry)


def checked_source_subject(report, registry, compiled):
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments", prefix="scalar-operation.") as tmp:
        work = Path(tmp)
        shutil.copytree(compiled, work / "compiled")
        (work / "sdk-registry.json").write_bytes(registry)
        subprocess.run(["node", str(Path(__file__).with_name("check-operation.mjs")), work,
                        os.environ["NOCTIUM_TYPED_WITNESS_BUNDLE"]], check=True)
        raw = (work / "operation.json").read_bytes()
        return checked_operation_subject(report, registry, raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--first-pass", type=Path, metavar="COMPILED",
                        help="print what the source part must sign, then fail: the report is no evidence yet")
    args = parser.parse_args()
    report = VERIFY["verify"](SCALAR["OP"], args.directory)
    registry = (args.directory / "sdk-registry.json").read_bytes()
    result = {"scope": "development-replay", "operation": SCALAR["OP"], "releaseApproved": False,
              "proofProfileSha256": REPORT_PIN, "runReview": scalar_review.part_state("run"),
              "runs": scalar_review.run_states()}
    if args.first_pass:
        subject = checked_source_subject(report, registry, args.first_pass)
        print(json.dumps(dict(result, sourceReview="not signed", subject=subject), sort_keys=True, indent=2))
        sys.exit("source part not signed: this report is no evidence")
    print(json.dumps(dict(result, sourceReview="signed", sourceReviewSha256=reviewed_policy(report, registry)),
                     sort_keys=True))


if __name__ == "__main__":
    main()
