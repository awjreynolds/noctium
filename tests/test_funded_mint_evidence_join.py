"""Offline comparisons of the retained ConfidentialToken mint replays."""

import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parents[1]
JOIN = runpy.run_path(str(ROOT / "scripts/proofs/check-funded-mint-evidence-join.py"))
CHECKER = JOIN["CHECKER"]
DUST = JOIN["DUST"]
MINT_RECEIPT = "claimMintAndMint"


class FundedMintEvidenceJoinTest(unittest.TestCase):
    def setUp(self):
        self.record = CHECKER["load_report"](JOIN["RECORD"])

    def verify_repinned(self):
        """Recompute both producer pins so mutations reach their semantic checks."""
        encode = DUST["canonical_bytes"]
        nonfunded = encode(self.record["nonfunded"]) + b"\n"
        capture = (
            DUST["DUST_MARKER"] + b"=" + encode(self.record["dust"]) + b"\n"
            + DUST["FUNDED_MARKER"] + b"=" + encode(self.record["funded"]) + b"\n"
        )
        namespace = JOIN["verify"].__globals__
        with mock.patch.dict(namespace, {
            "NONFUNDED_PIN": hashlib.sha256(nonfunded).hexdigest(),
            "FUNDED_PIN": hashlib.sha256(capture).hexdigest(),
        }):
            return JOIN["verify"](self.record)

    def refresh_funded_digest(self):
        report = self.record["funded"]
        digest = DUST["ADAPTER"]["canonical_report_sha256"](report)
        report["canonicalReportSha256"] = digest
        self.record["dust"]["reportSha256"] = digest

    def test_retained_separate_replays_match(self):
        result = JOIN["verify"](self.record)
        self.assertEqual(result["status"], "matched")
        self.assertEqual(result["scope"],
                         "offline comparison of two separately retained development replays")
        self.assertEqual(result["caseStatus"], "pending_exact_head_replay")
        self.assertIs(result["releaseApproved"], False)
        self.assertEqual(result["revision"], self.record["nonfunded"]["revision"])
        self.assertEqual(result["revision"], self.record["funded"]["compilerRevision"])
        self.assertEqual(result["nonfundedRecordSha256"], JOIN["NONFUNDED_PIN"])
        self.assertEqual(result["fundedCaptureSha256"], JOIN["FUNDED_PIN"])
        self.assertEqual(result["fundedReportSha256"], self.record["dust"]["reportSha256"])
        self.assertEqual(result["operations"], self.record["funded"]["operations"])
        self.assertEqual(result["dust"], self.record["dust"])
        self.assertIs(result["emittedArtifactPayloadChecked"], False)

    def test_writes_the_funded_report_only_when_its_pin_holds(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "report.json"
            digest = JOIN["write_funded_report"](self.record, path)
            self.assertEqual(digest, hashlib.sha256(path.read_bytes()).hexdigest())
            self.assertEqual(json.loads(path.read_bytes()), self.record["funded"])
            path.unlink()
            self.record["funded"]["operations"][2]["circuitSha256"] = "0" * 64
            self.refresh_funded_digest()
            with self.assertRaisesRegex(DUST["ReplayError"], "capture pin mismatch"):
                JOIN["write_funded_report"](self.record, path)
            self.assertFalse(path.exists())

    def test_historical_pins_are_independent_of_live_checkout(self):
        with mock.patch.dict(CHECKER["CURRENT_FILE_SHA256"], {JOIN["PROFILE"]: "0" * 64}):
            self.assertEqual(JOIN["verify"](self.record)["status"], "matched")
        self.record["sourceSha256"][JOIN["PROFILE"]] = "0" * 64
        with self.assertRaisesRegex(ValueError, "historical source or tool pins changed"):
            JOIN["verify"](self.record)

    def test_reject_unreviewed_envelope_or_capture(self):
        for changes in ({"extra": False}, {"schemaVersion": True}):
            with mock.patch.dict(self.record, changes), self.assertRaisesRegex(ValueError, "wrong evidence schema"):
                JOIN["verify"](self.record)
        self.record["nonfunded"]["worktreeCleanAtEnd"] = False
        with self.assertRaisesRegex(ValueError, "nonfunded evidence changed"):
            JOIN["verify"](self.record)

    def test_repinned_funded_replay_on_another_revision_is_rejected(self):
        case = CHECKER["load_report"](CHECKER["REPORT"])
        other = case["basisRevision"]
        self.assertNotEqual(other, self.record["nonfunded"]["revision"])
        self.record["funded"]["compilerRevision"] = other
        for operation in self.record["funded"]["operations"]:
            operation["compilerRevision"] = other
        self.refresh_funded_digest()
        with self.assertRaisesRegex(ValueError, "different replay revisions"):
            self.verify_repinned()

    def test_repinned_finality_below_inclusion_is_rejected(self):
        receipt = self.record["funded"]["receipts"][MINT_RECEIPT]
        receipt["finalizedHeight"] = receipt["inclusionHeight"] - 1
        self.refresh_funded_digest()
        with self.assertRaisesRegex(DUST["ReplayError"], "finalized before inclusion"):
            self.verify_repinned()

    def test_repinned_finality_with_inconsistent_height_and_hash_is_rejected(self):
        receipt = self.record["funded"]["receipts"][MINT_RECEIPT]
        height, block = receipt["inclusionHeight"], receipt["inclusionHash"]
        other = self.record["funded"]["receipts"]["registerWithKey"]["inclusionHash"]
        self.assertNotEqual(block, other)
        for finalized_height, finalized_hash in ((height, other), (height + 1, block)):
            with self.subTest(finalized_height=finalized_height):
                receipt.update(finalizedHeight=finalized_height, finalizedHash=finalized_hash)
                self.refresh_funded_digest()
                with self.assertRaisesRegex(ValueError, "inconsistent finality heights and hashes"):
                    self.verify_repinned()

    def test_repinned_correlated_verifier_substitution_is_rejected(self):
        report = self.record["funded"]
        wrong_verifier = report["operations"][1]["verifierSha256"]
        self.assertNotEqual(report["operations"][0]["verifierSha256"], wrong_verifier)
        report["operations"][0]["verifierSha256"] = wrong_verifier
        report["deployments"][0]["verifierSha256"] = wrong_verifier
        self.refresh_funded_digest()
        with self.assertRaisesRegex(DUST["ReplayError"], "caller operation identity"):
            self.verify_repinned()

    def test_repinned_dust_record_from_another_receipt_is_rejected(self):
        report, dust = self.record["funded"], self.record["dust"]
        registration = report["receipts"]["registerWithKey"]
        for field, error in (
            ("transactionId", "transaction differs"),
            ("extrinsicBlake2b256", "extrinsic differs"),
        ):
            with self.subTest(field=field), mock.patch.dict(dust, {field: registration[field]}):
                with self.assertRaisesRegex(DUST["ReplayError"], error):
                    self.verify_repinned()
        with mock.patch.dict(dust, {"reportSha256": "0" * 64}):
            with self.assertRaisesRegex(DUST["ReplayError"], "different funded report"):
                self.verify_repinned()

    def test_repinned_nonfunded_booleans_and_numbers_are_distinct(self):
        evidence = self.record["nonfunded"]
        runs = evidence["runs"]
        cases = (
            (runs["processorProof"], "exitCode", False, "same_head_run_failed"),
            (evidence["fundedObserver"], "sameHeadResultSupplied", 0, "must_remain_pending"),
            (runs["processorHistory"]["stdoutMarkers"], "casePayloadsRetained", 0, "history_marker"),
            (evidence, "worktreeCleanAtEnd", 1, "nonfunded_evidence_incomplete"),
        )
        for record, field, value, error in cases:
            with self.subTest(field=field), mock.patch.dict(record, {field: value}):
                with self.assertRaisesRegex(CHECKER["CaseError"], error):
                    self.verify_repinned()

    def test_repinned_artifact_digest_substitution_is_rejected(self):
        self.record["nonfunded"]["freshArtifactSha256"][JOIN["MINT"] + ".zkir"] = "0" * 64
        with self.assertRaisesRegex(CHECKER["CaseError"], "fresh_artifact_bytes_mismatch"):
            self.verify_repinned()

    def test_mutated_retained_artifact_bytes_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            artifacts = Path(directory)
            for name in self.record["nonfunded"]["freshArtifactSha256"]:
                (artifacts / name).write_bytes(b"{}\n")
            with self.assertRaisesRegex(CHECKER["CaseError"], "stale_emitted_artifact:"):
                JOIN["verify"](self.record, artifacts)


if __name__ == "__main__":
    unittest.main()
