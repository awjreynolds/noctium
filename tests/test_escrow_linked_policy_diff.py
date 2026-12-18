"""Exercise the linked-vault review diff using the pinned policy candidate."""

import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
DIFF = runpy.run_path(str(ROOT / "scripts/proofs/diff-escrow-linked-policy.py"))


class EscrowLinkedPolicyDiffTest(unittest.TestCase):
    def setUp(self):
        self.raw = DIFF["BASELINE"].read_bytes()
        self.candidate = json.loads(self.raw)

    def compare(self):
        return DIFF["compare"](json.dumps(self.candidate).encode())

    def test_identical_and_format_only_records(self):
        self.assertTrue(DIFF["compare"](self.raw)["bytesMatch"])
        report = self.compare()
        self.assertTrue(report["formatOnly"])
        self.assertFalse(report["bytesMatch"])
        self.assertEqual(report["invalidated"], [])

    def test_subject_policy_and_observer_scope(self):
        self.candidate.update(operation="EligibilityEscrow.release", childOperation="Other.approve")
        self.candidate["scope"]["initialConditions"].pop()
        del self.candidate["scope"]["observers"]["sourceClaim"]
        report = self.compare()
        self.assertEqual(report["invalidated"], ["observer-scope", "policy", "policy-scope"])
        self.assertEqual({(item["category"], item["field"]) for item in report["changes"]}, {
            ("policy", "operation"), ("policy", "childOperation"), ("policy-scope", "initialConditions"),
            ("observer-scope", "observers.sourceClaim"),
        })

    def test_sources_artifacts_roles_and_ordered_evidence(self):
        self.candidate["sourceSha256"]["proofs/EligibilityEscrowLinkedPrivacy.lean"] = "a" * 64
        self.candidate["artifactSha256"]["noctium.json"] = "b" * 64
        self.candidate["targetProfileSha256"] = "c" * 64
        self.candidate["evidence"]["reportSha256"] = "d" * 64
        roots = self.candidate["evidence"]["roots"]
        example = next(row for row in roots if row["kind"] == "example")
        example["kind"] = "universal"
        roots[0], roots[-1] = roots[-1], roots[0]
        report = self.compare()
        self.assertEqual(report["invalidated"], ["artifact", "evidence", "role", "source"])
        changes = {item["field"]: item for item in report["changes"]}
        self.assertEqual(changes[example["declaration"]]["before"]["kind"], "example")
        self.assertEqual(changes[example["declaration"]]["after"]["kind"], "universal")
        self.assertIn("rootOrder", changes)
        self.assertIn("reportSha256", changes)
        self.assertIn("targetProfileSha256", changes)
        self.assertIn("artifactSha256.noctium.json", changes)

    def test_approval_claims_and_unknown_fields_leave_both_flags_false(self):
        self.candidate.update(independentPolicyReviewVerified=True, releaseApproved=0, approvedBy="unknown")
        report = self.compare()
        self.assertEqual(report["invalidated"], ["approval", "unrecognized"])
        self.assertEqual({item["field"] for item in report["changes"]},
                         {"independentPolicyReviewVerified", "releaseApproved", "approvedBy"})
        self.assertIs(report["independentPolicyReviewVerified"], False)
        self.assertIs(report["releaseApproved"], False)

    def test_refuses_duplicate_roots_and_wrong_baseline_pin(self):
        roots = self.candidate["evidence"]["roots"]
        roots.append(roots[0])
        with self.assertRaisesRegex(ValueError, "duplicate_policy_root"):
            self.compare()
        with patch.dict(DIFF["compare"].__globals__, BASELINE_PIN="0" * 64):
            with self.assertRaisesRegex(ValueError, "linked_policy_baseline_pin_mismatch"):
                DIFF["compare"](self.raw)


if __name__ == "__main__":
    unittest.main()
