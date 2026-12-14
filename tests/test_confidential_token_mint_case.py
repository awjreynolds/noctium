"""Lightweight integrity controls for the redacted mint conformance record."""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-confidential-token-mint-case.py"
REPORT = ROOT / "docs/development/confidential-token-mint-case.json"
CHECKER = runpy.run_path(str(SCRIPT))


class ConfidentialTokenMintCaseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.baseline = json.loads(REPORT.read_text(encoding="utf-8"))

    def validate(self, case: dict) -> dict:
        return CHECKER["validate_case"](case, ROOT)

    def rejected(self, case: dict, reason: str) -> None:
        with self.assertRaisesRegex(CHECKER["CaseError"], reason):
            self.validate(case)

    def test_historical_case_is_valid_but_not_claimed_same_head(self) -> None:
        result = self.validate(deepcopy(self.baseline))
        self.assertEqual(result["status"], "pending_exact_head_replay")
        self.assertFalse(result["sameHeadConformance"])
        self.assertFalse(result["rawReceiptsRetained"])

    def test_rejects_stale_processor_theorem_file_hash(self) -> None:
        case = deepcopy(self.baseline)
        case["files"]["proofs/ConfidentialTokenMintProcessorOperation.lean"] = "0" * 64
        self.rejected(case, "file_digest_map_mismatch")

    def test_rejects_stale_source_hash(self) -> None:
        case = deepcopy(self.baseline)
        case["operation"]["sourcePolicy"]["sourceSha256"] = "0" * 64
        self.rejected(case, "source_policy_or_write_mismatch")

    def test_rejects_stale_emitted_artifact_hash(self) -> None:
        case = deepcopy(self.baseline)
        case["artifacts"]["zkirSha256"] = "0" * 64
        self.rejected(case, "artifact_or_profile_digest_mismatch")

    def test_rejects_stale_target_profile_hash(self) -> None:
        case = deepcopy(self.baseline)
        case["artifacts"]["targetProfileSha256"] = "0" * 64
        self.rejected(case, "artifact_or_profile_digest_mismatch")

    def test_rejects_dropped_recipient_write(self) -> None:
        case = deepcopy(self.baseline)
        case["operation"]["sourcePolicy"]["effects"].pop()
        self.rejected(case, "source_policy_or_write_mismatch")

    def test_rejects_altered_funded_receipt_digest(self) -> None:
        case = deepcopy(self.baseline)
        case["fundedObserverReplay"]["receiptSha256"] = "0" * 64
        self.rejected(case, "funded_receipt_or_state_mismatch")

    def test_rejects_altered_state_digest(self) -> None:
        case = deepcopy(self.baseline)
        case["fundedObserverReplay"]["tokenStateSha256"] = "0" * 64
        self.rejected(case, "funded_receipt_or_state_mismatch")

    def test_rejects_altered_receipt_inclusion_height(self) -> None:
        case = deepcopy(self.baseline)
        case["fundedObserverReplay"]["finalizedInclusionHeights"][0] = 7
        self.rejected(case, "funded_receipt_or_state_mismatch")

    def test_rejects_fabricated_same_head_revision_and_output_hashes(self) -> None:
        case = deepcopy(self.baseline)
        case["status"] = "passed"
        case["sameHeadReplay"].update({
            "status": "passed",
            "revision": case["basisRevision"],
            "processorOutputSha256": "1" * 64,
            "historyOutputSha256": "2" * 64,
            "fundedOutputSha256": "3" * 64,
        })
        self.rejected(case,
                      "same_head_claim_requires_retained_replay_outputs_and_current_artifact_bytes")


if __name__ == "__main__":
    unittest.main()
