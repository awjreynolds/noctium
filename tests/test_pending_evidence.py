"""A pending result is unavailable to all evidence consumers."""

from pathlib import Path
import re
import sys
import unittest
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import pending_evidence as evidence


class Pending(unittest.TestCase):
    record = {"record": "report", "step": "R5", "reason": "previous runtime", "digest": "a" * 64}

    def inventory(self, entries, reviewed=None):
        return evidence.partition({"report": "R5"}, {"R5", "R9b"}, {"report": "a" * 64},
                                  reviewed or {}, entries)

    def test_scope_links_name_the_current_lean_sources(self):
        page = ROOT / "docs/review/scope.md"
        rows = re.findall(r"\]\(([^)]+\.lean)\) `([0-9a-f]{64})`", page.read_text())
        self.assertGreaterEqual(len(rows), 4)
        for link, digest in rows:
            with self.subTest(link=link):
                self.assertEqual(evidence.digest((page.parent / link).read_bytes()), digest)

    def test_claim_summary_names_its_recorded_source_artifact_and_export(self):
        record = evidence.read(ROOT / "tests/private-claim-lowering-evidence.json")
        page = (ROOT / "docs/development/private-claim-lowering-proofs.md").read_text()
        paragraph = next(line for line in page.splitlines() if "[qualification summary]" in line)
        self.assertEqual(re.findall(r"`([0-9a-f]{64})`", paragraph),
                         [record[key] for key in ("sourceSha256", "artifactSha256", "proofExportSha256")])

    def test_unlisted_stale_record(self):
        with self.assertRaisesRegex(ValueError, "missing from pending"):
            self.inventory([])

    def test_current_record_cannot_be_pending(self):
        reviewed = {"report": "a" * 64}
        self.assertEqual(self.inventory([], reviewed), {})
        with self.assertRaisesRegex(ValueError, "current record"):
            self.inventory([self.record], reviewed)

    def test_renewal_requires_matching_bytes_and_step(self):
        for change, reason in (({"step": "R9b"}, "wrong renewal"), ({"digest": "b" * 64}, "pending record changed"),
                               ({"reason": ""}, "invalid pending")):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, reason):
                self.inventory([self.record | change])
        with self.assertRaisesRegex(ValueError, "reviewed digest changed"):
            self.inventory([], {"report": "b" * 64})

    def test_growth_requires_changed_sources(self):
        waiting = self.inventory([self.record])
        evidence.growth({}, waiting, False)
        evidence.growth(waiting, {}, True)
        with self.assertRaisesRegex(ValueError, "grew"):
            evidence.growth({}, waiting, True)

    def test_no_pending_credit(self):
        waiting = self.inventory([self.record])
        row = {"status": "accepted", "id": "row", "evidence": ["report"], "result": {"record": "other"}}
        gate = {"gate": "gate", "operation": "entry", "claim": "claim", "evidence": {"report": "a" * 64}}
        with self.assertRaisesRegex(ValueError, "row credits report"):
            evidence.check_credit(waiting, [row], [])
        with self.assertRaisesRegex(ValueError, "gate: claim credits report"):
            evidence.check_credit(waiting, [], [gate])

    def test_reviewed_record_cannot_credit_an_unchecked_theorem(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            record = root / "inventory.json"
            record.write_text('{"claims":[{"name":"Reader.accepts"}]}')
            waiting = {"theorem:Reader.accepts": {"step": "R6-i3"}}
            with self.assertRaisesRegex(ValueError, "inventory.json credits theorem:Reader.accepts"):
                evidence.check_reviewed_records(root, [record.name], waiting)
            evidence.check_reviewed_records(root, [record.name], {})

    def test_a_page_must_disclose_each_pending_reference(self):
        waiting = self.inventory([self.record])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            page = root / "page.md"
            page.write_text("[run](report)\n")
            with self.assertRaisesRegex(ValueError, "missing or stale evidence notice"):
                evidence.check_pages(root, ["page.md"], waiting)
            page.write_text(page.read_text() + evidence.notice("page.md") + "\n")
            evidence.check_pages(root, ["page.md"], waiting)
            with self.assertRaisesRegex(ValueError, "missing or stale evidence notice"):
                evidence.check_pages(root, ["page.md"], {})
            page.write_text("[run](report)\n> Current qualification needs evidence from R5.\n"
                            + evidence.notice("page.md") + "\n")
            with self.assertRaisesRegex(ValueError, "missing or stale evidence notice"):
                evidence.check_pages(root, ["page.md"], waiting)

    def test_the_notice_names_the_target_and_no_internal_step(self):
        target = evidence.read(ROOT / evidence.TARGET)
        for page in evidence.read(ROOT / evidence.KEEP)["page"]:
            text = (ROOT / page).read_text()
            for line in [line for line in text.splitlines() if line.startswith(evidence.NOTICE)]:
                with self.subTest(page):
                    self.assertIn(f"Ledger {target['ledger']} with ZKIR {target['zkir']}.", line)
                    self.assertNotRegex(line, r"\bR\d")


if __name__ == "__main__":
    unittest.main()
