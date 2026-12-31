"""The claim page of the two-code release names the bytes, commit and theorems that were checked."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
PAGE = (ROOT / "examples/TwoPersonBlind/CLAIM.md").read_text()
RECORD = json.loads((ROOT / "docs/development/two-code-second-kernel.json").read_text())


TRACE = runpy.run_path(str(ROOT / "scripts/proofs/release-trace.py"))


class TwoCodeClaim(unittest.TestCase):
    def test_the_page_names_the_proved_circuit_file(self):
        data = TRACE["proved"](ROOT)
        self.assertIn(f"{len(data):,} bytes, SHA-256 {hashlib.sha256(data).hexdigest()},", PAGE)

    def test_the_page_names_the_commit_that_the_second_checker_accepted(self):
        self.assertIn(f"Noctium commit {RECORD['commit'][:9]}.", PAGE)
        self.assertEqual(RECORD["theorems"], [
            "TwoPersonBlind.rules", "TwoPersonBlind.source_history", "TwoPersonBlind.circuit_history"])
        self.assertEqual(RECORD["axioms"], "Classical.choice Quot.sound propext")

    def test_the_page_names_the_file_and_the_ledger_of_the_recorded_run(self):
        run = json.loads((ROOT / "docs/development/release-trace.json").read_text())
        self.assertIn(f"SHA-256 {run['live']['circuitSha256']},", PAGE)
        self.assertIn(f"That node runs ledger {run['node']['ledger']}, not the target.", PAGE)
        self.assertNotEqual(run["node"]["ledger"], run["target"]["ledger"])

    def test_the_seven_accepted_rules_are_unchanged(self):
        rules = re.findall(r"^[1-9]\. .+$", PAGE, re.MULTILINE)
        self.assertEqual(len(rules), 7)
        self.assertEqual(hashlib.sha256("\n".join(rules).encode()).hexdigest(), "1193ff05922a1015e17d9c174ebdb91c418666349781c8e55aab76a7efa5068b")

    def test_the_page_is_accepted_and_the_formal_rules_are_not(self):
        sentences = re.split(r"(?<=\.)\s+", PAGE)
        self.assertEqual([text for text in sentences if re.search(r"maintainer|formal.*accept|accept.*formal", text, re.IGNORECASE | re.DOTALL)], [
            "The maintainer accepted them on 29 December 2026, before the contract was written.",
            "The maintainer accepted this page on 30 December 2026.",
            "They got their form after the maintainer accepted the plain rules and before the contract was written.",
            "The maintainer did not accept the formal text."])

    def test_only_the_commit_of_the_accepted_page_may_change(self):
        page, count = re.subn(r"Noctium commit [0-9a-f]{9}\.", "Noctium commit COMMIT.", PAGE)
        self.assertEqual(count, 1)
        self.assertEqual(hashlib.sha256(page.encode()).hexdigest(), "f44847197fa93d893edd02ebbd9f81aab4e10201e3b3bfa6a9d35b996092225d")


if __name__ == "__main__":
    unittest.main()
