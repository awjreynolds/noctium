"""The claim page of the two-code release names the bytes, commit and theorems that were checked."""
import hashlib
import json
from pathlib import Path
import re
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
PAGE = (ROOT / "examples/TwoPersonBlind/CLAIM.md").read_text()
RECORD = json.loads((ROOT / "docs/development/two-code-second-kernel.json").read_text())


def proved_bytes():
    text = "".join((ROOT / f"proofs/CircuitBytes{part}.lean").read_text() for part in ("Front", "Back"))
    parts = re.findall(r"^def part\d+ : ArtifactBytes\.Bytes := \[([\d,\s]*)\]$", text, re.MULTILINE)
    return bytes(int(value) for part in parts for value in part.split(","))


class TwoCodeClaim(unittest.TestCase):
    def test_the_page_names_the_proved_circuit_file(self):
        data = proved_bytes()
        self.assertIn(f"{len(data):,} bytes, SHA-256 {hashlib.sha256(data).hexdigest()},", PAGE)
        self.assertEqual(data, (ROOT / "tests/fixtures/whole-call/TwoCodeRelease.approve.zkir").read_bytes())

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

    def test_only_the_seven_rules_are_accepted(self):
        rules = re.findall(r"^[1-9]\. .+$", PAGE, re.MULTILINE)
        self.assertEqual(len(rules), 7)
        self.assertEqual(hashlib.sha256("\n".join(rules).encode()).hexdigest(), "1193ff05922a1015e17d9c174ebdb91c418666349781c8e55aab76a7efa5068b")
        self.assertIn("Only the rules are accepted.", PAGE)


if __name__ == "__main__":
    unittest.main()
