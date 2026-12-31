from pathlib import Path
import subprocess
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]


class CompactPage(unittest.TestCase):
    def test_page_matches_record_and_checkout(self):
        result = subprocess.run(
            ["node", "--test", "--test-reporter=spec", "--test-name-pattern=^the page follows from the record",
             "tests/compact/usual/usual.test.mjs"],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("pass 1\n", result.stdout)
