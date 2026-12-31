from pathlib import Path
import subprocess
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]


class CompactPage(unittest.TestCase):
    def test_page_matches_record_and_checkout(self):
        name = "the page follows from the record and the files of this checkout"
        result = subprocess.run(
            ["node", "--test", "--test-reporter=tap", f"--test-name-pattern=^{name}$",
             "tests/compact/usual/usual.test.mjs"],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            self.fail(next((line.strip() for line in result.stdout.splitlines() if line.startswith("  error: ")),
                           result.stdout))
        self.assertIn(f"\nok 1 - {name}\n", result.stdout)


if __name__ == "__main__":
    unittest.main()
