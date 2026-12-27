import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEMMA = (ROOT / "site/FirstProof.lean").read_text()


def lean(source):
    return subprocess.run(["lean", "--stdin"], input=source, cwd=ROOT, text=True, capture_output=True)


class SliderLemma(unittest.TestCase):
    def test_lean_accepts_the_lemma(self):
        result = lean(LEMMA)
        self.assertEqual((result.returncode, result.stdout + result.stderr), (0, ""))

    def test_lean_refuses_a_sum_of_509(self):
        self.assertEqual(LEMMA.count("= 510"), 1)
        result = lean(LEMMA.replace("= 510", "= 509"))
        self.assertEqual(result.returncode, 1)
        self.assertIn("omega could not prove the goal", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
