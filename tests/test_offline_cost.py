import runpy
import unittest
from pathlib import Path

cost = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/offline_cost.py"))


class OfflineCost(unittest.TestCase):
    def setUp(self):
        self.samples = [(["300", "9"], [i * 10**9, (6-i) * 10**9, (i+1) * 10**9], i * 2**20)
                        for i in range(1, 6)]

    def test_independent_minima_and_peak(self):
        self.assertEqual(cost["summarize"](self.samples), ["300", "9", "1.000", "1.000", "2.000", "5.0"])

    def test_missing_run(self):
        with self.assertRaisesRegex(ValueError, "five runs"):
            cost["summarize"](self.samples[:-1])

    def test_counts_must_agree(self):
        self.samples[-1][0][0] = "301"
        with self.assertRaisesRegex(ValueError, "unstable counts"):
            cost["summarize"](self.samples)


if __name__ == "__main__":
    unittest.main()
