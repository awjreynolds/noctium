import runpy
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-always-on-rewrites.py"))


class ReuseBaseline(unittest.TestCase):
    def test_every_row_lookup_uses_the_switch_in_the_copy(self):
        source = REPLAY["without_theorems"](REPLAY["LOWERER"].read_text())
        baseline = REPLAY["baseline_source"]()
        self.assertEqual(baseline.count(".findRow"), source.count(".expressions.lookup") + 1)
        self.assertEqual(baseline.count(".expressions.lookup"), 1)
        self.assertIn("if state.reuse.rows then state.expressions.lookup key else none", baseline)

    def test_the_copy_uses_the_shipped_rewrites(self):
        baseline = REPLAY["baseline_source"]()
        self.assertIn("import Noctium.Backend.Rewrites\n", baseline)
        self.assertIn("open Noctium.Backend.Zkir (Rewrites optimizedInstructions optimizedExpected)", baseline)
        self.assertNotIn("inductive Rewrites where", baseline)


if __name__ == "__main__":
    unittest.main()
