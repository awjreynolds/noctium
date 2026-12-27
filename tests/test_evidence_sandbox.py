import importlib
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
shared = importlib.import_module("test_evidence_overlap")
node = shared.node


class Sandbox(shared.Worlds):
    def test_a_step_cannot_write_or_read_an_output_of_a_running_step(self):
        for command in ("echo wrong > b", "cat b"):
            with self.subTest(command):
                world = self.world({"R1": node(outputs=["a"]), "R2": node(outputs=["b"])},
                                   {"R1": f"meet R2; {command}", "R2": "echo two > b; meet R1; sleep .3"})
                self.assertEqual(world.run(), {"R1": "FAILED", "R2": "PASS"})
                self.assertIn("Operation not permitted", Path(world.detail("R1")).read_text())
                self.assertEqual((world.root / "b").read_text(), "two\n")
                self.assertEqual(world.commits(), {"R2": ["b"]})

    def test_a_step_that_only_compares_cannot_change_its_record(self):
        world = self.world({"R1": node(outputs=["a"], compares=True), "R2": node(overlap=["tree"])},
                           {"R1": "meet R2; cat a; echo new > a", "R2": "meet R1"})
        self.assertEqual(world.run(), {"R1": "FAILED", "R2": "PASS"})
        self.assertEqual((world.root / "a").read_text(), "old\n")


if __name__ == "__main__":
    unittest.main()
