from pathlib import Path
import runpy
import tempfile
import unittest


class UpgradeWorkspace(unittest.TestCase):
    def test_scratch_on_a_fresh_checkout(self):
        scratch = runpy.run_path(str(Path(__file__).with_name("project-upgrade.py")))["scratch"]
        with tempfile.TemporaryDirectory() as root:
            parent = Path(root) / "build/experiments"
            self.assertFalse(parent.exists())
            for _ in range(2):
                with scratch(Path(root)) as folder:
                    self.assertEqual(Path(folder).parent, parent)
                    self.assertTrue(Path(folder).is_dir())
                self.assertFalse(Path(folder).exists())


if __name__ == "__main__":
    unittest.main()
