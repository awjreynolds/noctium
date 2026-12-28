import runpy
import sys
import unittest
from pathlib import Path
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/lean-mutations.py"
sys.path.insert(0, str(SCRIPT.parent))
catalog = runpy.run_path(str(SCRIPT))
mutate = catalog["mutate"]


class LeanMutationTests(unittest.TestCase):
    def test_every_catalog_entry_changes_its_source(self):
        for key, case in catalog["faults"].items():
            with self.subTest(key=key):
                source = Path(f"Noctium/{case[0]}.lean").read_text()
                _, changed = mutate(*case)
                self.assertNotEqual(source, changed)

    def test_context_selects_one_occurrence_after_lines_move(self):
        for prefix in ("", "\n\n"):
            with self.subTest(prefix=prefix), patch.object(
                Path, "read_text", return_value=prefix + "left x\nright x\n"
            ):
                self.assertEqual(
                    mutate("Example", "x", "y", "right «HERE»"),
                    (prefix.count("\n") + 2, prefix + "left x\nright y\n"),
                )

    def test_missing_target(self):
        with patch.object(Path, "read_text", return_value="left x"):
            with self.assertRaisesRegex(ValueError, "missing mutation target"):
                mutate("Example", "x", "y", "right «HERE»")

    def test_repeated_target(self):
        with patch.object(Path, "read_text", return_value="right x\nright x"):
            with self.assertRaisesRegex(ValueError, "ambiguous mutation target"):
                mutate("Example", "x", "y", "right «HERE»")

    def test_overlapping_matches(self):
        with patch.object(Path, "read_text", return_value="aaa"):
            with self.assertRaisesRegex(ValueError, "ambiguous mutation target"):
                mutate("Example", "aa", "b")

    def test_invalid_context(self):
        for context in ("", "left", "«HERE» «HERE»"):
            with self.subTest(context=context), patch.object(Path, "read_text", return_value="x"):
                with self.assertRaisesRegex(ValueError, "invalid mutation context"):
                    mutate("Example", "x", "y", context)


if __name__ == "__main__":
    unittest.main()
