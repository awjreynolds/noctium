import os
import runpy
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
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

    def free_space(self, free):
        usage = SimpleNamespace(free=free)
        return patch.dict(catalog["lean"].__globals__,
                          {"shutil": SimpleNamespace(disk_usage=lambda _: usage)})

    def test_a_full_disk_stops_the_run_before_lean_starts(self):
        with (self.free_space(59 * 2**30), patch.dict(os.environ, {"PATH": ""}),
              self.assertRaisesRegex(RuntimeError, "less than 60 GiB free")):
            catalog["lean"]("tests/Claim.lean")

    def test_a_crash_is_no_detected_fault(self):
        error = "tests/Claim.lean:1:0: error: Expression"
        with tempfile.TemporaryDirectory() as directory:
            program = Path(directory, "lean")
            path = os.pathsep.join([directory, os.environ["PATH"]])
            for end, code in [("exit 1", 1), ("kill -SEGV $$", -11), ("exit 139", 139)]:
                program.write_text(f"#!/bin/bash\necho '{error}'\n{end}\n")
                program.chmod(0o755)
                with (self.subTest(end=end), self.free_space(60 * 2**30),
                      patch.dict(os.environ, {"PATH": path})):
                    if code == 1:
                        self.assertEqual(catalog["check"]("Claim"), error)
                        continue
                    with self.assertRaisesRegex(RuntimeError, f"code {code} in tests/Claim.lean"):
                        catalog["check"]("Claim")


if __name__ == "__main__":
    unittest.main()
