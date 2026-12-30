"""Tests for the files that scripts/replay-native-220.py finds in a shell script."""

from pathlib import Path
import runpy
import sys
import tempfile
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
shell_reads = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))["shell_reads"]


def reads(text):
    with tempfile.NamedTemporaryFile("w", suffix=".sh") as script:
        script.write(text)
        script.flush()
        return {str(path.relative_to(ROOT)) for path in shell_reads(Path(script.name))}


class ShellReads(unittest.TestCase):
    def test_two_variables_in_one_name_stand_for_any_text(self):
        found = reads('lean "proofs/$stem$part.lean" "tests/$stem$part"\n')
        self.assertIn("proofs/EitherKeyRules.lean", found)
        self.assertIn("tests/test_shell_reads.py", found)
        self.assertNotIn("tests/EitherKey/Leak.lean", found)

    def test_a_variable_for_a_whole_folder_stays_inside_one_name(self):
        self.assertEqual(reads("lean tests/$folder/Leak.lean\n"), {"tests/EitherKey/Leak.lean"})


if __name__ == "__main__":
    unittest.main()
