"""Check that the import reader returns the whole header or refuses it.

python3 -B tests/test_lean_imports.py
"""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
READER = __import__("lean_imports")


class LeanImports(unittest.TestCase):
    def read(self, text):
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, "A.lean").write_text(text)
            return READER.read(Path(directory), ["A.lean"])["A.lean"]

    def test_every_legal_header_is_read_whole(self):
        for text, modules in (
            ("", ()),
            ("def import_ := 1\n", ()),
            ("import Lean\nimport Noctium.IR\n", ("Lean", "Noctium.IR")),
            ("import Init\nimport  Lean  import Noctium.IR\n", ("Lean", "Noctium.IR")),
            ("import\n  Lean -- import Lost\nimport Noctium.IR", ("Lean", "Noctium.IR")),
            ("/- a /- import B -/ -/\n-- import C\nimport Lean/- x -/\n", ("Lean",)),
            ("module\n\npublic import Lean\npublic meta import Noctium.IR\n", ("Lean", "Noctium.IR")),
            ("module\nimport all Lean\n", ("Lean",)),
            ("import «Noctium».IR\nimport Lean\r\n", ("Noctium.IR", "Lean")),
            ("import Lean\nimport Lean\n/-\nimport Lost\n-/\nopen Lean\n", ("Lean",)),
        ):
            with self.subTest(text):
                self.assertEqual(self.read(text), modules)

    def test_a_header_that_lean_reads_in_part_is_refused(self):
        for text, count in (
            ("import\tNoctium.IR\n", "0 of 1"),
            ("import Lean\nimport\tNoctium.IR\n", "1 of 2"),
            ("import Lean\nimport \t Noctium.IR\nimport Noctium.Field\n", "1 of 3"),
            ("public\timport Noctium.IR\n", "0 of 1"),
        ):
            with self.subTest(text), self.assertRaisesRegex(
                READER.UnreadImports, f"A.lean: Lean read {count} imports. Use spaces and no tab"
            ):
                self.read(text)

    def test_a_header_that_lean_refuses_is_refused(self):
        for text in ("import (\n", "\timport Lean\n", "import all\tLean\n"):
            with self.subTest(text), self.assertRaises(READER.UnreadImports) as refusal:
                self.read(text)
            self.assertIn("expected" if "(" in text else "tabs", str(refusal.exception))


if __name__ == "__main__":
    unittest.main()
