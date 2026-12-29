from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
verdicts = runpy.run_path(str(ROOT / "scripts/proofs/entry-verdicts.py"))


def row(entry, reasons, stops_at, check=False):
    return {"source": "a.lean", "contract": "C", "entry": entry, "check": check,
            "reasons": reasons, "stopsAt": stops_at}


class Discovery(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        (self.root / "examples").mkdir()

    def write(self, name, text):
        (self.root / "examples" / name).write_text(text)
        return f"examples/{name}"

    def test_missing_file(self):
        valid = self.write("Valid.lean", "noctium_contract Valid where\n")
        with self.assertRaisesRegex(ValueError, "missing: examples/Missing.lean"):
            verdicts["contracts"](self.root, [valid, "examples/Missing.lean"])

    def test_whitespace(self):
        texts = ("noctium_contract A where", "noctium_contract\tA where",
                 "  noctium_contract A where", "import X\nnoctium_contract\n  A where")
        names = [self.write(f"Case {i}.lean", text) for i, text in enumerate(texts)]
        other = self.write("Other.lean", "noctium_circuit a where\nabbrev noctium_contracts := 1\n")
        self.assertEqual(verdicts["contracts"](self.root, [*names, other]), names)

    def test_no_contract(self):
        other = self.write("Other.lean", "noctium_circuit a where\n")
        for names in ([], [other]):
            with self.assertRaisesRegex(ValueError, "declares a contract"):
                verdicts["contracts"](self.root, names)

    def test_tracked_file_is_deleted(self):
        self.write("Valid.lean", "noctium_contract Valid where\n")
        gone = self.write("Gone.lean", "noctium_contract Gone where\n")
        for command in (["init", "-q"], ["add", "."]):
            subprocess.run(["git", *command], cwd=self.root, check=True)
        (self.root / gone).unlink()
        names = verdicts["tracked"](self.root)
        self.assertEqual(len(names), 2)
        with self.assertRaisesRegex(ValueError, "Gone.lean"):
            verdicts["contracts"](self.root, names)


class Table(unittest.TestCase):
    def test_unexplained_is_no_reason(self):
        text = verdicts["table"]([
            row("a", [], None, check=True), row("b", ["effect x"], "effects"),
            row("c", ["effect x", "state y"], "rows"), row("d", [], "effects")])
        self.assertIn("4 entries: 1 true, 3 false, 1 of them unexplained.", text)
        self.assertIn("| effect x | 2 | 2 | 1 |", text)
        self.assertIn("| state y | 1 | 0 | 0 |", text)
        self.assertIn("| d | false | unexplained, stops at: effects | 0 | effects |", text)
        self.assertNotIn("| unexplained", text.split("entries:")[1])


if __name__ == "__main__":
    unittest.main()
