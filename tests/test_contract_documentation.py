"""Which module texts the comment rule accepts in a Lean file with a contract."""
import importlib
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
lean_hits = importlib.import_module("code_rules.lean").lean_hits

EVERY_PULL_REQUEST = True


class ContractDocumentation(unittest.TestCase):
    def test_contracts_are_documented_for_their_readers(self):
        doc = "/-! What it promises. -/\n"
        heads = {"noctium_contract A where\n": 0, "\n\nnoctium_circuit a where\n": 0,
                 "  noctium_contract A where\n": 0, "def b := 1\n": 1, "theorem b : c := d\n": 1,
                 "noctium_events a\n": 1, "noctium_contracts A where\n": 1, "noctium_contract $name where\n": 1,
                 "def b := 1\nnoctium_contract A where\n": 1, "open C\nnoctium_circuit a where\n": 1,
                 "-- why\nnoctium_contract A where\n": 2, "/- why -/\nnoctium_contract A where\n": 2,
                 doc + "noctium_contract A where\n": 1, "": 1}
        for number, (head, expected) in enumerate(heads.items()):
            with self.subTest(head):
                path = f"examples/Documented{number}.lean"
                rules = [hit.rule for hit in lean_hits(path, "def a := 1\n" + doc + head)]
                self.assertEqual(rules, ["comment"] * expected)
        path = "examples/Excused.lean"
        excuse = "def a := 1\n/-! This is not yet supported. -/\nnoctium_contract A where\n"
        self.assertEqual([hit.rule for hit in lean_hits(path, excuse)], ["excuse"])


if __name__ == "__main__":
    unittest.main()
