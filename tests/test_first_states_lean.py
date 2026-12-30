from pathlib import Path
import runpy
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECK = runpy.run_path(str(ROOT / "scripts/check-first-states.py"))
FILE = "tests/FirstState.lean"


class Elaborated(unittest.TestCase):
    def test_lean_accepts_only_a_closed_theorem_about_the_own_constructor(self):
        found = {FILE: CHECK["constructed"]((ROOT / FILE).read_text())}
        self.assertEqual(found[FILE], ["KeptOwner", "ClosedOwner", "HashedOwner", "GivenPoint", "PromisedOwner"])
        answer = CHECK["elaborated"](ROOT, found, {
            "KeptOwner": ("FirstStateTest.kept", FILE),
            "ClosedOwner": ("FirstStateTest.kept", FILE),
            "HashedOwner": ("FirstStateTest.absent", FILE),
            "PromisedOwner": ("FirstStateTest.promised", FILE)})
        self.assertEqual(sorted(answer["constructed"]), sorted(found[FILE]))
        self.assertEqual(answer["claims"], {
            "KeptOwner": None, "ClosedOwner": "it is about another contract",
            "HashedOwner": "Lean knows no such theorem",
            "PromisedOwner": "its statement is not FirstState, or it needs an assumption"})


if __name__ == "__main__":
    unittest.main()
