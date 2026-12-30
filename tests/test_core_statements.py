"""Check with Lean alone that each core statement is proved by the solution as it is written.

This needs a built library. The comparator is not used. Run: python3 -B tests/test_core_statements.py
"""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
REVIEW = ROOT / "docs/review/core"
sys.path.insert(0, str(ROOT / "scripts"))
import lean_answer

THEOREM = re.compile(r"^theorem (\S+)(.*?):= \{\{proof\}\}", re.M | re.S)


def stated(challenge):
    """Turn each open statement into a theorem that the solution's theorem of that name must prove."""
    def close(match):
        name, statement = match.groups()
        proof = f"by first | exact {name} .. | (apply {name} <;> assumption)"
        return f"theorem {name}Stated{statement}:= {proof}"
    return "import Solution\n" + THEOREM.sub(close, challenge)


class CoreStatements(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        cls.root = Path(cls.folder.name)
        library = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
        cls.path = os.pathsep.join([cls.folder.name, *(str(ROOT / part) for part in library.split(os.pathsep))])
        cls.challenge = (REVIEW / "Challenge.lean.in").read_text()

    def lean(self, *arguments):
        previous = os.environ.get("LEAN_PATH")
        os.environ["LEAN_PATH"] = self.path
        try:
            return lean_answer.lean(*arguments)
        finally:
            if previous is None:
                del os.environ["LEAN_PATH"]
            else:
                os.environ["LEAN_PATH"] = previous

    def answer(self, text):
        source = self.root / "Stated.lean"
        source.write_text(text)
        return self.lean(source)

    def test_the_solution_proves_each_statement(self):
        solution = self.lean("-o", self.root / "Solution.olean", REVIEW / "Solution.lean")
        self.assertEqual((solution.returncode, solution.stdout), (0, ""), solution.stdout)
        self.assertGreater(len(THEOREM.findall(self.challenge)), 1)
        text = stated(self.challenge)
        self.assertNotIn("{{proof}}", text)
        result = self.answer(text)
        self.assertEqual((result.returncode, result.stdout), (0, ""))
        changed = text.replace("[[.native 0xff]]", "[[.native 0xfe]]")
        self.assertNotEqual(changed, text)
        result = self.answer(changed)
        self.assertEqual(result.returncode, 1)
        self.assertIn("checkpointGroup", result.stdout)


if __name__ == "__main__":
    unittest.main()
