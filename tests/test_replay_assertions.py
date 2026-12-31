import tempfile
import unittest
from pathlib import Path

from test_guide_examples import ROOT, noctium


class AssertionReport(unittest.TestCase):
    def report(self, example, source, tests):
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=example, dir=scratch) as folder:
            path = Path(folder)
            (path / "Contract.lean").write_text(source)
            (path / "Tests.lean").write_text(tests)
            result = noctium("test", str(path.relative_to(ROOT)))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("PASS compiled circuit replay", result.stdout)
        return [line for line in result.stdout.splitlines() if line.startswith("Assert ")]

    def test_five_contracts(self):
        for name, message in [
            ("Vault", "empty deposit"), ("Token", "unknown account"),
            ("Owned", "supply overflow"), ("Escrow", "release expired"), ("Ballot", "expired"),
        ]:
            with self.subTest(example=name):
                project = ROOT / "examples" / name
                lines = (project / "Contract.lean").read_text().splitlines()
                index = next(i for i, line in enumerate(lines) if line.endswith(f'"{message}"'))
                lines[index:index] = ['    when false assert false, "unreachable"', lines[index]]
                rows = self.report(name, "\n".join(lines) + "\n", (project / "Tests.lean").read_text())
                for offset, text in enumerate(["unreachable", message, message], 1):
                    self.assertTrue(any(row.startswith("Assert unnoticed") and
                                        f'Contract.lean:{index + offset}:5' in row and
                                        f'"{text}"' in row for row in rows), rows)
                self.assertTrue(any("still refused by assert" in row for row in rows), rows)
                self.assertFalse(any("deadline too early" in row for row in rows), rows)

    def test_replacement_refusal(self):
        project = ROOT / "examples/Token"
        source = (project / "Contract.lean").read_text()
        tests = (project / "Tests.lean").read_text()
        rows = self.report("Token", source, tests)
        self.assertEqual(len(rows), 2, rows)
        for message, reason in [("unknown account", "missing key"), ("insufficient balance", "subtraction")]:
            self.assertTrue(any(row.startswith("Assert noticed only by message") and
                                f'"{message}"' in row and f"still refused by {reason}" in row
                                for row in rows), rows)
        sequences = tests[:tests.index('  unit "')] + tests[tests.index('  sequences "'):]
        rows = self.report("Token", source, sequences)
        self.assertEqual(len(rows), 2, rows)
        self.assertTrue(all(row.startswith("Assert unnoticed") for row in rows), rows)
        self.assertTrue(any("still refused by subtraction" in row for row in rows), rows)

    def test_unused_entry_and_constructor(self):
        project = ROOT / "examples/Vault"
        source = (project / "Contract.lean").read_text()
        source = source.replace("    initialize limit", '''    assert cap > 0, "zero limit"
    assert cap <= 100, "high limit"
    initialize limit''')
        source = source.replace("  public amount : UInt 16", '''  public amount : UInt 16
  assert amount <= 30, "circuit limit"
  assert amount <= 30, "circuit limit"''', 1)
        tests = (project / "Tests.lean").read_text().split("def tests :")[0] + '''
def tests : List Test := [
  unit "bounds" do
    Vault.refuseDeploy 0
    let start ← Vault.deploy 20
    let kept ← refuse start "circuit limit" (put 7 31)
    let kept ← refuse kept "empty deposit" (put 7 0)
    discard (call kept (put 7 5))
]
'''
        rows = self.report("Vault", source, tests)
        self.assertEqual(len(rows), 5, rows)
        self.assertEqual(sum('"circuit limit"' in row for row in rows), 2)
        for message in ["high limit", "deposit exceeds the limit", "insufficient balance"]:
            self.assertTrue(any(f'"{message}"' in row for row in rows), rows)
        self.assertTrue(all(row.startswith("Assert unnoticed") for row in rows), rows)


if __name__ == "__main__":
    unittest.main()
