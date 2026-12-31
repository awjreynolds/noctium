import re
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from test_guide_examples import FENCE, REFUSED, check, noctium

ROOT = Path(__file__).resolve().parents[1]
VAULT = ROOT / "tests/CompactVault"
PAGE = (ROOT / "docs/guide/from-compact.md").read_text()
CONTRACT = (VAULT / "Contract.lean").read_text()
COMPACT = (VAULT / "Vault.compact").read_text()
REPEATED = {
    "const id = disclose(account);",
    "const taken = disclose(amount);",
    "export circuit withdraw(amount: Uint<64>): [] {",
    "noctium_circuit withdrawInputs where",
    "entry withdraw uses withdrawInputs where",
}


def rows(heading):
    """Return the code in each cell of the table below a heading."""
    table = PAGE.split(f"## {heading}\n")[1].split("\n## ")[0]
    lines = re.findall(r"^\| (.*) \|$", table, re.MULTILINE)[2:]
    return [[re.findall(r"`([^`]+)`", cell) for cell in line.split(" | ")] for line in lines]


def written(source):
    """Return the set of code lines of a source without indentation."""
    return {line.strip() for line in source.splitlines()} - {"", "end", "}"}


class VaultPage(unittest.TestCase):
    def test_the_page_shows_the_tested_contract(self):
        self.assertEqual(FENCE.findall(PAGE), [("lean vault", CONTRACT)])

    def test_the_table_translates_every_line(self):
        table = rows("Line by line")
        compact = {code for left, _ in table for code in left}
        ours = {code for _, right in table for code in right}
        named = {"pragma language_version 0.30;", "noctium_contract Vault where"}
        self.assertEqual(compact, written(COMPACT) - REPEATED - named)
        self.assertEqual(ours, written(CONTRACT) - REPEATED - named)

    def test_each_compact_habit_gives_the_quoted_message(self):
        table = rows("Compact forms that we refuse")
        self.assertEqual(len(table), 7)
        sources = []
        for [habit], _, right in table:
            if right:
                self.assertEqual(CONTRACT.count(f"  {right[0]}\n"), 1, right[0])
                sources.append(CONTRACT.replace(f"  {right[0]}\n", f"  {habit}\n"))
            else:
                sources.append(CONTRACT.replace("\n", f"\n{habit}\n", 1))
        with ThreadPoolExecutor(3) as pool:
            for ([habit], [message], _), (status, output) in zip(table, pool.map(check, sources), strict=True):
                with self.subTest(habit=habit):
                    self.assertEqual(status, 1, output)
                    self.assertIn(f"error: {message}", output.splitlines()[0])

    def test_the_vault_passes_its_tests(self):
        result = noctium("test", str(VAULT.relative_to(ROOT)))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertIn("4 passed, 0 failed", output)
        self.assertIn("PASS compiled circuit replay (8 calls)", output)

    def test_the_guard_prevents_the_quoted_stop(self):
        self.assertIn("stops with `unsigned subtraction underflow`", PAGE)
        with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as folder:
            project = Path(folder)
            guard = "when amount <= held "
            self.assertEqual(CONTRACT.count(guard), 1)
            (project / "Contract.lean").write_text(CONTRACT.replace(guard, ""))
            (project / "Tests.lean").write_text((VAULT / "Tests.lean").read_text())
            result = noctium("test", str(project.relative_to(ROOT)))
        output = result.stdout + result.stderr
        self.assertTrue(REFUSED(result), output)
        self.assertIn("unsigned subtraction underflow", output)


if __name__ == "__main__":
    unittest.main()
