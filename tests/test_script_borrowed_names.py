"""Resolve every name that a script reads from another script it loads with runpy."""
import ast
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
STARTS_A_LEDGER_WHEN_LOADED = ROOT / "sdk/typescript/test/localnet.py"
SCRIPTS = [path for folder in ("scripts", "sdk") for path in sorted((ROOT / folder).rglob("*.py"))
           if "node_modules" not in path.parts and path != STARTS_A_LEDGER_WHEN_LOADED
           and "run_path" in path.read_text()]


def missing_names(path):
    with patch.object(sys, "path", [str(path.parent), *sys.path]):
        names = runpy.run_path(str(path))
    borrowed = {name: value for name, value in names.items()
                if isinstance(value, dict) and {"__name__", "__file__"} <= value.keys()}
    reads = [node for node in ast.walk(ast.parse(path.read_text()))
             if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name)
             and node.value.id in borrowed and isinstance(node.slice, ast.Constant)]
    return len(reads), [f"{path.relative_to(ROOT)}:{node.lineno} reads {node.value.id}[{node.slice.value!r}]"
                        for node in reads if node.slice.value not in borrowed[node.value.id]]


class BorrowedNames(unittest.TestCase):
    def test_every_borrowed_name_exists(self):
        total = 0
        for path in SCRIPTS:
            with self.subTest(path.name):
                count, missing = missing_names(path)
                total += count
                self.assertEqual(missing, [])
        self.assertGreater(total, 0)


if __name__ == "__main__":
    unittest.main()
