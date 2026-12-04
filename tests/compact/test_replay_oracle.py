#!/usr/bin/env python3
"""Focused input cases for structural Compact replay JSON."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
VALID_RECEIPT = '{"profile":{"compiler":"0.36.1"},"oracle":{"size":1}}'
VALID_ORACLE = '{"compiler":"0.36.1","nested":{"size":1,"enabled":true}}'


def check(receipt: str, oracle: str) -> subprocess.CompletedProcess[str]:
    scratch_root = ROOT / "build/experiments"
    scratch_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="2259-oracle-", dir=scratch_root) as directory:
        receipt_path = Path(directory) / "receipt.json"
        oracle_path = Path(directory) / "oracle.json"
        receipt_path.write_text(receipt, encoding="utf-8")
        oracle_path.write_text(oracle, encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(ROOT / "tests/compact/replay_oracle.py"),
             str(receipt_path), str(oracle_path)],
            capture_output=True, text=True, check=False,
        )


class ReplayOracleTest(unittest.TestCase):
    def test_valid_objects_and_reordered_keys(self) -> None:
        for oracle in (
            VALID_ORACLE,
            '{"nested":{"enabled":true,"size":1.0},"compiler":"0.36.1"}',
        ):
            with self.subTest(oracle=oracle):
                result = check(VALID_RECEIPT, oracle)
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_ambiguous_oracle_inputs(self) -> None:
        cases = (
            ('{"compiler":"wrong","compiler":"0.36.1"}', "duplicate key 'compiler'"),
            ('{"nested":{"size":1,"size":1}}', "duplicate key 'size'"),
            (VALID_ORACLE + '{}', 'Extra data'),
            ('[1,2,3]', 'root must be an object'),
        )
        for oracle, message in cases:
            with self.subTest(oracle=oracle):
                result = check(VALID_RECEIPT, oracle)
                self.assertEqual(result.returncode, 1)
                self.assertIn('oracle JSON invalid', result.stderr)
                self.assertIn(message, result.stderr)

    def test_ambiguous_receipt_inputs(self) -> None:
        cases = (
            ('{"oracle":{},"oracle":{}}', "duplicate key 'oracle'"),
            (VALID_RECEIPT + '{}', 'Extra data'),
            ('42', 'root must be an object'),
        )
        for receipt, message in cases:
            with self.subTest(receipt=receipt):
                result = check(receipt, VALID_ORACLE)
                self.assertEqual(result.returncode, 1)
                self.assertIn('receipt JSON invalid', result.stderr)
                self.assertIn(message, result.stderr)

    def test_non_json_constants(self) -> None:
        for constant in ('NaN', 'Infinity', '-Infinity'):
            invalid = f'{{"nested":[{constant}]}}'
            for name, receipt, oracle in (
                ('receipt', invalid, VALID_ORACLE),
                ('oracle', VALID_RECEIPT, invalid),
            ):
                with self.subTest(name=name, constant=constant):
                    result = check(receipt, oracle)
                    self.assertEqual(result.returncode, 1)
                    self.assertIn(f'{name} JSON invalid: invalid constant {constant!r}', result.stderr)


if __name__ == "__main__":
    unittest.main()
