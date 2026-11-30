"""Exercise accepted and incomplete Compact regression evidence indexes."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "docs/compatibility/compact-regression-evidence-v1.json"
CHECKER = ROOT / "scripts/check-compact-regression-evidence.py"


def run_checker(*args):
    return subprocess.run(
        [sys.executable, str(CHECKER), *args], cwd=ROOT, capture_output=True, text=True, check=False,
    )


def run_index(index):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "index.json"
        path.write_text(json.dumps(index), encoding="utf-8")
        return run_checker("--index", str(path))


def kernel_self_evidence(index):
    return next(group["evidence"] for group in index["groups"] if "C-ADT-KERNEL-SELF" in group["rows"])


class CompactRegressionEvidenceTests(unittest.TestCase):
    def test_complete_checklist(self):
        result = run_checker("--checklist")
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual(sum(line.startswith("C-") for line in lines), 71)
        self.assertEqual(sum(line.startswith("  ") for line in lines), 198)

    def test_scoped_kernel_self_is_accepted_without_evidence_tokens(self):
        result = run_checker("--row", "C-ADT-KERNEL-SELF")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("SEM | tests/compact/contract-address.mjs:", result.stdout)
        self.assertIn("ZK | runtime/tests/native_contract_address.rs:", result.stdout)
        self.assertIn("LEDGER | docs/development/native-contract-address-localnet-receipt.json:", result.stdout)

    def test_missing_kind_rejects(self):
        index = json.loads(INDEX.read_bytes())
        del kernel_self_evidence(index)["LEDGER"]
        result = run_index(index)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("C-ADT-KERNEL-SELF: missing LEDGER evidence", result.stderr)

    def test_receipt_for_different_operation_rejects(self):
        index = json.loads(INDEX.read_bytes())
        strict_time = next(group for group in index["groups"]
                           if "C-ADT-KERNEL-BLOCKTIMEGREATERTHAN" in group["rows"])
        kernel_self_evidence(index)["LEDGER"] = strict_time["evidence"]["LEDGER"]
        result = run_index(index)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("C-ADT-KERNEL-SELF: LEDGER evidence outside the pinned row scope", result.stderr)

    def test_anchor_must_resolve_at_baseline(self):
        index = json.loads(INDEX.read_bytes())
        kernel_self_evidence(index)["LEDGER"][0]["marker"] = '"activeStateBindsTargetAddress": false'
        result = run_index(index)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("C-ADT-KERNEL-SELF: LEDGER evidence marker missing at baseline", result.stderr)


if __name__ == "__main__":
    unittest.main()
