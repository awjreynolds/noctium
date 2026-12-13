"""Check release report controls against the retained local public bundles."""
import copy
import json
import os
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
AUDIT = runpy.run_path(str(ROOT / "scripts/proofs/check-funded-mint-report.py"))
BUNDLES = (Path(os.environ["NOCTIUM_FUNDED_MINT_BUNDLES"])
           if "NOCTIUM_FUNDED_MINT_BUNDLES" in os.environ else None)


@unittest.skipUnless(BUNDLES is not None and BUNDLES.is_dir(),
                     "set NOCTIUM_FUNDED_MINT_BUNDLES")
class FundedMintReportTest(unittest.TestCase):
    def setUp(self):
        self.report = json.loads(AUDIT["REPORT"].read_bytes())
        self.directories = [BUNDLES / (role + "-bundle") for role, _ in AUDIT["ROLES"]]

    def check(self, report):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "report.json"
            path.write_text(json.dumps(report))
            return AUDIT["audit"](path, self.directories, enforce_pin=False)

    def test_pinned_bundle_and_report(self):
        self.assertEqual(self.check(self.report)["status"], "passed")
        self.assertEqual(AUDIT["audit"](AUDIT["REPORT"], self.directories)["status"], "passed")

    def test_wrong_operation_pin_rejected(self):
        changed = copy.deepcopy(self.report)
        changed["operations"][2]["verifierSha256"] = "00" * 32
        with self.assertRaisesRegex(ValueError, "mint verifierSha256"):
            self.check(changed)

    def test_wrong_finalized_address_rejected(self):
        changed = copy.deepcopy(self.report)
        changed["receipts"]["claimMintAndMint"]["contractAddress"] = (
            changed["receipts"]["deployToken"]["contractAddress"])
        with self.assertRaisesRegex(ValueError, "receipt address order"):
            self.check(changed)

    def test_wrong_chain_rejected(self):
        changed = copy.deepcopy(self.report)
        changed["receipts"]["registerWithKey"]["chain"]["genesis"] = "00" * 32
        with self.assertRaisesRegex(ValueError, "registerWithKey chain"):
            self.check(changed)


if __name__ == "__main__":
    unittest.main()
