import json
from pathlib import Path
import runpy
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
REPORT = runpy.run_path(str(ROOT / "scripts/proofs/report-eligibility-registry.py"))
CHECK = REPORT["funded_reference"]
PATH = REPORT["RECEIPT"]


class ReceiptReferenceTests(unittest.TestCase):
    def setUp(self):
        self.receipt = json.loads(PATH.read_bytes())

        def operation(role):
            bundle = self.receipt["bundles"][role]
            return {"manifest": {"sha256": "shared"},
                    "targetProfile": {"name": self.receipt["chain"]["profile"]},
                    "artifacts": [{"file": f"{role}.{kind}", "role": kind, "sha256": bundle[key]}
                                  for kind, key in (("impact", "impactSha256"), ("zkir", "circuitSha256"))]}

        self.registry = operation("registry")
        self.vault = operation("vault")

    def test_reference_scope(self):
        evidence, related = CHECK(PATH, self.registry, self.vault)
        self.assertIn("40 registry and 87 vault", evidence)
        self.assertIn("does not replay proofs or verify ledger finality", evidence)
        self.assertEqual(related[PATH.name], REPORT["RECEIPT_SHA256"])
        for role, statement in self.receipt["leanVerifiedStatements"].items():
            self.assertEqual(related[role + "Statement"], statement["sha256"])

    def test_altered_and_truncated_receipt(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / PATH.name
            self.receipt["postFinalReplay"]["vaultStateUnchanged"] = False
            for raw in (json.dumps(self.receipt).encode(), PATH.read_bytes()[:100]):
                path.write_bytes(raw)
                with self.assertRaises(ValueError):
                    CHECK(path, self.registry, self.vault)

    def test_different_emission(self):
        self.vault["manifest"]["sha256"] = "other"
        with self.assertRaisesRegex(ValueError, "funded_emission_mismatch"):
            CHECK(PATH, self.registry, self.vault)

    def test_changed_operation(self):
        for role, operation in (("registry", self.registry), ("vault", self.vault)):
            for item in operation["artifacts"]:
                original = item["sha256"]
                item["sha256"] = "0" * 64
                with self.assertRaisesRegex(ValueError, role + "_artifact_mismatch"):
                    CHECK(PATH, self.registry, self.vault)
                item["sha256"] = original
