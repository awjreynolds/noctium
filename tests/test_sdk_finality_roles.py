"""Keep local receipt evidence on the exact reviewed operation."""
from pathlib import Path
import runpy
import unittest

COVERAGE = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/proofs/sdk-operation-coverage.py"))


class FinalityRoles(unittest.TestCase):
    def setUp(self):
        self.op = "ConstructorPreflight.inspect"
        self.target = {"name": "test", "sha256": "1" * 64}
        self.role = {"role": "deployed-identity", "status": "missing", "repairAction": "required"}
        self.index = {self.op: {"operation": self.op, "artifactSha256": {"plan": "a" * 64},
                               "roles": [self.role]}}
        self.record = {"operation": self.op, "scope": "retained-disposable-ledger-9-finality",
                       "artifactSha256": {"plan": "a" * 64}, "releaseCredit": False,
                       "targetProfile": self.target, "registrySha256": COVERAGE["SDK"]["registry_pin"],
                       "genesis": COVERAGE["FINALIZED"]["FINALITY"]["AUDIT"]["GENESIS"]}

    def apply(self, **changes):
        COVERAGE["apply_finality"](self.index, self.target, self.op, {**self.record, **changes})

    def test_identity_is_scoped_and_unique(self):
        self.apply()
        self.assertEqual(self.role, {"role": "deployed-identity", "scope": self.record["scope"],
                                     "status": "fixture-identity", "finality": self.record})
        with self.assertRaisesRegex(ValueError, "duplicate deployment"):
            self.apply()

    def test_wrong_identity(self):
        for key, value in (("operation", "ConstructorPreflight.constructor"),
                           ("artifactSha256", {"plan": "b" * 64}), ("genesis", "0" * 64),
                           ("registrySha256", "0" * 64), ("targetProfile", {}),
                           ("releaseCredit", True), ("releaseCredit", 0)):
            with self.subTest(field=key):
                with self.assertRaisesRegex(ValueError, "crossed retained deployment"):
                    self.apply(**{key: value})
                self.assertEqual(self.role["status"], "missing")
