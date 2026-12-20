"""Exercise the offline role joins independently of the Lean replay."""
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
COVERAGE = runpy.run_path(str(ROOT / "scripts/proofs/sdk-operation-coverage.py"))


class ElaborationRoles(unittest.TestCase):
    def setUp(self):
        self.op = "ConstructorPreflight.constructor"
        self.role = {"role": "elaboration", "status": "missing", "repairAction": "required"}
        self.index = {self.op: {"roles": [self.role]}}
        self.trace = json.loads((ROOT / "docs/development/sdk-constructor-agreement.json").read_bytes())
        self.trace.update(operations=[self.op, "ConstructorPreflight.inspect"],
                          scope="constructor-agreement", reportSha256="report")

    def apply(self):
        COVERAGE["apply_elaboration"](self.index, self.trace, self.op)

    def test_exact_constructor_root(self):
        self.apply()
        self.assertEqual(self.role["proofDeclaration"],
                         "Noctium.SDKConstructorElaborationAgreement.initializer_agreement")
        with self.assertRaisesRegex(ValueError, "duplicate elaboration proof"):
            self.apply()

    def test_wrong_scope(self):
        self.trace["scope"] = "pair-source"
        with self.assertRaisesRegex(ValueError, "wrong elaboration scope"):
            self.apply()

    def test_wrong_operation(self):
        self.trace["operations"].remove(self.op)
        with self.assertRaisesRegex(ValueError, "subject or theorem"):
            self.apply()

    def test_inspection_alone_does_not_cover_initializer(self):
        self.trace["evidence"] = self.trace["evidence"][1:]
        with self.assertRaisesRegex(ValueError, "subject or theorem"):
            self.apply()

    def test_duplicate_root(self):
        self.trace["evidence"].append(self.trace["evidence"][0])
        with self.assertRaisesRegex(ValueError, "subject or theorem"):
            self.apply()
