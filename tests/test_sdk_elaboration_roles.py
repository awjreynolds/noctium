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


class PairRoles(unittest.TestCase):
    def setUp(self):
        self.pair, self.arguments = COVERAGE["PAIR_OP"], COVERAGE["ARGUMENT_OP"]
        profile = COVERAGE["PAIR_REGISTRATION"]
        self.trace = json.loads((ROOT / profile["RETAINED"]).read_bytes())
        self.trace.update(operations=[self.pair, self.arguments], scope="pair-registration",
                          reportSha256=profile["REPORT"], replaySha256=profile["REPLAY_RECEIPT_SHA256"])
        self.index = {op: {"roles": [{"role": "elaboration", "status": "missing", "repairAction": ""}]}
                      for op in self.trace["operations"]}

    def test_distinct_pair_roots_and_replay(self):
        for op, name in ((self.pair, "witness"), (self.arguments, "arguments")):
            COVERAGE["apply_elaboration"](self.index, self.trace, op)
            role, = self.index[op]["roles"]
            self.assertEqual(role["proofDeclaration"], f"Noctium.SDKPairRegistration.{name}_preservation")
            self.assertEqual(role["replaySha256"], self.trace["replaySha256"])

    def test_joint_gate_alone_is_insufficient(self):
        self.trace["evidence"] = self.trace["evidence"][:1]
        for op in self.index:
            with self.assertRaisesRegex(ValueError, "subject or theorem"):
                COVERAGE["apply_elaboration"](self.index, self.trace, op)

    def test_caller_requires_route_state(self):
        op = COVERAGE["CALLER_OP"]
        index = {op: self.index[self.pair]}
        trace = json.loads((ROOT / "docs/development/sdk-caller-source.json").read_bytes())
        trace.update(operations=[op], scope="caller-source", reportSha256="report")
        trace["evidence"] = [item for item in trace["evidence"]
                             if not item["declaration"].endswith(".route_preserved")]
        with self.assertRaisesRegex(ValueError, "subject or theorem"):
            COVERAGE["apply_elaboration"](index, trace, op)


if __name__ == "__main__":
    unittest.main()
