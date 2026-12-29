import importlib.util
import unittest
from pathlib import Path

MODULE = Path(__file__).resolve().parents[1] / "scripts/proofs/evaluate_stop.py"
SPEC = importlib.util.spec_from_file_location("evaluate_stop", MODULE)
stop = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(stop)


class StopEvaluation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = stop.report()

    def test_shape_and_digest(self):
        raw = stop.circuit_bytes()
        circuit = stop.decode_circuit(raw)
        self.assertEqual(len(raw), 13698)
        self.assertEqual(len(circuit["instructions"]), 165)
        self.assertEqual({r["op"] for r in circuit["instructions"]}, stop.OPS)
        self.assertEqual(len(stop.OPS), 17)

    def test_code_a(self):
        self.assertTrue(self.record["codeA"]["accepted"])
        self.assertEqual(self.record["codeA"]["output"], [1])

    def test_code_b(self):
        self.assertTrue(self.record["codeB"]["accepted"])
        self.assertEqual(self.record["codeB"]["output"], [1])

    def test_public_equivalence(self):
        a, b = self.record["codeA"], self.record["codeB"]
        self.assertEqual(a, b)
        public, transcript = stop.cases()["codeA"][1:]
        self.assertEqual(a["publicReads"], public)
        self.assertEqual(a["publicImpactInputs"], transcript)
        self.assertEqual(len(a["impactRows"]), 12)
        self.assertEqual(a["impactRows"][-2], [17, 1, 1, 1, 1])
        self.assertEqual(a["piSkips"], [None] * 12)

    def reject(self, name, row, reason):
        self.assertEqual(self.record[name], {
            "accepted": False, "row": row, "reason": reason})

    def test_wrong(self):
        self.reject("wrong", 151, "assertion failed")

    def test_stopped_a(self):
        self.reject("stoppedA", 76, "assertion failed")

    def test_stopped_b(self):
        self.reject("stoppedB", 76, "assertion failed")

    def test_equal_fingerprints(self):
        self.assertTrue(self.record["equalFingerprints"]["accepted"])
        self.reject("equalWrong", 151, "assertion failed")

    def test_byte_mutation(self):
        self.reject("changedByte", None, "circuit digest mismatch")

    def test_unknown_operation(self):
        self.reject("unknownOperation", 1, "unknown operation: unknown")

    def test_missing_input(self):
        self.reject("missingInput", 63, "missing private_input")

    def test_oversized_byte(self):
        self.reject("oversizedByte", 2, "bit range failed")

    def test_impact_mismatch(self):
        private, public, transcript = stop.cases()["codeA"]
        transcript = transcript.copy()
        transcript[-1] ^= 1
        result = stop.evaluate(stop.circuit_bytes(), private, public, transcript)
        self.assertEqual(result, {
            "accepted": False, "row": 164, "reason": "public transcript mismatch"})


if __name__ == "__main__":
    unittest.main()
