import copy
import importlib.util
import json
from pathlib import Path
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("release", ROOT/"scripts/proofs/evaluate_release.py")
release = importlib.util.module_from_spec(spec)
spec.loader.exec_module(release)


class ReleaseTests(unittest.TestCase):
    def setUp(self):
        self.circuit, self.plan = release.artifacts()
        self.fresh = release.FINGERPRINTS + (False, False)
        self.code = release.CODES["A"]

    def test_twelve_cases_and_all_orders(self):
        cases, transition = release.compare(self.circuit, self.plan)
        self.assertEqual(len(cases), 12)
        counts, released = release.orders(transition)
        self.assertEqual(sum(x["orders"] for x in counts), 1093)
        self.assertEqual([x["released"] for x in counts], [0, 0, 2, 12, 50, 180, 602])
        self.assertEqual(len(released), 846)
        self.assertTrue(all("A" in o and "B" in o for o in released))
        self.assertEqual(len(set(map(tuple, released))), len(released))
        for flags in release.EXPECTED:
            if flags != (True, True):
                for name in ("A", "B", "wrong"):
                    self.assertIn((flags, name), transition)

    def test_source_table_record(self):
        path = ROOT / "docs/development/two-code-release-evaluator.json"
        actual = json.loads(path.read_bytes())
        expected = json.loads(json.dumps(release.report()))
        self.assertEqual(actual, expected)
        self.assertEqual(actual["notice"], release.DISCLAIMER)

    def test_public_progress_and_equal_fingerprint(self):
        r = release.report()
        self.assertEqual([x["row"] for x in r["publicDifferenceFromFreshState"]], [181, 188])
        self.assertEqual(r["equalFingerprints"]["artificialBypassAfter"], [1, 1])
        self.assertTrue(r["equalFingerprints"]["constructorPlanRefuses"])

    def test_changed_byte(self):
        raw = bytearray((release.FIXTURES/release.CIRCUIT).read_bytes())
        raw[100] ^= 1
        with self.assertRaisesRegex(ValueError, "digest"):
            release.decode(raw, 16173, release.CIRCUIT_SHA)

    def test_changed_plan_byte(self):
        raw = bytearray((release.FIXTURES/release.PLAN).read_bytes())
        raw[100] ^= 1
        with self.assertRaisesRegex(ValueError, "digest"):
            release.decode(raw, 9350, release.PLAN_SHA)

    def test_unknown_op(self):
        c = copy.deepcopy(self.circuit)
        c["instructions"][148]["op"] = "unknown"
        with self.assertRaisesRegex(release.Refusal, "row 148: unknown operation"):
            release.evaluate(c, release.inputs_for(self.code, self.fresh))

    def test_missing_input(self):
        inputs = release.inputs_for(self.code, self.fresh)
        del inputs["%input_earlierB"]
        with self.assertRaisesRegex(release.Refusal, "row 74: missing input"):
            release.evaluate(self.circuit, inputs)

    def test_read_differs(self):
        _, words = release.evaluate(self.circuit, release.inputs_for(self.code, self.fresh))
        stale = self.fresh[:2] + (True, False)
        with self.assertRaisesRegex(release.Refusal, "row 172: ledger read mismatch"):
            release.ledger(words, stale)

    def test_answer_bit_differs_from_state(self):
        c, p = copy.deepcopy(self.circuit), copy.deepcopy(self.plan)
        c["instructions"][194]["vals"] = ["0x00"]
        p["returns"][0]["expression"] = {"tag": "bool", "value": False}
        state = self.fresh[:2] + (False, True)
        with self.assertRaisesRegex(ValueError, "answer bit differs from state"):
            release.call(c, p, state, self.code)

    def test_mutant_and_for_unknown_or(self):
        c = copy.deepcopy(self.circuit)
        c["instructions"][148]["op"] = "and"
        with self.assertRaisesRegex(ValueError, "plan/circuit disagreement"):
            release.call(c, self.plan, self.fresh, self.code)

    def test_mutant_no_already_approved_check(self):
        c = copy.deepcopy(self.circuit)
        c["instructions"][163]["cond"] = "0x01"
        state = self.fresh[:2] + (True, False)
        with self.assertRaisesRegex(ValueError, "plan/circuit answer differs"):
            release.call(c, self.plan, state, self.code)

    def test_mutant_answer_from_prior_state(self):
        c = copy.deepcopy(self.circuit)
        # For B-approved prior state, before-answer is false; A should now return true.
        c["instructions"][194]["vals"] = ["0x00"]
        state = self.fresh[:2] + (False, True)
        with self.assertRaisesRegex(ValueError, "plan/circuit answer differs"):
            release.call(c, self.plan, state, self.code)

    def test_mutant_flags_exchanged(self):
        original_ledger = release.ledger
        def swapped(words, state):
            after, writes = original_ledger(words, state)
            return after[:2] + (after[3], after[2]), writes
        with patch.object(release, "ledger", swapped):
            with self.assertRaisesRegex(ValueError, "table mismatch"):
                release.compare(self.circuit, self.plan)


if __name__ == "__main__":
    unittest.main()
