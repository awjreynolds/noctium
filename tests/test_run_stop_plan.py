import copy
import hashlib
import importlib.util
import sys
import unittest
from pathlib import Path

MODULE = Path(__file__).resolve().parents[1] / "scripts/proofs/run_stop_plan.py"
SPEC = importlib.util.spec_from_file_location("run_stop_plan", MODULE)
stop = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = stop
SPEC.loader.exec_module(stop)


class TestStopPlan(unittest.TestCase):
    def setUp(self):
        self.raw = stop.PLAN.read_bytes()
        self.plan = stop.decode_plan(self.raw)
        self.circuit = stop.read_circuit()
        self.initial = stop.state()
        self.bindings = {"a": hashlib.sha256(stop.CODES[0]).digest(),
                         "b": hashlib.sha256(stop.CODES[1]).digest(),
                         "already": 0}

    def execute(self, initial=None, **kwargs):
        return stop.execute(self.plan, self.initial if initial is None else initial,
                            self.bindings, **kwargs)

    def test_plan_digest(self):
        self.assertEqual(len(self.raw), 3978)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), stop.PLAN_SHA)
        with self.assertRaisesRegex(stop.Refused, "plan digest mismatch"):
            stop.decode_plan(self.raw[:-1] + b" ")

    def test_only_stopped_changes(self):
        result = stop.run(self.raw, self.circuit)
        self.assertEqual(result["stateBefore"][:2], result["stateAfter"][:2])
        self.assertEqual(result["stateBefore"][2]["normalizedAtomHex"], "")
        self.assertEqual(result["stateAfter"][2]["normalizedAtomHex"], "01")
        self.assertEqual(result["initialStack"][:2], result["finalStack"][:2])
        self.assertEqual([x["strength"] for x in result["finalStack"]], ["weak", "weak", "strong"])
        self.assertEqual([x["name"] for x in result["reads"]], ["a", "b", "already"])
        self.assertEqual([x["value"] for x in result["reads"]], result["stateBefore"])
        self.assertEqual(result["stateAfter"], result["finalStack"][2]["value"]["cells"])

    def test_zero_alignment_and_padding(self):
        self.assertEqual(stop.cell(1, 0).record(), {
            "kind": "cell", "alignment": "bytes:1", "normalizedAtomHex": "", "fieldRepr": [1, 1, 0]})
        self.assertEqual(stop.cell(32, bytes(32)).fields(), [1, 32, 0, 0])
        self.assertEqual(stop.cell(32, bytes([9]) + bytes(31)).fields(), [1, 32, 0, 9])
        self.assertEqual(stop.cell(32, bytes(31) + b"\x80").fields(), [1, 32, 128, 0])

    def test_circuit_comparison(self):
        result = stop.run(self.raw, self.circuit)
        self.assertEqual(len(result["steps"]), 12)
        self.assertEqual([s["circuitRow"] for s in result["steps"]], list(range(152, 162)) + [163, 164])
        for step in result["steps"]:
            self.assertEqual(step["symbolicWords"], step["circuitWords"])
            self.assertEqual(step["words"], step["resolvedCircuitWords"])

    def test_stopped_read_refuses(self):
        with self.assertRaisesRegex(stop.Refused, "read mismatch: already"):
            self.execute(stop.state(True))

    def test_changed_slot(self):
        self.plan["operations"][1]["slot"] = 1
        with self.assertRaisesRegex(stop.Refused, "read mismatch: a"):
            self.execute()

    def test_exchanged_steps(self):
        ops = self.plan["operations"]
        ops[1], ops[2] = ops[2], ops[1]
        with self.assertRaisesRegex(stop.Refused, "popeq requires cell"):
            self.execute()

    def test_removed_step(self):
        result = self.execute()
        del result["steps"][3]
        with self.assertRaisesRegex(stop.Refused, "impact step count mismatch"):
            stop.compare_impact(result, self.circuit)
        del self.plan["operations"][-1]
        with self.assertRaisesRegex(stop.Refused, "impact step count mismatch"):
            stop.run_decoded(self.plan, self.circuit, self.initial, self.bindings)

    def test_weak_write(self):
        self.plan["operations"][10]["storage"] = False
        with self.assertRaisesRegex(stop.Refused, "weak state returned"):
            self.execute()

    def test_missing_storage_mark(self):
        del self.plan["operations"][10]["storage"]
        with self.assertRaisesRegex(stop.Refused, "missing storage mark"):
            self.execute()

    def test_unknown_step(self):
        self.plan["operations"][0]["op"] = "unknown"
        with self.assertRaisesRegex(stop.Refused, "unknown step: unknown"):
            self.execute()

    def test_extra_stack(self):
        self.plan["operations"].append({"op": "dup"})
        with self.assertRaisesRegex(stop.Refused, "final stack wrong length"):
            self.execute()

    def test_read_length_is_not_optional(self):
        self.plan["operations"][8]["alignment"] = "bytes:2"
        with self.assertRaisesRegex(stop.Refused, "read mismatch: already"):
            self.execute()

    def test_same_count_different_word(self):
        result = self.execute()
        self.circuit["instructions"][152]["inputs"][-1] = "0x01"
        with self.assertRaisesRegex(stop.Refused, "impact words mismatch at step 2"):
            stop.compare_impact(result, self.circuit)

    def test_same_count_wrong_read_name(self):
        result = self.execute()
        self.circuit["instructions"][153]["inputs"][3] = "%input__noctium_bytes_b_0"
        with self.assertRaisesRegex(stop.Refused, "impact words mismatch at step 3"):
            stop.compare_impact(result, self.circuit)

    def test_unknown_impact_name(self):
        result = self.execute()
        self.circuit["instructions"][153]["inputs"][3] = "%not_a_public_input"
        with self.assertRaisesRegex(stop.Refused, "impact input is not a declared public read"):
            stop.compare_impact(result, self.circuit)

    def test_duplicate_read_binding(self):
        self.plan["reads"].append(copy.deepcopy(self.plan["reads"][0]))
        with self.assertRaisesRegex(stop.Refused, "ambiguous read declaration"):
            self.execute()


if __name__ == "__main__":
    unittest.main()
