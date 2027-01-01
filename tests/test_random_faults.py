import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import random_faults as faults

ROWS = [
    {"op": "private_input", "output": "%x", "guard": None},
    {"op": "public_input", "output": "%p", "guard": "%x"},
    {"op": "constrain_bits", "val": "%x", "bits": 8},
    {"op": "constrain_bits", "val": "%p", "bits": 8},
    {"op": "private_input", "output": "%q", "guard": None},
    {"op": "constrain_to_boolean", "val": "%q"},
    {"op": "copy", "val": "%q", "output": "%u"},
    {"op": "constrain_eq", "a": "%x", "b": "%p"},
    {"op": "less_than", "a": "%x", "b": "0xff", "bits": 8, "output": "%l"},
    {"op": "cond_select", "bit": "%l", "a": "%x", "b": "%p", "output": "%s"},
    {"op": "add", "a": "%x", "b": "%p", "output": "%t"},
    {"op": "mul", "a": "%x", "b": "%p", "output": "%m"},
    {"op": "neg", "a": "%x", "output": "%n"},
    {"op": "not", "a": "%l", "output": "%o"},
    {"op": "assert", "cond": "%l"},
    {"op": "and", "inputs": ["%f", "%g"], "output": "%h"},
    {"op": "reverse", "bytes": "%b", "output": "%r"},
    {"op": "concat", "inputs": ["%b", "%r"], "output": "%c"},
    {"op": "nth", "bytes": "%c", "index": 3, "output": "%i"},
    {"op": "impact", "guard": "%x", "inputs": ["%t"]},
]
STEPS = [
    {"op": "push", "storage": True},
    {"op": "insert", "n": 2},
    {"op": "guarded", "guard": {}, "operation": {"op": "addImmediate", "amount": 1}},
    {"op": "mapRemove", "slot": 1},
    {"op": "counterRaiseTo", "slot": 1},
]


class Tables(unittest.TestCase):
    def test_each_fault_changes_only_its_own_kind(self):
        for table, rows in ((faults.CIRCUIT, ROWS), (faults.PLAN, STEPS)):
            for name, change in table.items():
                with self.subTest(fault=name):
                    before = json.dumps(rows)
                    after = change(rows)
                    self.assertNotEqual(after, rows)
                    self.assertEqual(json.dumps(rows), before)
                    kept = [row for row in rows if row in after]
                    self.assertGreaterEqual(len(kept), len(rows) - 2)

    def test_limit_is_raised_by_one_in_little_endian(self):
        self.assertEqual(faults.raised("0xff"), "0001")
        self.assertEqual(faults.raised("0x0001"), "0101")

    def test_an_ignored_boolean_keeps_its_own_rows_and_the_statement(self):
        rows = [*ROWS, {"op": "impact", "guard": "%q", "inputs": ["%q"]}, {"op": "and", "inputs": ["%q", "%f"], "output": "%z"}]
        changed = [(old, new) for old, new in zip(rows, faults.boolean_input_ignored(rows), strict=True) if old != new]
        self.assertEqual([new for _, new in changed], [
            {"op": "copy", "val": "0x01", "output": "%u"}, {"op": "and", "inputs": ["0x01", "%f"], "output": "%z"}])

    def test_only_private_inputs_lose_their_range(self):
        kept = [
            row["val"] for row in faults.private_check_lost(ROWS) if row["op"] == "constrain_bits"
        ]
        self.assertEqual(kept, ["%p"])


class PrivateSteps(unittest.TestCase):
    def test_each_fault_changes_only_its_part_of_the_private_steps(self):
        rule = {"tag": "assert", "condition": {"tag": "bool"}, "message": "known"}
        unnamed = {key: value for key, value in rule.items() if key != "message"}
        whole = {"limits": {"maxSteps": 9}, "functions": [{"body": [rule, unnamed]}], "binding": "b"}
        expected = {
            "private-steps-cut": {"limits": {"maxSteps": 1}},
            "private-assert-renamed": {"functions": [{"body": [{**rule, "message": "another rule"}, unnamed]}]},
            "private-assert-unnamed": {"functions": [{"body": [unnamed, unnamed]}]},
        }
        self.assertEqual(faults.PRIVATE.keys(), expected.keys())
        for name, part in expected.items():
            with self.subTest(fault=name), TemporaryDirectory() as folder:
                control = Path(folder) / "S.e0.witness.control.json"
                control.write_text(json.dumps(whole))
                self.assertTrue(faults.plant(name, Path(folder)))
                self.assertEqual(json.loads(control.read_text()), {**whole, **part})
                self.assertFalse(faults.plant(name, Path(folder)))

    def test_a_contract_without_private_steps_stays_as_it_is(self):
        with TemporaryDirectory() as folder:
            self.assertFalse(faults.plant("private-steps-cut", Path(folder)))


class RecordedCauses(unittest.TestCase):
    def test_only_calls_with_a_recorded_cause_change(self):
        calls = [
            {"call": 1, "preparationRefusal": "missingKey"},
            {"call": 2, "sourceReason": "first", "laterRefusal": {"reason": "second"}},
        ]
        expected = {
            "source-cause-renamed": {"sourceReason": "another cause"},
            "later-cause-renamed": {"laterRefusal": {"reason": "another cause"}},
        }
        self.assertEqual(faults.CAUSE.keys(), expected.keys())
        for name, part in expected.items():
            with self.subTest(fault=name), TemporaryDirectory() as folder:
                recording = Path(folder) / "refused.json"
                recording.write_text(json.dumps(calls))
                self.assertTrue(faults.plant(name, Path(folder) / "artifacts"))
                self.assertEqual(json.loads(recording.read_text()), [calls[0], {**calls[1], **part}])
                self.assertFalse(faults.plant(name, Path(folder) / "artifacts"))


class Files(unittest.TestCase):
    def test_digests_and_the_repeated_circuit_follow_the_change(self):
        with TemporaryDirectory() as folder:
            place = Path(folder)
            entry = {"name": "e0", "nativeCircuitFile": "S.e0.zkir", "nativePlanFile": "S.e0.json"}
            (place / "S.e0.zkir").write_text(json.dumps({"instructions": ROWS}))
            (place / "S.e0.json").write_text(json.dumps({"operations": STEPS}))
            control = place / "S.e0.witness.control.json"
            control.write_text(json.dumps({"binding": json.dumps({"nativeRelation": {}})}))
            (place / "noctium.json").write_text(
                json.dumps({"contracts": [{"name": "S", "entrypoints": [entry]}]})
            )
            self.assertTrue(faults.plant("assert-lost", place))
            circuit = json.loads((place / "S.e0.zkir").read_text())
            binding = json.loads(json.loads(control.read_text())["binding"])
            self.assertEqual(binding["nativeRelation"], circuit)
            self.assertNotIn("assert", [row["op"] for row in circuit["instructions"]])
            [written] = json.loads((place / "noctium.json").read_text())["contracts"][0][
                "entrypoints"
            ]
            self.assertEqual(
                written["nativeCircuitSha256"],
                faults.sha256((place / "S.e0.zkir").read_bytes()).hexdigest(),
            )
            self.assertFalse(faults.plant("assert-lost", place))


if __name__ == "__main__":
    unittest.main()
