"""Exercise membership and stale evidence gates without changing the inventory."""
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
gate = runpy.run_path(str(ROOT / "scripts/check-native-220.py"))
table = json.loads(gate["TABLE"].read_bytes())
ids = [row["id"] for row in table["rows"]]


class NativeScope(unittest.TestCase):
    def test_inventory(self):
        self.assertEqual(sum(gate["validate"](table).values()), 220)

    def test_frozen_matrix_and_profile(self):
        self.assertEqual(gate["digest"](gate["MATRIX"].read_bytes()), gate["MATRIX_SHA"])
        self.assertEqual(gate["file_hash"](gate["PROFILE"]), gate["PROFILE_SHA"])
        features = json.loads(gate["MATRIX"].read_bytes())["features"]
        gate["check_scope"]([f["id"] for f in features if f["layer"] != "noctium-extension"])
        gate["check_scope"](ids)

    def test_missing(self):
        with self.assertRaisesRegex(ValueError, "expected 220"):
            gate["check_scope"](ids[1:])

    def test_duplicate_replaces_an_id(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            gate["check_scope"]([ids[1], *ids[1:]])

    def test_wrong_member(self):
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            gate["check_scope"](["C-NATIVE-POSEIDON", *ids[1:]])

    def test_all_receipt_inputs(self):
        receipt = json.loads((ROOT / "tests/public-address-control-retry-evidence.json").read_bytes())
        gate["check_source"](receipt)
        name = receipt["source"][-1]
        receipt["sourceSha256"][name] = "0" * 64
        with self.assertRaisesRegex(ValueError, "stale source"):
            gate["check_source"](receipt)
        del receipt["sourceSha256"][name]
        with self.assertRaisesRegex(ValueError, "incomplete receipt"):
            gate["check_source"](receipt)

    def test_stale_source(self):
        name = "examples/BoundedScalars.lean"
        receipt = {"source": name, "sourceSha256": gate["file_hash"](name)}
        gate["check_source"](receipt)
        receipt["source"] = "tests/RecordConstructor.lean"
        with self.assertRaisesRegex(ValueError, "stale source"):
            gate["check_source"](receipt)

    def test_omitted_receipt_list_does_not_hide_stale_evidence(self):
        name = "docs/development/funded-raw-shielded-receive-localnet-receipt.json"
        with self.assertRaisesRegex(ValueError, "stale source"):
            gate["check_receipts"]({name: gate["file_hash"](name)})

    def test_stale_shared_production_input(self):
        row = table["rows"][0]
        record = json.loads((ROOT / row["result"]["record"]).read_bytes())
        inputs = record["sharedInputs"]
        self.assertIn("Noctium/Backend/NativeProducer.lean", inputs)
        inputs["Noctium/Backend/NativeProducer.lean"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "stale evidence"):
            gate["check_inputs"](row["id"], inputs)

    def test_swapped_bound_observation(self):
        first, second = table["rows"][:2]
        wrong = dict(first, result=dict(first["result"], positive=second["result"]["positive"]))
        with self.assertRaisesRegex(ValueError, "mismatched observation"):
            gate["check_result"](wrong)

    def test_requirement_change_invalidates_binding(self):
        row = table["rows"][0]
        changed = dict(row, requiredWork="Skip the boundary")
        self.assertNotEqual(gate["subject"](row), gate["subject"](changed))

    def test_swapped_result(self):
        first, second = table["rows"][:2]
        wrong = dict(first, result={"subjectSha256": gate["subject"](second)})
        with self.assertRaisesRegex(ValueError, "mismatched result"):
            gate["check_result"](wrong)

    def test_unverified_acceptance(self):
        row = dict(table["rows"][0], result=None)
        with self.assertRaisesRegex(ValueError, "missing or mismatched"):
            gate["check_result"](row)


if __name__ == "__main__":
    unittest.main()
