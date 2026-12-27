"""Exercise membership and stale evidence gates without changing the inventory."""
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
gate = runpy.run_path(str(ROOT / "scripts/check-native-220.py"))
table = json.loads(gate["TABLE"].read_bytes())
ids = [row["id"] for row in table["rows"]]


class NativeScope(unittest.TestCase):
    def test_inventory(self):
        self.assertEqual(sum(gate["validate"](table).values()), 220)

    def test_frozen_matrix_and_profile(self):
        self.assertEqual(gate["digest"](gate["MATRIX"].read_bytes()), gate["MATRIX_SHA"])
        self.assertEqual(gate["file_hash"](gate["PROFILE"]), gate["PROFILE_SHA"])
        gate["check_scope"](ids)

    def test_each_id_has_a_register_row(self):
        features = json.loads(gate["MATRIX"].read_bytes())["features"]
        gate["check_register"](set(ids), features)
        with self.assertRaisesRegex(ValueError, rf"no register row for \['{ids[0]}'\]"):
            gate["check_register"](set(ids), [f for f in features if f["id"] != ids[0]])

    def test_files_that_tests_read(self):
        name, pin = "build/not-in-a-checkout", "a" * 64
        check = gate["check_test_files"]
        with patch.dict(check.__globals__, pinned_inputs=lambda: {name: pin, "README.md": pin}):
            check("ROW", {name: pin, "LICENSE": gate["file_hash"]("LICENSE")})
            for files in ({name: "b" * 64}, {"build/also-absent": pin}, {"README.md": pin}):
                with self.assertRaisesRegex(ValueError, f"ROW stale test file {next(iter(files))}"):
                    check("ROW", files)
            with self.assertRaisesRegex(ValueError, "does not list the files"):
                check("ROW", None)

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
        names = ["tests/PublicAddressProvider.lean", "runtime/tests/public_address_control_smoke.c"]
        receipt = {"source": names, "sourceSha256": {name: gate["file_hash"](name) for name in names}}
        gate["check_source"](receipt)
        name = names[-1]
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
        receipt = {"source": "examples/BoundedScalars.lean", "sourceSha256": "0" * 64}
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            path = Path(directory) / "receipt.json"
            path.write_text(json.dumps(receipt))
            name = str(path.relative_to(ROOT))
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
        first, second = [row for row in table["rows"] if row["status"] == "accepted"][:2]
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
