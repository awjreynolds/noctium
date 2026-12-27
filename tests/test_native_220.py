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
        counts = gate["validate"](table)
        for status in gate["STATUSES"]:
            self.assertEqual(counts[status], sum(row["status"] == status for row in table["rows"]))
        self.assertEqual(counts["paused"], 1)

    def test_unverified_domain_stays_withdrawn_until_replay(self):
        replay = json.loads(gate["REPLAY"].read_bytes())
        rows = [dict(row) for row in table["rows"]]
        row = next(row for row in rows if row["id"] == "C-ADT-MAP-INSERTCOIN")
        if row["status"] == "needs evidence":
            row["domain"] += " expanded"
            with self.assertRaisesRegex(ValueError, "domain withdrawal"):
                gate["check_withdrawals"](rows, replay)

    def test_a_resolved_withdrawal_requires_a_fresh_review(self):
        check = gate["check_withdrawals"]
        row = {"id": "A", "status": "accepted",
               "result": {"revision": "new", "acceptance": {"commit": "new"}}}
        entry = {"baseResultSha256": "old"}
        manifest = {"baseRevision": gate["WITHDRAWAL_BASE"], "rows": {},
                    "domainWithdrawals": {}, "resolved": {"A": entry}}
        with patch.dict(check.__globals__, load_withdrawals=lambda _: manifest):
            check([row], {"revision": "new"})
            for change in (dict(acceptance={}), dict(revision="old")):
                with self.assertRaisesRegex(ValueError, "fresh reviewed result"):
                    check([{**row, "result": row["result"] | change}], {"revision": "new"})

    def test_rows_without_current_results_are_open(self):
        replay = json.loads(gate["REPLAY"].read_bytes())
        rows = {row["id"]: row for row in table["rows"]}
        stale = [key for key, state in replay["rows"].items()
                 if state.get("needs") == [
                     "no current result is bound to this source revision; replay and review the row"]]
        if replay["revision"] == gate["WITHDRAWAL_REPLAY"]:
            self.assertEqual(len(stale), 173)
        corrections = gate["load_withdrawals"](ROOT).get("corrections", {})
        for key in stale:
            self.assertEqual(rows[key]["status"], "needs evidence")
            self.assertEqual(replay["rows"][key]["state"], gate["receipts"].STALE)
            expected = "(?:stale evidence|counts paused host evidence)"
            if key in corrections and rows[key]["result"]["subjectSha256"] != gate["subject"](rows[key]):
                expected = "missing or mismatched result"
            with self.assertRaisesRegex(ValueError, expected):
                gate["check_result"](rows[key])

    def test_withdrawals_use_pinned_hashes_without_a_git_base(self):
        replay = json.loads(gate["REPLAY"].read_bytes())
        gate["check_withdrawals"](table["rows"], replay)
        manifest = gate["load_withdrawals"](ROOT)
        e0_key = next((key for key, entry in manifest["rows"].items()
                      if entry.get("baseRevision", manifest["baseRevision"])
                      == manifest["baseRevision"]), None)
        if e0_key is None:
            self.assertFalse(any("baseRevision" not in entry for entry in manifest["rows"].values()))
            return
        changed_replay = json.loads(json.dumps(replay))
        changed_replay["revision"] = gate["WITHDRAWAL_REPLAY"]
        changed_replay["rows"][e0_key]["state"] = "replayed on current source"
        open_only = {**manifest, "resolved": {}}
        with (patch.dict(gate["check_withdrawals"].__globals__, load_withdrawals=lambda _: open_only),
              self.assertRaisesRegex(ValueError, f"{e0_key} withdrawal does not have its expected replay state")):
            gate["check_withdrawals"](table["rows"], changed_replay)
        rows = [dict(row) for row in table["rows"]]
        withdrawn = manifest["rows"]
        key = next(iter(withdrawn))
        index = next(i for i, row in enumerate(rows) if row["id"] == key)
        rows[index] = dict(rows[index], result=dict(rows[index]["result"], positive="changed"))
        with self.assertRaisesRegex(ValueError, f"{key} withdrawal requires its old result"):
            gate["check_withdrawals"](rows, replay)

    def test_every_open_row_has_a_current_reason(self):
        replay = json.loads(gate["REPLAY"].read_bytes())["rows"]
        for row in table["rows"]:
            if row["status"] in ("needs evidence", "needs implementation", "blocked"):
                state = replay[row["id"]]
                self.assertTrue(state.get("needs") or state.get("blockedBy")
                                or state.get("awaitsReader") or state["state"] == "needs replay"
                                and row["requiredWork"].strip(), row["id"])
        row = dict(table["rows"][0], status="needs evidence")
        state = dict(replay[row["id"]], state=gate["receipts"].STALE)
        state.pop("needs", None)
        state.pop("blockedBy", None)
        state.pop("awaitsReader", None)
        with self.assertRaisesRegex(ValueError, "open row has no current reason"):
            gate["check_replayed"](row, state, json.loads(gate["REPLAY"].read_bytes())["revision"])

    def test_a_stale_row_cannot_keep_an_accepted_replay(self):
        row = dict(table["rows"][0], status="needs evidence")
        replay = json.loads(gate["REPLAY"].read_bytes())
        state = dict(replay["rows"][row["id"]], state=gate["receipts"].REPLAYED)
        state.pop("awaitsReader", None)
        state.pop("blockedBy", None)
        with self.assertRaisesRegex(ValueError, "status disagrees"):
            gate["check_replayed"](row, state, replay["revision"])

    def test_guide_counts_are_derived_from_register(self):
        counts = gate["validate"](table)
        self.assertEqual(gate["check_summary"](counts), None)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "guide.md"
            line = gate["summary_line"](counts)
            path.write_text(f"{line}\n\n{line}\n")
            changed = dict(counts, **{"needs evidence": counts["needs evidence"] - 1})
            gate["write_summary"](changed, path)
            self.assertEqual(path.read_text().count(gate["summary_line"](changed)), 2)
            with self.assertRaisesRegex(ValueError, "do not match"):
                gate["check_summary"](counts, path)

    def test_frozen_matrix_and_profile(self):
        pins = gate["record_pins"].load("compact-register", {"registerSha256"})
        self.assertEqual(pins["registerSha256"], gate["digest"](gate["MATRIX"].read_bytes()))
        self.assertEqual(gate["file_hash"](gate["PROFILE"]), gate["PROFILE_SHA"])
        gate["check_scope"](ids)

    def test_a_changed_register_waits_until_its_digest_is_recorded(self):
        matrix = json.loads(gate["MATRIX"].read_bytes())
        matrix["features"][0]["observedEvidence"].append("docs/development/a-later-receipt.json")
        with tempfile.TemporaryDirectory() as directory:
            changed = Path(directory) / "matrix.json"
            changed.write_text(json.dumps(matrix))
            pins = gate["record_pins"]
            pins.save("compact-register", {"registerSha256": "0" * 64}, Path(directory))
            with patch.dict(gate["validate"].__globals__, MATRIX=changed, PIN_ROOT=Path(directory)):
                with self.assertRaisesRegex(ValueError, "matrix or native target changed"):
                    gate["validate"](table)
                gate["record_register"]()
                recorded = pins.load("compact-register", {"registerSha256"}, Path(directory))
                self.assertEqual(recorded["registerSha256"], gate["digest"](changed.read_bytes()))
                gate["validate"](table)
                matrix["features"] = [f for f in matrix["features"] if f["id"] != ids[0]]
                changed.write_text(json.dumps(matrix))
                with self.assertRaisesRegex(ValueError, "no register row"):
                    gate["record_register"]()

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
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as directory:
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
        first, second = table["rows"][:2]
        wrong = dict(first, result=dict(first["result"], positive=second["result"]["positive"]))
        with patch.dict(gate["check_result"].__globals__,
                        check_inputs=lambda *_: None, check_test_files=lambda *_: None):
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
