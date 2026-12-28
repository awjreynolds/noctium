"""Focused offline mutations for retained native workload evidence."""

import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-native-workload-evidence.py"))
HELPER_EVENT_ID = "E-NATIVE321-HELPER-EVENTS"


def inputs():
    matrix = json.loads(CHECK["MATRIX_PATH"].read_bytes())
    _profile_bytes, profile = CHECK["pinned_json"](
        CHECK["PROFILE_PATH"], CHECK["PROFILE_SHA256"], "target_profile")
    return matrix, profile


class NativeWorkloadEvidenceTests(unittest.TestCase):
    def use_claim_test_inputs(self):
        workload = CHECK["WORKLOAD"]
        report_path = ROOT / workload["REPORT"]
        raw = report_path.read_bytes()
        if workload["digest"](raw) != "c19ba952b386b65fea31fa248082c468254625822cfe75fdf49269e548b31014":
            return
        inventory = json.loads((ROOT / "docs/compatibility/pending-evidence.json").read_bytes())
        held = {row["record"]: row["digest"] for row in inventory["pending"]
                if row["step"] == "R9d-Private-claim"}
        for key in ("REPORT", "MATRIX", "HOLDER"):
            name = workload[key]
            self.assertEqual(held[name], workload["digest"]((ROOT / name).read_bytes()))
        self.assertEqual(workload["pins"](), {"report": workload["digest"](raw), "matrix": workload["BASE"]})
        with self.assertRaisesRegex(ValueError, "claim_matrix_mismatch"):
            CHECK["build_report"]()
        with self.assertRaisesRegex(ValueError, "claim_citation_mismatch"):
            CHECK["validate_claim"](inputs()[0])
        history = (ROOT / "docs/compatibility" / workload["HISTORY"]).read_bytes()
        self.assertEqual(workload["digest"](history), "1acb184d2a938ee383b9c5a7829dd00248c3e7932ccf5567bf4af4cdbb3da895")
        report = json.loads(history)
        report["hosts"] = {"rust": report["hosts"]["rust"]}
        record = (ROOT / workload["RECORD"]).read_bytes()
        heights = workload["validate"](report, json.loads(record), workload["digest"](record))
        matrix = CHECK["MATRIX_PATH"]
        fixtures = {report_path: workload["encoded"](report),
                    matrix: workload["matrix_bytes"](matrix.read_bytes(), heights)}
        read = Path.read_bytes
        self.enterContext(patch.object(Path, "read_bytes", lambda path: fixtures.get(path.resolve()) or read(path)))
        self.enterContext(patch.dict(workload, pins=lambda root: {
            "report": workload["digest"](fixtures[report_path]), "matrix": workload["digest"](fixtures[matrix])}))
        print("R9d-Private-claim pending. Testing refusals with the historical Rust host only.")

    def test_pinned_inventory_and_fixtures(self):
        self.use_claim_test_inputs()
        report = CHECK["build_report"]()
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["inventory"]["sourceEntityRows"], 67)
        self.assertEqual(report["inventory"]["globalSourceOnlyNotes"], ["E-UPSTREAM-TEST-DEFINITIONS"])
        self.assertEqual(report["inventory"]["copyObservation"]["copyOpcodeCount"], 36)
        self.assertEqual(report["fixtures"]["boolean"]["positiveCases"], 4)
        self.assertEqual(report["fixtures"]["boolean"]["negativeCases"], 6)
        self.assertFalse(report["fixtures"]["boolean"]["proof"])
        self.assertFalse(report["fixtures"]["jubjub"]["ledger"])
        self.assertIn("does not qualify current source", report["scope"])

    def test_matrix_has_both_receipt_producers(self):
        graph = json.loads((ROOT / "scripts/evidence-graph.json").read_bytes())
        self.assertTrue({"R9d-deployment", "R9b"} <= set(graph["R9d-Private-claim"]["after"]))

    def test_helper_heights_follow_the_pinned_live_receipt(self):
        workload = CHECK["WORKLOAD"]
        raw = CHECK["MATRIX_PATH"].read_bytes()
        altered = json.loads(raw)
        altered["evidenceRegister"][HELPER_EVENT_ID]["ledgerHeights"] = [11, 12, 13]
        receipt = json.loads((ROOT / "tests/standard-helper-event-localnet-evidence.json").read_bytes())
        expected = [receipt["receipts"][k]["height"] for k in ("deployment", "active", "inactive")]
        result = json.loads(workload["matrix_bytes"](workload["encoded"](altered), [71, 92]))
        self.assertEqual(result["evidenceRegister"][HELPER_EVENT_ID]["ledgerHeights"], expected)
        with patch.dict(workload["matrix_bytes"].__globals__, regular=lambda path: b"{}"):
            with self.assertRaisesRegex(ValueError, "wrong helper event receipt digest"):
                workload["matrix_bytes"](raw, [71, 92])

    def test_only_the_rust_claim_reference_and_heights_change(self):
        workload = CHECK["WORKLOAD"]
        raw = CHECK["MATRIX_PATH"].read_bytes()
        updated = workload["matrix_bytes"](raw, [71, 92])
        matrix = json.loads(updated)
        claim = matrix["evidenceRegister"]["E-NATIVE4-CLAIM"]
        self.assertEqual(claim["ledgerHeights"], [71, 92])
        self.assertEqual(claim["refs"][-1], workload["CURRENT"])
        claim["proof"] = False
        with self.assertRaisesRegex(ValueError, "changed matrix outside"):
            workload["matrix_bytes"](workload["encoded"](matrix), [71, 92])

    def test_rust_replay_is_bound_to_the_audited_deployment(self):
        self.use_claim_test_inputs()
        workload = CHECK["WORKLOAD"]
        record = (ROOT / workload["RECORD"]).read_bytes()
        report = json.loads((ROOT / workload["REPORT"]).read_bytes())

        def validate():
            return workload["validate"](report, json.loads(record), workload["digest"](record))

        self.assertEqual(validate(), [row["height"] for row in json.loads(record)["audit"]["observations"]])
        with patch.dict(report, deploymentSha256="0" * 64):
            self.assertRaisesRegex(ValueError, "wrong Rust claim evidence", validate)
        with patch.dict(report["hosts"], other={}):
            self.assertRaisesRegex(ValueError, "wrong Rust claim evidence", validate)
        with patch.dict(report["stateReplay"], finalStateSha256="0" * 64):
            self.assertRaisesRegex(ValueError, "wrong Rust claim state replay", validate)
        with patch.dict(report["stateReplay"], nodeInvoked=True):
            self.assertRaisesRegex(ValueError, "wrong Rust claim state replay", validate)

    def test_claim_record_circuit_and_obligations_are_bound(self):
        self.use_claim_test_inputs()
        matrix, _ = inputs()
        CHECK["validate_claim"](matrix)
        claim = matrix["evidenceRegister"]["E-NATIVE4-CLAIM"]
        for field, value, error in (("zkirPin", "0" * 40, "claim_deployment_mismatch"),
                                    ("negativeEvidence", "The checker rejected the claim.", "claim_rejection_mismatch"),
                                    ("ledgerHeights", [claim["ledgerHeights"][0], claim["ledgerHeights"][1] + 1], "claim_deployment_mismatch"),
                                    ("opcodeCounts", {**claim["opcodeCounts"], "impact": 20}, "claim_opcode_mismatch"),
                                    ("refs", claim["refs"][:-1], "claim_citation_mismatch")):
            with self.subTest(field=field), patch.dict(claim, {field: value}):
                self.assertRaisesRegex(ValueError, error, CHECK["validate_claim"], matrix)
        for row in matrix["nativeLedgerObligations"]:
            if "E-NATIVE4-CLAIM" in row["evidenceIds"]:
                with patch.dict(row, status="verified"):
                    self.assertRaisesRegex(ValueError, "claim_obligation_mismatch", CHECK["validate_claim"], matrix)
        assertion = next(row for row in matrix["entries"] if row["id"] == "ZKIR-OP-ASSERT")
        assertion["evidence"]["ids"].remove("E-NATIVE4-CLAIM")
        self.assertRaisesRegex(ValueError, "claim_opcode_link_mismatch", CHECK["validate_claim"], matrix)

    def test_stale_summary_count_is_rejected(self):
        matrix, _ = inputs()
        matrix["counts"]["workloadEvidence"]["checker"]["instructionVariants"] += 1
        with self.assertRaisesRegex(ValueError, "matrix_workload_counts_stale"):
            CHECK["validate_matrix"](matrix, ROOT)

    def test_orphan_and_duplicate_matrix_evidence_links_are_rejected(self):
        matrix, _ = inputs()
        copy = next(row for row in matrix["entries"] if row["id"] == "ZKIR-OP-COPY")
        copy["evidence"]["ids"] = ["E-NOT-REGISTERED"]
        with self.assertRaisesRegex(ValueError, "orphan_matrix_evidence_link"):
            CHECK["validate_citations"](matrix, ROOT)

        matrix, _ = inputs()
        copy = next(row for row in matrix["entries"] if row["id"] == "ZKIR-OP-COPY")
        copy["evidence"]["ids"].append("E-NOCTIUM321-COPY")
        with self.assertRaisesRegex(ValueError, "duplicate_matrix_evidence_id"):
            CHECK["validate_citations"](matrix, ROOT)

    def test_an_executed_record_names_the_current_revision(self):
        matrix, _ = inputs()
        for name in ("E-NATIVE4-CLAIM", "E-RAW4-BOOL", "E-RAW4-JUBJUB"):
            record = matrix["evidenceRegister"][name]
            with self.subTest(name=name), patch.dict(record):
                record["zkirPin"] = "0" * 40
                self.assertRaisesRegex(ValueError, "execution_evidence_revision_invalid: " + name,
                                       CHECK["validate_citations"], matrix, ROOT)
                del record["zkirPin"]
                self.assertRaisesRegex(ValueError, "execution_evidence_revision_invalid: " + name,
                                       CHECK["validate_citations"], matrix, ROOT)
        row = next(row for row in matrix["entries"] if row["id"] == "ZKIR-OP-ASSERT")
        for stage in CHECK["STAGES"]:
            with patch.dict(row["evidence"], {stage + "WorkloadObserved": False}):
                self.assertRaisesRegex(ValueError, "matrix_row_stage_mismatch: ZKIR-OP-ASSERT." + stage,
                                       CHECK["validate_citations"], matrix, ROOT)

    def test_unresolved_registry_citation_is_rejected(self):
        matrix, _ = inputs()
        matrix["evidenceRegister"]["E-NOCTIUM321-COPY"]["refs"].append("../../missing-copy-evidence.txt")
        with self.assertRaisesRegex(ValueError, "evidence_citation_unresolved"):
            CHECK["validate_citations"](matrix, ROOT)

    def test_helper_event_scope_and_citations_are_checked(self):
        for field, value, error in (
            ("scope", "All native events are qualified.", "helper_event_scope_mismatch"),
            ("negativeEvidence", "All malformed native events are rejected.", "helper_event_scope_mismatch"),
            ("refs", ["../development/standard-events.md"], "helper_event_citation_mismatch"),
            ("zkirPin", "0" * 40, "execution_evidence_revision_invalid"),
            ("ledgerHeights", [1, 2, 3], "helper_event_receipt_scope_mismatch"),
            ("ledger", False, "evidence_stage_mismatch"),
        ):
            with self.subTest(field=field):
                matrix, _ = inputs()
                matrix["evidenceRegister"][HELPER_EVENT_ID][field] = value
                with self.assertRaisesRegex(ValueError, error):
                    CHECK["validate_citations"](matrix, ROOT)

    def test_changed_helper_event_receipt_is_rejected(self):
        matrix, _ = inputs()
        path = ROOT / "tests/standard-helper-event-localnet-evidence.json"
        changed = path.read_bytes() + b" "
        with patch.object(Path, "read_bytes", autospec=True, return_value=changed) as read_bytes:
            with self.assertRaisesRegex(ValueError, "helper_event_receipt_digest_mismatch"):
                CHECK["validate_citations"](matrix, ROOT)
            read_bytes.assert_called_once_with(path)

    def test_helper_event_evidence_is_limited_to_unverified_event_obligation(self):
        matrix, _ = inputs()
        uses = CHECK["validate_citations"](matrix, ROOT)
        self.assertEqual(uses[HELPER_EVENT_ID], ["ZKIR-LEDGER-EVENTS"])

        for row_id in ("ZKIR-OP-COPY", "ZKIR-TYPE-NATIVE"):
            with self.subTest(row_id=row_id):
                matrix, _ = inputs()
                row = next(entry for entry in matrix["entries"] if entry["id"] == row_id)
                row["evidence"]["ids"].append(HELPER_EVENT_ID)
                for stage in CHECK["STAGES"]:
                    row["evidence"][stage + "WorkloadObserved"] = True
                with self.assertRaisesRegex(ValueError, f"helper_event_source_entity_link: {row_id}"):
                    CHECK["validate_citations"](matrix, ROOT)

        for obligation_id, field, value, error in (
            ("ZKIR-LEDGER-EVENTS", "status", "verified", "helper_event_ledger_qualification_promoted"),
            ("ZKIR-LEDGER-EVENTS", "evidenceIds", [], "helper_event_ledger_link_mismatch"),
            ("ZKIR-LEDGER-ASSETS", "evidenceIds", [HELPER_EVENT_ID], "helper_event_unexpected_ledger_link"),
        ):
            with self.subTest(obligation_id=obligation_id, field=field):
                matrix, _ = inputs()
                row = next(entry for entry in matrix["nativeLedgerObligations"] if entry["id"] == obligation_id)
                row[field] = value
                with self.assertRaisesRegex(ValueError, error):
                    CHECK["validate_citations"](matrix, ROOT)

    def test_copy_rejection_checks_the_loaded_ir(self):
        matrix, profile = inputs()
        source = ROOT / "runtime/tests/native_copy.rs"
        altered = source.read_text().replace("execute(true, \"8\").preimage.check(ir.as_ir())",
                                             "execute(true, \"8\").preimage.check(other.as_ir())")
        read = Path.read_text
        with patch.object(Path, "read_text", lambda path: altered if path.resolve() == source else read(path)):
            with self.assertRaisesRegex(ValueError, "copy_checker_test_scope_mismatch"):
                CHECK["validate_copy_evidence"](matrix, ROOT, profile)

    def test_copy_observation_count_and_scope_are_checked(self):
        matrix, profile = inputs()
        matrix["evidenceRegister"]["E-NOCTIUM321-COPY"]["checkerObservation"]["copyOpcodeCount"] = 35
        with self.assertRaisesRegex(ValueError, "copy_checker_observation_count_mismatch"):
            CHECK["validate_copy_evidence"](matrix, ROOT, profile)

        matrix, _ = inputs()
        matrix["evidenceRegister"]["E-NOCTIUM321-COPY"]["ledger"] = True
        with self.assertRaisesRegex(ValueError, "evidence_stage_mismatch: E-NOCTIUM321-COPY.ledger"):
            CHECK["validate_citations"](matrix, ROOT)

    def test_changed_fixture_bytes_and_case_inventory_are_rejected(self):
        matrix, _ = inputs()
        CHECK["validate_fixtures"](matrix)
        read = Path.read_bytes
        for key, error in (("RAW_BOOL", "boolean_zkir"), ("RAW_JUBJUB", "jubjub_zkir"),
                           ("RAW_CASES", "boolean_cases")):
            path = (ROOT / "docs/compatibility" / CHECK[key]).resolve()
            with self.subTest(key=key), patch.object(Path, "read_bytes", autospec=True,
                    side_effect=lambda p: read(p) + (b" " if p == path else b"")):
                self.assertRaisesRegex(ValueError, error + "_digest_mismatch", CHECK["validate_fixtures"], matrix)
        cases = json.loads(read(path))
        with patch.dict(CHECK["validate_fixtures"].__globals__, strict_json=lambda *_: cases[:-1]):
            self.assertRaisesRegex(ValueError, "boolean_case_count_mismatch", CHECK["validate_fixtures"], matrix)

    def test_raw_fixture_scope_and_opcodes_are_checked(self):
        matrix, _ = inputs()
        for name in ("E-RAW4-BOOL", "E-RAW4-JUBJUB"):
            record = matrix["evidenceRegister"][name]
            for key in ("proof", "keygen", "checker", "ledger"):
                with self.subTest(name=name, key=key), patch.dict(record, {key: not record[key]}):
                    self.assertRaisesRegex(ValueError, "fixture_scope_mismatch|fixture_execution_evidence_missing",
                                           CHECK["validate_fixtures"], matrix)
            with patch.dict(record, opcodes=record["opcodes"][:-1]):
                self.assertRaisesRegex(ValueError, "fixture_opcode_coverage_mismatch", CHECK["validate_fixtures"], matrix)

    def test_full_qualification_promotion_is_rejected(self):
        matrix, _ = inputs()
        copy = next(row for row in matrix["entries"] if row["id"] == "ZKIR-OP-COPY")
        copy["evidence"]["completeOverloadQualification"] = True
        with self.assertRaisesRegex(ValueError, "unsupported_complete_qualification: ZKIR-OP-COPY"):
            CHECK["validate_citations"](matrix, ROOT)

    def test_profile_mismatch_is_rejected(self):
        matrix, profile = inputs()
        CHECK["validate_profile"](profile, matrix)
        for changed in ({"name": "other"}, {"ledger": "0.0.0"}, {"zkir": "0.0.0"},
                        {"nativeSource": {**profile["nativeSource"], "revision": "0" * 40}}):
            with self.subTest(changed=changed):
                with self.assertRaisesRegex(ValueError, "target_profile_identity_mismatch"):
                    CHECK["validate_profile"]({**profile, **changed}, matrix)


if __name__ == "__main__":
    unittest.main()
