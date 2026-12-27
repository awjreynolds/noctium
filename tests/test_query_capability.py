"""Exercise the offline capability query through its CLI."""

from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/query-capability.py"
COMPACT = Path("docs/compatibility/compact-feature-matrix.json")
ZKIR = Path("docs/compatibility/zkir-feature-matrix.json")
COMPOSITIONS = Path("docs/compatibility/zkir-compositions.json")


class CapabilityQueryTests(unittest.TestCase):
    def run_query(self, *args, script=SCRIPT):
        return subprocess.run(
            [sys.executable, str(script), *args],
            cwd=ROOT / "tests",
            capture_output=True,
            text=True,
            check=False,
        )

    def result(self, *args, brief=True):
        result = self.run_query(*args)
        self.assertEqual(result.returncode, 0, result.stderr)
        if brief:
            self.assertLess(len(result.stdout.encode("utf-8")), 1024)
        return json.loads(result.stdout)

    def test_pending_matrix_never_implies_current_qualification(self):
        inventory = json.loads((ROOT / "docs/compatibility/pending-evidence.json").read_bytes())
        pending = {entry["record"]: entry["step"] for entry in inventory["pending"]}
        for register, matrix, name in (("compact", COMPACT, "C-ADT-LIST-HEAD"), ("zkir", ZKIR, "ZKIR-OP-MUL"),
                                       ("composition", COMPOSITIONS, "effect.writeCell")):
            result = self.result(register, name, "--full", brief=False)
            self.assertEqual(result.get("pending", False), str(matrix) in pending)
            if str(matrix) in pending:
                self.assertEqual(result["qualification"], "needs evidence")
                self.assertEqual(result["renewal"], pending[str(matrix)])

    def test_compact_summary_and_exact_full_row(self):
        matrix = json.loads((ROOT / COMPACT).read_text())
        case_id = "C-ADT-LIST-HEAD"
        row = next(row for row in matrix["features"] if row["id"] == case_id)
        summary = self.result("compact", case_id)
        self.assertEqual(summary["sourcePath"], str(COMPACT))
        brief = summary["row"]
        for key in ("id", "noctiumStatus", "equivalence", "compared", "requiredEvidence"):
            self.assertEqual(brief[key], row[key])
        self.assertEqual(brief["observedEvidenceCount"], len(row["observedEvidence"]))
        self.assertLess(len(brief["observedEvidence"]), brief["observedEvidenceCount"])
        self.assertEqual(brief["conformanceCaseIds"], [case["id"] for case in row["conformanceCases"]])
        self.assertEqual(brief["conformanceCaseCount"], len(row["conformanceCases"]))
        self.assertEqual(self.result("compact", case_id, "--full", brief=False)["row"], row)

    def test_a_row_without_a_call_on_the_current_target_needs_evidence(self):
        cited = self.result("compact", "C-ADT-KERNEL-SELF")["row"]
        self.assertEqual(cited["compared"]["ledgerCall"], "cited-program")
        self.assertEqual(cited["compared"]["ledgerTargets"], [])
        self.assertEqual(cited["ledger"], "needs evidence")
        feature = self.result("compact", "C-ADT-MAP-INSERTCOIN")["row"]
        self.assertEqual(feature["compared"]["ledgerCall"], "feature")
        self.assertTrue(feature["compared"]["ledgerTargets"])
        self.assertNotIn("ledger", feature)
        self.assertEqual(self.result("compact", "C-SDK-INTEGRATION")["row"]["ledger"],
                         "needs evidence")
        self.assertNotIn("ledger", self.result("compact", "C-LANG-BOOL")["row"])

    def test_canonical_summaries_are_small_and_deterministic(self):
        for register, case_id in (("compact", "C-ADT-COUNTER-INCREMENT"), ("zkir", "ZKIR-OP-ADD")):
            with self.subTest(case_id=case_id):
                first = self.run_query(register, case_id)
                second = self.run_query(register, case_id)
                self.assertEqual(first.returncode, 0, first.stderr)
                self.assertEqual(second.returncode, 0, second.stderr)
                self.assertEqual(first.stdout, second.stdout)
                self.assertLess(len(first.stdout.encode("utf-8")), 1024)

    def test_zkir_encode_has_separate_historical_and_snapshot_evidence(self):
        matrix = json.loads((ROOT / ZKIR).read_text())
        case_id = "ZKIR-OP-ENCODE"
        row = next(row for row in matrix["entries"] if row["id"] == case_id)
        summary = self.result("zkir", case_id)
        full = self.result("zkir", case_id, "--full", brief=False)
        self.assertEqual(full["row"], row)
        for result in (summary, full):
            self.assertEqual(result["sourcePath"], str(ZKIR))
            self.assertEqual(result["rowCheckedOn"], matrix["checkedOn"])
            self.assertEqual(result["row"]["safeLeanSourceSupport"]["status"],
                             "not-exposed-by-current-lean-lowerer")
            snapshot = result["currentSourceSnapshot"]
            self.assertEqual(snapshot["checkedOn"], matrix["currentSourceSnapshot"]["checkedOn"])
            self.assertEqual(snapshot["sourceCommit"], matrix["currentSourceSnapshot"]["sourceCommit"])
            self.assertTrue(snapshot["registeredOpcode"])
            self.assertFalse(snapshot["notExposedOpcode"])
        self.assertEqual(summary["row"]["backendStatus"], row["backend"]["status"])
        self.assertEqual(summary["row"]["requirements"], row["requirements"])
        self.assertEqual(summary["row"]["caseIds"], [case["id"] for case in row["expectedCases"]])
        self.assertFalse(summary["row"]["evidence"]["completeOverloadQualification"])

    def test_zkir_summary_counts_each_overload_status(self):
        overloads = self.result("zkir", "ZKIR-OP-MUL", "--full", brief=False)["row"]["overloads"]
        counts = self.result("zkir", "ZKIR-OP-MUL")["row"]["overloads"]
        self.assertEqual(counts, Counter(row["status"] for row in overloads))
        self.assertEqual(sum(counts.values()), len(overloads))

    def test_zkir_rows_that_check_other_proofs_are_not_offered(self):
        for entity in ("OP-PREPARE-VERIFICATION", "OP-INNER-PROOF", "OP-ACCUMULATE",
                       "OP-VERIFY-ACCUMULATOR", "TYPE-ACCUMULATOR"):
            with self.subTest(entity=entity):
                result = self.result("zkir", f"ZKIR-{entity}", brief=False)
                self.assertEqual(result["row"]["overloads"], {"later": 1})
                self.assertEqual(result["row"]["safeLeanSourceSupport"]["status"], "later")
                self.assertFalse(result["currentSourceSnapshot"].get("registeredOpcode", False))

    def test_zkir_workload_membership_preserves_qualification(self):
        row = self.result("zkir", "ZKIR-OP-COPY")["row"]
        stored = self.result("zkir", "ZKIR-OP-COPY", "--full", brief=False)["row"]["evidence"]
        observed = [stage for stage in ("keygen", "checker", "proof", "ledger")
                    if stored[f"{stage}WorkloadObserved"]]
        self.assertEqual(row["evidence"]["ids"], ["E-NOCTIUM321-COPY"])
        self.assertEqual(row["evidence"]["workloadsObserved"], observed)
        self.assertFalse(row["evidence"]["completeOverloadQualification"])
        self.assertFalse(row["safeLeanSourceSupport"]["fullyVerified"])

    def test_zkir_deprecated_opcode_keeps_replacement(self):
        result = self.result("zkir", "ZKIR-OP-INTO-BYTES32")
        self.assertEqual(result["row"]["lifecycle"], {"status": "deprecated", "replacement": "ToBytes"})
        self.assertFalse(result["currentSourceSnapshot"]["registeredOpcode"])
        self.assertTrue(result["currentSourceSnapshot"]["notExposedOpcode"])

    def test_zkir_value_type_snapshot_distinguishes_explicit_and_restricted(self):
        for symbol, explicit in (("NATIVE", True), ("BYTE", False), ("BYTES", False)):
            with self.subTest(symbol=symbol):
                result = self.result("zkir", f"ZKIR-TYPE-{symbol}")
                snapshot = result["currentSourceSnapshot"]
                self.assertEqual(snapshot["explicitNativeValueType"], explicit)
                self.assertEqual(snapshot["restrictedInternalValueType"], not explicit)

    def test_composition_summary_and_full_row(self):
        matrix = json.loads((ROOT / COMPOSITIONS).read_text())
        row = next(row for row in matrix["rows"] if row["id"] == "effect.writeCell")
        summary = self.result("composition", "effect.writeCell")
        self.assertEqual(summary["sourcePath"], str(COMPOSITIONS))
        self.assertEqual(summary["launchAdmitted"], "undecided")
        self.assertIn("reverse proved, forward proved", summary["row"]["admitted"])
        self.assertIn("reverse unproved, forward unproved", summary["row"]["admitted"])
        self.assertGreater(summary["row"]["refused"], 0)
        self.assertEqual([family["issue"] for family in summary["openProofs"]], [97])
        self.assertIn("The open rows have a key or value", summary["openProofs"][0]["reason"])
        self.assertEqual(self.result("composition", "state.declaration")["openProofs"], [])
        full = self.result("composition", "effect.writeCell", "--full", brief=False)
        self.assertEqual(full["row"], row)
        self.assertEqual(
            {claim["id"] for claim in full["claims"]},
            {name for outcome in row["outcomes"] for name in outcome.get("claims", [])},
        )
        self.assertEqual(
            {item["message"] for item in full["diagnostics"]},
            {outcome["diagnostic"] for outcome in row["outcomes"] if "diagnostic" in outcome},
        )

    def test_missing_id_rejects_a_prefix(self):
        result = self.run_query("compact", "C-ADT-COUNTER-INCREMEN")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("ID not found", result.stderr)
        self.assertIn("C-ADT-COUNTER-INCREMEN", result.stderr)
        self.assertEqual(result.stdout, "")

    def test_duplicate_id_is_rejected_from_an_isolated_register(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            script = root / "scripts" / SCRIPT.name
            script.parent.mkdir()
            shutil.copyfile(SCRIPT, script)
            matrix = root / COMPACT
            matrix.parent.mkdir(parents=True)
            row = {"id": "C-DUPLICATE"}
            matrix.write_text(json.dumps({"features": [row, row]}))
            result = self.run_query("compact", "C-DUPLICATE", script=script)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("duplicate ID", result.stderr)
        self.assertIn("C-DUPLICATE", result.stderr)
        self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
