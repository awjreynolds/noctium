"""CLI mutation checks for the Compact capability register."""

from copy import deepcopy
from contextlib import redirect_stdout
from io import StringIO
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parents[1]
MATRIX = ROOT / "docs/compatibility/compact-feature-matrix.json"
CHECKER = ROOT / "scripts/check-compact-capability-register.py"
LIST = json.loads((ROOT / "tests/compact/comparisons.json").read_text())
IDLE = LIST["notRun"][0]["programs"][0]
BLOCK = {"transactionId": "cd" * 32, "blockHash": "ab" * 32, "height": 12}


def load_register():
    spec = importlib.util.spec_from_file_location("register", CHECKER)
    register = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(register)
    return register


class CompactCapabilityRegisterTests(unittest.TestCase):
    FEATURE = "C-ADT-MAP-INSERTCOIN"

    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(MATRIX.read_text())

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.matrix_path = Path(self.temp.name) / "matrix.json"

    def write_matrix(self, matrix):
        self.matrix_path.write_text(json.dumps(matrix, sort_keys=True))

    def run_checker(self, matrix_path=None):
        command = [sys.executable, str(CHECKER)]
        if matrix_path is not None:
            command.extend(["--matrix", str(matrix_path)])
        return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, check=False)

    def test_padding_difference_precludes_equivalence(self):
        for name in ("C-STDLIB-SERIALIZE", "C-STDLIB-DESERIALIZE"):
            for fault in ("equivalence", "notes", "result"):
                with self.subTest(name=name, fault=fault):
                    matrix = deepcopy(self.original)
                    feature = next(row for row in matrix["features"] if row["id"] == name)
                    if fault == "result":
                        case = next(row for row in feature["conformanceCases"] if "PADDED" in row["id"])
                        case["result"] = "Both paths accept nonzero padding."
                    else:
                        feature[fault] = "verified" if fault == "equivalence" else "Both paths accept nonzero padding."
                    self.write_matrix(matrix)
                    result = self.run_checker(self.matrix_path)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("nonzero padding", result.stdout + result.stderr)

    def test_contract_features_keep_their_source_cases(self):
        rows = {row["id"]: row for row in self.original["features"]}
        cases = {
            "LANG-ORDER": "UIntOrder",
            "LANG-ASSERT-MESSAGE": "UIntOrder",
            "LANG-CONTRACT-CIRCUIT": "SourceFunctions",
            "LANG-LEDGER-LOCAL": "LedgerLocals",
            "LANG-LEDGER-LOOP": "LedgerLoops",
            "STATE-ENUM": "EnumState",
            "STATE-AGGREGATE": "AggregateState",
            "STATE-DEFAULT": "ImplicitDefaults",
            "STATE-CONSTRUCTOR-LOOP": "ConstructorLoops",
            "STATE-CONSTRUCTOR-MERKLE": "ConstructorMerkle",
            "CONTRACT-CALL-EXPRESSION": "ContractCaller",
            "ADT-COUNTER-RAISETO": "CounterRaise",
            "ADT-COUNTER-LOWERTO": "CounterLower",
        }
        evidence = {"C-" + key: f"tests/{name}.lean" for key, name in cases.items()}
        methods = ("insert insertWithoutAdvancing lookup member remove size isEmpty read increment "
                   "decrement raiseTo lowerTo lessThan resetToDefault")
        for method in methods.split():
            evidence["C-ADT-NUMBEREDSET-" + method.upper()] = "tests/NumberedMembers.lean"
        evidence["C-ADT-NUMBEREDSET-ITERATOR"] = "runtime/src/collection_ffi.rs"
        evidence["C-TOOL-SOURCE-MAP"] = "runtime/tests/control.rs"
        for key, fixture in evidence.items():
            with self.subTest(key=key):
                row = rows[key]
                self.assertIn(row["noctiumStatus"], {"subset", "same-results", "equivalent"})
                self.assertIn(fixture, row["observedEvidence"])
                self.assertNotEqual(row["compared"]["noctium"], "none")

    def test_default_matrix_passes(self):
        result = self.run_checker()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_program_calls_are_lowered_and_named_only_for_cited_programs(self):
        register = load_register()
        features = self.original["features"]
        cited = [feature for feature in features
                 if feature["compared"].get("ledgerCall") == "cited-program"]
        self.assertEqual(len(cited), 82)
        for feature in cited:
            compared = feature["compared"]
            files = register.evidence_files(feature, set(self.original["evidenceKinds"]))
            proof_test = register.names_proof_test(compared, files, feature["id"])
            self.assertTrue(register.current_cited_program_call(files), feature["id"])
            self.assertNotEqual(compared["noctium"], "ledger", feature["id"])
            self.assertEqual(compared["ledgerTargets"], [], feature["id"])
            self.assertNotIn("LEDGER", feature["observedEvidence"], feature["id"])
            self.assertEqual(
                compared["noctium"],
                register.strongest_noctium_level(files, False, proof_test),
                feature["id"])

    def test_retired_comparison_studies_leave_the_artifact_ledger_row(self):
        feature = next(row for row in self.original["features"]
                       if row["id"] == "C-ARTIFACT-LEDGER")
        retired = {"docs/development/oz-total-supply-comparison.json",
                   "docs/development/oz-sweep-comparison.json",
                   "docs/development/oz-transfer-comparison.json"}
        self.assertTrue(retired.isdisjoint(feature["observedEvidence"]))
        self.assertFalse(any(text in feature["notes"] for text in
                             ("confidential-token transfer replay", "state preservation on overspend")))

    def test_changed_compact_version_pin_is_rejected(self):
        matrix = deepcopy(self.original)
        matrix["baseline"]["featureToolchain"] = "0.36.1"
        self.write_matrix(matrix)

        result = self.run_checker(self.matrix_path)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("baseline pin mismatch: featureToolchain", result.stdout + result.stderr)

    def test_duplicate_case_id_is_rejected(self):
        matrix = deepcopy(self.original)
        case_id = matrix["features"][0]["id"]
        matrix["features"].append(deepcopy(matrix["features"][0]))
        self.write_matrix(matrix)

        result = self.run_checker(self.matrix_path)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(f"duplicate case ID: {case_id}", result.stdout + result.stderr)

    def test_missing_observed_evidence_file_is_rejected(self):
        matrix = deepcopy(self.original)
        case = next(row for row in matrix["features"] if row["observedEvidence"])
        reference = "tests/compact/__missing_compact_capability_register_evidence__.compact"
        self.assertFalse((ROOT / reference).exists())
        case["observedEvidence"][0] = reference
        self.write_matrix(matrix)

        result = self.run_checker(self.matrix_path)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(f"missing evidence file for {case['id']}: {reference}",
                      result.stdout + result.stderr)


    def list_head_case(self, matrix, case_id):
        row = next(row for row in matrix["features"] if row["id"] == "C-ADT-LIST-HEAD")
        return next(case for case in row["conformanceCases"] if case["id"] == case_id)

    def test_missing_required_case_evidence_is_rejected(self):
        matrix = deepcopy(self.original)
        case = self.list_head_case(matrix, "LIST-HEAD-UINT8-EMPTY")
        del case["evidenceByKind"]["ZK"]
        self.write_matrix(matrix)

        result = self.run_checker(self.matrix_path)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(
            f"missing case evidence for {case['id']}: ZK",
            result.stdout + result.stderr,
        )

    def test_upstream_compiler_assertion_cannot_be_promoted(self):
        matrix = deepcopy(self.original)
        case = self.list_head_case(matrix, "LIST-HEAD-SECP256K1-SCALAR")
        case["status"] = "executed-pinned-compact-and-noctium"
        self.write_matrix(matrix)

        result = self.run_checker(self.matrix_path)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(
            f"case status contradicts oracle outcome for {case['id']}",
            result.stdout + result.stderr,
        )


    def test_open_oracle_case_blocks_promoting_its_feature_row(self):
        matrix = deepcopy(self.original)
        row = next(row for row in matrix["features"] if row["id"] == "C-ADT-LIST-HEAD")
        row["noctiumStatus"] = "equivalent"
        row["equivalence"] = "verified"
        self.write_matrix(matrix)

        result = self.run_checker(self.matrix_path)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(
            "upstream-open case under verified row: LIST-HEAD-SECP256K1-SCALAR",
            result.stdout + result.stderr,
        )

    def refuse(self, case_id, message, **changes):
        matrix = deepcopy(self.original)
        row = next(row for row in matrix["features"] if row["id"] == case_id)
        for key, value in changes.items():
            row[key] = value(row[key]) if callable(value) else value
        self.write_matrix(matrix)
        result = self.run_checker(self.matrix_path)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(message, result.stderr)

    def test_old_targets_fail_for_distinct_reasons_on_features_and_cited_programs(self):
        register = load_register()
        kinds = set(self.original["evidenceKinds"])
        for name, reason in ((self.FEATURE, "ledger target without a finalized record"),
                             ("C-ADT-KERNEL-SELF", "ledger targets invalid")):
            with self.subTest(row=name):
                row = deepcopy(next(row for row in self.original["features"] if row["id"] == name))
                register.validate_comparison(row, kinds)
                row["compared"]["ledgerTargets"] = ["midnight-ledger-9-zkir-3.2.1"]
                with self.assertRaisesRegex(ValueError, f"{reason} for {name}"):
                    register.validate_comparison(row, kinds)

    def test_a_ledger_9_record_is_no_ledger_evidence(self):
        old = "midnight-ledger-9-zkir-3.2.1"
        self.refuse(self.FEATURE, f"ledger target without a finalized record for {self.FEATURE}",
                    compared=lambda now: {**now, "ledgerTargets": [old]})
        self.refuse("C-SDK-INTEGRATION",
                    "Noctium level stronger than the evidence for C-SDK-INTEGRATION: ledger",
                    compared=lambda now: {**now, "noctium": "ledger", "ledgerTargets": [old]})
        self.refuse("C-SDK-INTEGRATION", "LEDGER evidence without a finalized record",
                    observedEvidence=lambda now: ["LEDGER", *now])
        message = "word stronger than the evidence for C-SDK-INTEGRATION"
        self.refuse("C-SDK-INTEGRATION", message, equivalence="verified")
        self.refuse("C-SDK-INTEGRATION", message, noctiumStatus="equivalent")

    def test_a_level_needs_its_kind_of_evidence(self):
        self.refuse("C-LANG-BOOL", "Noctium level stronger than the evidence for C-LANG-BOOL: "
                    "ledger, evidence shows proof",
                    compared=lambda old: {**old, "noctium": "ledger"})
        self.refuse("C-LANG-BOOL", "Noctium level stronger than the evidence for C-LANG-BOOL: "
                    "proof, evidence shows checker",
                    compared=lambda old: {key: value for key, value in old.items()
                                          if key != "proofTest"})
        self.refuse("C-LANG-BOOL", "Compact level stronger than the evidence for C-LANG-BOOL: "
                    "generated-javascript, evidence shows compiler",
                    observedEvidence=["tests/compact/BooleanNegation.compact",
                                      "runtime/tests/boolean_parity.rs"])
        self.refuse("C-LANG-BOOL", "invalid Compact level for C-LANG-BOOL: proof",
                    compared=lambda old: {**old, "compact": "proof"})

    def test_a_proof_level_needs_a_named_test_that_makes_a_proof(self):
        proof = {"noctium": "proof", "proofTest": "runtime/src/lib.rs::composed_effects"}
        self.refuse("C-LANG-BYTES", "Noctium level stronger than the evidence for C-LANG-BYTES: "
                    "proof, evidence shows checker",
                    observedEvidence=lambda old: [*old, "runtime/src/lib.rs"],
                    compared=lambda old: {**old, "noctium": "proof"})
        self.refuse("C-LANG-BYTES", "proof test outside the evidence of C-LANG-BYTES: "
                    "runtime/src/lib.rs", compared=lambda old: {**old, **proof})
        self.refuse("C-LANG-BYTES", "proof test of C-LANG-BYTES is missing or makes no proof: "
                    "runtime/src/lib.rs::composed_effects",
                    observedEvidence=lambda old: [*old, "runtime/src/lib.rs"],
                    compared=lambda old: {**old, **proof})
        self.refuse("C-LANG-BYTES", "proof test invalid for C-LANG-BYTES: runtime/src/lib.rs",
                    compared=lambda old: {**old, "proofTest": "runtime/src/lib.rs"})

    def test_each_row_names_a_proof_test_that_exists(self):
        register = load_register()
        kinds = set(self.original["evidenceKinds"])
        rows = [row for row in self.original["features"] if "proofTest" in row["compared"]]
        self.assertTrue(rows)
        for row in rows:
            with self.subTest(row=row["id"]):
                files = register.evidence_files(row, kinds)
                self.assertTrue(register.names_proof_test(row["compared"], files, row["id"]))

    def test_each_ledger_row_cites_a_record_that_covers_it(self):
        register = load_register()
        kinds = set(self.original["evidenceKinds"])
        rows = [row for row in self.original["features"] if row["compared"]["noctium"] == "ledger"]
        self.assertTrue(rows)
        for row in rows:
            with self.subTest(row=row["id"]):
                files = register.evidence_files(row, kinds)
                shown = register.current_ledger_call(files, row["id"])
                self.assertTrue(shown)

    def test_a_row_must_say_how_its_compact_side_ran(self):
        self.refuse("C-LANG-BOOL", "Compact run missing or invalid for C-LANG-BOOL", compactRun={})
        self.refuse("C-LANG-BOOL", "Compact run missing or invalid for C-LANG-BOOL",
                    compactRun={"result": "passed"})
        self.refuse("C-LANG-BOOL", "Compact run contradicts the evidence for C-LANG-BOOL: none",
                    compactRun={"result": "none"})
        self.refuse("C-ADT-COUNTER-RAISETO",
                    "Compact run contradicts the evidence for C-ADT-COUNTER-RAISETO: same",
                    compactRun={"result": "same"})

    def test_a_changed_or_removed_compact_side_needs_a_note(self):
        for result in ("partly", "changed", "removed", "not-run"):
            with self.subTest(result=result):
                message = f"Compact run without a note for C-LANG-BOOL: {result}"
                self.refuse("C-LANG-BOOL", message, compactRun={"result": result})
                self.refuse("C-LANG-BOOL", message, compactRun={"result": result, "note": " "})

    def test_a_verdict_needs_programs_that_passed(self):
        idle = [f"tests/compact/{IDLE}", "runtime/tests/boolean_parity.rs"]
        note = f"Not passed: {IDLE}."
        compiled = {"compact": "compiler", "noctium": "checker", "ledgerTargets": []}
        self.refuse("C-LANG-BOOL", "Compact run of C-LANG-BOOL says same, but these did not pass: "
                    f"{IDLE} (no recorded run)",
                    observedEvidence=lambda now: [*now, idle[0]],
                    compactRun={"result": "same", "note": note})
        for result in ("partly", "changed", "removed"):
            with self.subTest(result=result):
                self.refuse("C-LANG-BOOL", f"no Compact program of C-LANG-BOOL passed: {result}",
                            observedEvidence=idle, compared=compiled,
                            compactRun={"result": result, "note": note})
        self.refuse("C-LANG-BOOL", "Compact run of C-LANG-BOOL says not-run, but a program passed",
                    compactRun={"result": "not-run", "note": note})
        self.refuse("C-LANG-BOOL", "Compact level stronger than the evidence for C-LANG-BOOL: "
                    "generated-javascript, evidence shows compiler", observedEvidence=idle)

    def test_a_note_names_each_program_that_did_not_pass(self):
        self.refuse("C-LANG-BOOL", "Compact program of C-LANG-BOOL did not pass and the note does "
                    f"not name it: {IDLE}",
                    observedEvidence=lambda now: [*now, f"tests/compact/{IDLE}"],
                    compactRun={"result": "partly", "note": "Another program did not pass."})

    def test_partly_needs_a_program_that_did_not_pass(self):
        self.refuse("C-LANG-BOOL",
                    "Compact run of C-LANG-BOOL says partly, but every cited program passed",
                    compactRun={"result": "partly", "note": "Some programs did not pass."})

    def test_a_note_lists_no_program_that_passed(self):
        for listed in ("a.mjs", f"{IDLE}, a.mjs"):
            with self.subTest(listed=listed):
                self.refuse("C-LANG-BOOL", "outdated note of C-LANG-BOOL: it lists programs as not "
                            "passed that the record does not show as failed: a.mjs",
                            observedEvidence=lambda now: [*now, f"tests/compact/{IDLE}"]
                            if IDLE in listed else now,
                            compactRun={"result": "changed",
                                        "note": f"Another result. Not passed: {listed}."})

    def test_a_source_alone_is_no_run(self):
        self.refuse("C-LANG-BOOL", "no Compact program of C-LANG-BOOL passed: changed",
                    observedEvidence=["tests/compact/BooleanNegation.compact",
                                      "runtime/tests/boolean_parity.rs"],
                    compared=lambda now: {**now, "compact": "compiler"},
                    compactRun={"result": "changed", "note": "Another result."})

    def test_an_open_row_names_only_compact_programs(self):
        for status in ("missing", "later", "not-offered"):
            with self.subTest(status=status):
                self.refuse("C-LANG-BOOL", f"open row with evidence for C-LANG-BOOL: {status}",
                            noctiumStatus=status)
        self.refuse("C-TOOL-FORMAT", "open row with evidence for C-TOOL-FORMAT: missing",
                    observedEvidence=lambda old: [*old, "tests/NumberLiterals.lean"])

    def test_a_row_cannot_stay_uncompared(self):
        self.refuse("C-LANG-BOOL", "invalid status for C-LANG-BOOL: not-looked-at",
                    noctiumStatus="not-looked-at")

    def test_a_compact_program_is_no_noctium_evidence(self):
        self.refuse("C-TOOL-FORMAT", "Noctium level stronger than the evidence for C-TOOL-FORMAT: "
                    "source, evidence shows none",
                    compared=lambda old: {**old, "noctium": "source"})

    def test_a_ledger_target_must_stand_in_a_finalized_record(self):
        target = "midnight-ledger-10-zkir-4.0.0-rc.2"
        self.refuse("C-SDK-INTEGRATION", "ledger targets invalid for C-SDK-INTEGRATION",
                    compared=lambda old: {**old, "ledgerTargets": [target]})


class StrongWords(unittest.TestCase):
    TARGET = "midnight-ledger-10-zkir-4.0.0-rc.2"

    def setUp(self):
        self.register = load_register()
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        patch = mock.patch.object(self.register, "ROOT", self.root)
        patch.start()
        self.addCleanup(patch.stop)
        self.write("tests/compact/a.mjs", "compare()")
        self.write("tests/compact/A.compact", "circuit")
        self.record_run()
        self.write("runtime/tests/a.rs", "#[test]\nfn a() { circuit.prove(key); }")
        self.write("tests/A.lean", "entry a")
        self.write_record()
        self.row = {
            "id": "C-A", "noctiumStatus": "equivalent", "equivalence": "verified",
            "observedEvidence": ["tests/compact/a.mjs", "runtime/tests/a.rs", "tests/A.lean",
                                 "record.json"],
            "compared": {"compact": "generated-javascript", "noctium": "ledger",
                         "proofTest": "runtime/tests/a.rs::a", "ledgerTargets": [self.TARGET], "ledgerCall": "feature"},
        }

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def write_record(self, **changes):
        """Write the record of a finalized call of a program that the row cites."""
        record = {"target": self.TARGET, "source": ["tests/A.lean"], "rows": {"C-A": ["keep"]},
                  "artifacts": {"keep": {"entrypoint": "A.keep"}},
                  "transactions": [{"event": "ContractDeploy", **BLOCK},
                                   {"event": "ContractCall", "entryPoints": ["keep"], "outcome": "TxApplied", **BLOCK}]}
        if "calls" in changes:
            del record["transactions"], record["artifacts"]
        self.write("record.json", json.dumps({**record, **changes}))

    def refuse_records(self, *changes):
        """Accept the good record first, then refuse each changed one."""
        for changed in changes:
            with self.subTest(changed=changed):
                self.write_record()
                self.register.validate_comparison(self.row, set())
                self.write_record(**changed)
                self.refused("Noctium level stronger than the evidence for C-A: "
                             "ledger, evidence shows proof")

    def record_run(self, **changes):
        digest = self.register.digest
        compact = self.register.COMPACT
        run = {"sha256": digest(self.root / "tests/compact/a.mjs"),
               "inputs": {"tests/compact/A.compact": digest(self.root / "tests/compact/A.compact")},
               "compactc": f"{compact['version']} ({compact['commit'][:9]} 2026-12-18)",
               "result": "passed"}
        self.write("docs/compatibility/compact-runs.json",
                   json.dumps({"schemaVersion": 1, "programs": {"a.mjs": {**run, **changes}}}))
        self.register.recorded_runs.cache_clear()

    def refused(self, message):
        with self.assertRaisesRegex(ValueError, message):
            self.register.validate_comparison(self.row, set())

    def test_the_target_profile_must_name_the_published_target(self):
        profile = json.loads(self.register.TARGET_PROFILE.read_bytes())
        baseline = {"baseline": self.register.COMPACT_BASELINE}
        self.register.validate_baseline(baseline)
        old = self.register.TARGETS["Target"]("9.1.0.1", "3.2.1", "7a51b3385bbf4bce3604df87a7c70867c9ab43c0")
        for changed in ({"name": old.name}, {"ledger": old.ledger}, {"zkir": old.zkir},
                        {"nativeSource": {**profile["nativeSource"], "revision": old.zkir_commit}},
                        {"nativeSource": None}):
            self.write("profile.json", json.dumps({**profile, **changed}))
            with (self.subTest(changed=changed),
                  mock.patch.object(self.register, "TARGET_PROFILE", self.root / "profile.json"),
                  self.assertRaisesRegex(ValueError, "target profile identity mismatch")):
                self.register.validate_baseline(baseline)

    def test_a_row_lists_only_the_current_target(self):
        old = "midnight-ledger-9-zkir-3.2.1"
        self.write("old.json", json.dumps({"target": old, "source": "tests/A.lean", "call": BLOCK}))
        self.row["observedEvidence"].append("old.json")
        self.row["compared"]["ledgerTargets"].append(old)
        self.refused(f"ledger target without a finalized record for C-A: {old}")

    def test_a_proof_test_and_a_current_finalized_record_allow_the_words(self):
        self.register.validate_comparison(self.row, set())

    def test_failed_status_missing_transaction_or_wrong_state_denies_credit(self):
        call = {"operation": "keep", "result": "applied", "state": "as expected", "finality": BLOCK}
        feature = {"rows": {"C-A": ["keep"]}, "calls": [call]}
        missing = {key: value for key, value in BLOCK.items() if key != "transactionId"}
        self.refuse_records(
            {"status": "failed"}, {**feature, "status": "failed"},
            {**feature, "calls": [{**call, "state": "mismatch"}]},
            {**feature, "calls": [{**call, "finality": missing}]},
            {"transactions": [{"event": "ContractCall", "outcome": "TxApplied", **missing}]},
            {"exactPredictedStateAccepted": False})

    def test_only_a_finalized_call_counts(self):
        call = {"event": "ContractCall", "entryPoints": ["keep"], "outcome": "TxApplied", **BLOCK}
        self.refuse_records(
            {"transactions": []},
            {"transactions": [], "acceptedCall": BLOCK},
            {"transactions": [], "calls": [{"result": "refused", "finality": BLOCK}]},
            {"transactions": [], "calls": [{"confirmation": BLOCK}]},
            {"transactions": [], "refusals": [{"call": BLOCK}]},
            {"transactions": [], "report": {"transactions": [call]}},
            {"transactions": [{**call, "event": "ContractDeploy"}]},
            {"transactions": [{**call, "event": "ContractMaintain"}]},
            {"transactions": [{**call, "outcome": "TxFailed"}]},
            {"transactions": [{**call, "outcome": "TxPartialSuccess"}]},
            {"transactions": [{key: call[key] for key in call if key != "outcome"}]},
            {"transactions": [{**call, "blockHash": "unknown"}]},
            {"transactions": [{**call, "height": 0}]},
            {"transactions": [{key: call[key] for key in call if key != "height"}]})

    def test_a_cited_program_call_is_separate_from_a_feature_call(self):
        files = self.register.evidence_files(self.row, set())
        self.assertTrue(self.register.current_cited_program_call(files))
        self.row["noctiumStatus"] = "same-results"
        self.row["equivalence"] = "unverified"
        self.row["compared"].update(noctium="proof", ledgerTargets=[], ledgerCall="cited-program")
        self.register.validate_comparison(self.row, set())
        self.row["compared"].pop("ledgerCall")
        self.refused("ledger call of C-A is None and must be cited-program")

    def test_summary_separates_program_calls_from_feature_calls(self):
        feature = {"id": "C-A", "layer": "language", "noctiumStatus": "subset",
                   "equivalence": "unverified", "requiredEvidence": ["LEDGER"],
                   "compared": {"compact": "none", "noctium": "proof", "ledgerTargets": [],
                                "ledgerCall": "cited-program"},
                   "compactRun": {"result": "none"}}
        output = StringIO()
        with redirect_stdout(output):
            self.register.summarize([feature])
        self.assertIn("Rows with a finalized call for the feature", output.getvalue())
        self.assertIn("Rows with a finalized call of a cited program on", output.getvalue())

    def test_a_cited_program_call_requires_cited_source_and_applied_finality(self):
        files = self.register.evidence_files(self.row, set())
        for changes in (
                {"source": ["tests/Other.lean"]},
                {"target": "midnight-ledger-9-zkir-3.2.1"},
                {"transactions": [{"event": "ContractCall", "outcome": "TxPartialSuccess", **BLOCK}]},
                {"transactions": [{"event": "ContractDeploy", "outcome": "TxApplied", **BLOCK}]},
                {"transactions": [{"event": "ContractCall", "outcome": "TxApplied"}]},
                {"status": "needs evidence"}):
            with self.subTest(changes=changes):
                self.write_record(**changes)
                self.assertFalse(self.register.current_cited_program_call(files))

    def test_a_withdrawn_record_does_not_count(self):
        withdrawn = {"status": "needs evidence"}
        call = {"event": "ContractCall", "entryPoints": ["keep"], "outcome": "TxApplied", **BLOCK}
        self.refuse_records(withdrawn, {"transactions": [{**call, **withdrawn}]},
                            {"result": {"cases": [withdrawn]}})

    def test_a_record_counts_only_for_the_one_target_that_it_names(self):
        self.refuse_records({"target": "midnight-ledger-9-zkir-3.2.1"},
                            {"earlier": "midnight-ledger-9-zkir-3.2.1"},
                            {"target": "ledger 9.2.0, zkir 3.2.1", "needed": self.TARGET},
                            {"target": None, "note": f"No run on {self.TARGET}"})

    def test_a_record_counts_only_for_a_row_whose_programs_it_ran(self):
        self.refuse_records({"source": ["tests/B.lean"]}, {"source": []},
                            {"source": ["tests/A.lean", "tests/B.lean"]},
                            {"source": ["tests/B.lean"], "compared": {"source": ["tests/A.lean"]}})

    def test_a_program_call_without_the_named_feature_never_counts(self):
        self.refuse_records({"rows": None}, {"rows": {}}, {"rows": {"C-A": ["other"]}},
                            {"transactions": [{"event": "ContractCall", "outcome": "TxApplied",
                                               **BLOCK}]})

    def test_the_row_must_say_what_its_ledger_call_shows(self):
        for written in ("program-only", "ledger", None):
            with self.subTest(written=written):
                self.row["compared"]["ledgerCall"] = written
                self.refused(f"ledger call of C-A is {written} and must be feature")
        del self.row["compared"]["ledgerCall"]
        self.refused("ledger call of C-A is None and must be feature")
        self.row.update(noctiumStatus="same-results", equivalence="unverified")
        self.row["compared"].update(noctium="proof", ledgerTargets=[], ledgerCall="program-only")
        self.refused("ledger call of C-A is program-only and must be cited-program")

    def test_a_record_of_the_feature_outweighs_one_of_the_program(self):
        call = {"operation": "keep", "result": "applied", "state": "as expected", "finality": BLOCK}
        self.write_record(rows={})
        self.row["compared"]["ledgerCall"] = "program-only"
        self.write("feature.json", json.dumps({"target": self.TARGET, "calls": [call],
                                               "rows": {"C-A": ["keep"]}}))
        self.row["observedEvidence"].append("feature.json")
        self.refused("ledger call of C-A is program-only and must be feature")
        self.row["compared"]["ledgerCall"] = "feature"
        self.register.validate_comparison(self.row, set())

    def write_register(self, end="\n"):
        """Write one row with a wrong ledger call and one that may not have any."""
        rows = [("C-A", {**self.row["compared"], "ledgerCall": "program-only"}),
                ("C-B", {"compact": "none", "noctium": "proof", "ledgerTargets": [],
                         "ledgerCall": "feature"})]
        text = ",".join(f'{{"id": "{name}", "compared": {json.dumps(compared)}{end}, '
                        f'"observedEvidence": {json.dumps(self.row["observedEvidence"])}}}'
                        for name, compared in rows)
        self.write("matrix.json", f'{{"evidenceKinds": {{}}, "features": [{text}]}}')
        return self.root / "matrix.json"

    def test_update_writes_what_the_records_show_and_nothing_else(self):
        path = self.write_register()
        before = json.loads(path.read_text())
        self.register.write_ledger_calls(path)
        after = json.loads(path.read_text())
        self.assertEqual(after["features"][0]["compared"]["ledgerCall"], "feature")
        self.assertEqual(after["features"][1]["compared"]["ledgerCall"], "cited-program")
        for matrix in (before, after):
            for row in matrix["features"]:
                row["compared"].pop("ledgerCall", None)
        self.assertEqual(before, after)

    def test_update_refuses_a_register_that_it_cannot_edit_in_place(self):
        path = self.write_register(end="")
        before = path.read_bytes()
        with self.assertRaisesRegex(ValueError, "needs its comparison on a line of its own"):
            self.register.write_ledger_calls(path)
        self.assertEqual(path.read_bytes(), before)

    def test_a_record_with_rows_must_name_the_row_and_finalize_its_operations(self):
        call = {"operation": "keep", "result": "applied", "state": "as expected", "finality": BLOCK}
        good = {"rows": {"C-A": ["keep"]}, "calls": [call]}
        for record in (good, {**good, "rows": {"C-A": "keep"}},
                       {**good, "calls": [{**call, "operation": "both", "claims": [call]}]}):
            with self.subTest(record=record):
                self.write_record(**record)
                self.register.validate_comparison(self.row, set())
        self.refuse_records(
            {**good, "rows": {"C-B": ["keep"]}}, {**good, "rows": {"C-A": []}},
            {**good, "rows": {"C-A": ["keep", "spend"]}},
            {**good, "calls": [{**call, "result": "refused"}]},
            {**good, "calls": [{**call, "result": "refused", "claims": [{"operation": "keep"}]}]},
            {**good, "calls": [{**call, "finality": None}]},
            {**good, "calls": [{**call, "finality": {**BLOCK, "outcome": "TxFailed"}}]},
            {**good, "calls": [{**call, "operation": "both",
                                "claims": [{**call, "result": "refused"}]}]},
            {**good, "calls": [{**call, "status": "needs evidence"}]},
            {**good, "status": "needs evidence"},
            {**good, "target": "ledger 9.2.0, zkir 3.2.1", "needed": self.TARGET},
            {**good, "calls": [], "contracts": [{"deployment": BLOCK}]})

    def test_a_module_without_functions_provides_no_proof(self):
        self.write("runtime/tests/a.rs", "pub mod proofs;")
        self.refused("proof test of C-A is missing or makes no proof")

    def test_the_words_need_a_proof_test_too(self):
        self.write("runtime/tests/a.rs", "#[test]\nfn a() { circuit.check(key); }")
        self.refused("proof test of C-A is missing or makes no proof")
        del self.row["compared"]["proofTest"]
        self.refused("word stronger than the evidence for C-A")

    def test_each_overload_needs_its_own_valid_proof_test(self):
        self.write("runtime/tests/a.rs",
                   "#[test]\nfn a() { circuit.prove(key); }\n#[test]\nfn b() { circuit.prove(key); }")
        names = ["runtime/tests/a.rs::a", "runtime/tests/a.rs::b"]
        self.row["compared"]["proofTest"] = names
        self.register.validate_comparison(self.row, set())
        names[1] = "runtime/tests/a.rs::absent"
        self.refused("makes no proof: runtime/tests/a.rs::absent")
        for invalid in ([], [names[0], names[0]], [None]):
            self.row["compared"]["proofTest"] = invalid
            self.refused("proof test invalid for C-A")

    def test_a_proof_through_a_function_counts_and_a_function_is_no_test(self):
        self.write("runtime/tests/a.rs",
                   "#[test]\nfn a() { both(); }\nfn both() { one(); }\n"
                   "fn one() { circuit.prove(key); }\n#[test]\nfn none() { circuit.check(key); }")
        self.register.validate_comparison(self.row, set())
        for name in ("both", "none", "absent"):
            with self.subTest(name=name):
                self.row["compared"]["proofTest"] = f"runtime/tests/a.rs::{name}"
                self.refused(f"makes no proof: runtime/tests/a.rs::{name}")

    def test_funded_proof_needs_both_active_includes(self):
        localnet = "runtime/src/localnet"
        paths = ("tests/maps.rs", "tests/funded_ledger.rs")
        self.write(f"{localnet}/{paths[0]}", "#[test]\nfn maps() { ledger.submit(); }")
        helper = "impl FundedLedgerTest {\n    fn submit() { circuit.prove(key); }\n}"
        self.write(f"{localnet}/{paths[1]}", helper)
        self.write(f"{localnet}/cached.rs", helper.replace("prove(", "load_cached("))
        includes = [f'include!("{path}");' for path in paths]
        source = self.root / localnet / paths[0]

        def credited(lines):
            self.write(f"{localnet}/tests.rs", "\n".join(lines))
            self.register.proof_tests.cache_clear()
            return self.register.proof_tests(source)

        for index, line in enumerate(includes):
            for replacement in ("", 'include!("cached.rs");', f"// {line}", f"/*\n{line}\n*/",
                                f'r#"{line}"#', f'include!("cached.rs"); // {line}'):
                with self.subTest(path=paths[index], replacement=replacement):
                    changed = includes.copy()
                    changed[index] = replacement
                    self.assertEqual(credited(changed), set())
                    self.assertEqual(credited(includes), {"maps"})

    def test_proved_accessor_does_not_make_a_proof(self):
        self.write("runtime/tests/a.rs",
                   "#[test]\nfn a() { let proved = || cache.get(); proved().native(); }")
        self.refused("proof test of C-A is missing or makes no proof")

    def test_only_prover_methods_start_a_proof_chain(self):
        path = "runtime/tests/a.rs"
        for method in ("prove", "prove_locally", "prove_call"):
            call = f"circuit.{method}(key)"
            for body in ("", call.replace(method, "proved"), call.replace(method, method + "_cached"),
                         f"/* {call} */", f'"{call}"', f"// {call}"):
                with self.subTest(method=method, body=body):
                    self.write(path, f"#[test]\nfn a() {{ {body}\n}}")
                    self.register.proof_tests.cache_clear()
                    self.refused("proof test of C-A is missing or makes no proof")
            self.write(path, f"#[test]\nfn a() {{ {call}; }}")
            self.register.proof_tests.cache_clear()
            self.register.validate_comparison(self.row, set())

    def test_without_the_record_no_program_counts(self):
        (self.root / "docs/compatibility/compact-runs.json").unlink()
        self.refused("missing docs/compatibility/compact-runs.json, so no Compact program counts")

    def test_only_a_passed_run_of_the_present_files_counts(self):
        program = self.root / "tests/compact/a.mjs"
        for change, message in (({"result": "exited with 1"}, "exited with 1"),
                                ({"compactc": "0.36.1 (7fa3a117c 2026-11-11)"},
                                 "ran with 0.36.1 (7fa3a117c 2026-11-11)"),
                                ({"sha256": "0" * 64}, "a.mjs changed after the run")):
            with self.subTest(message=message):
                self.record_run(**change)
                self.assertEqual(self.register.run_problem(program), message)
                self.refused("Compact level stronger than the evidence for C-A")
        self.record_run()
        self.assertIsNone(self.register.run_problem(program))
        self.write("tests/compact/A.compact", "another circuit")
        self.assertEqual(self.register.run_problem(program), "A.compact changed after the run")
        self.write("tests/compact/b.mjs", "")
        self.assertEqual(self.register.run_problem(self.root / "tests/compact/b.mjs"),
                         "no recorded run")

    def test_the_words_need_a_compact_run(self):
        self.row["compared"]["compact"] = "none"
        self.refused("word stronger than the evidence for C-A")


if __name__ == "__main__":
    unittest.main()
