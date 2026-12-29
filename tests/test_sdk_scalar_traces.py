"""Join each supporting ScalarWitness trace to the compiled files of its own replay."""
import hashlib
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
COVERAGE = runpy.run_path(str(ROOT / "scripts/proofs/sdk-operation-coverage.py"))
SDK, OPERATION = COVERAGE["SDK"], COVERAGE["OP"]
REGISTRATION = COVERAGE["REGISTRATION"]
RECEIPTS = runpy.run_path(str(ROOT / "tests/sdk_registration_receipts.py"))
RECEIPT = json.loads((ROOT / REGISTRATION["REPLAY_RECEIPT"]).read_bytes())
TRACES = {"scalar_staged_refusal_trace": "STAGED_TRACE", "scalar_pending_lookup_trace": "PENDING_LOOKUP_TRACE",
          "scalar_compiler_agreement_trace": "AGREEMENT_TRACE", "scalar_source_trace": "SOURCE_TRACE",
          "scalar_body_trace": "BODY_TRACE", "scalar_host_inputs_trace": "HOST_INPUTS_TRACE"}
ROW = {"operation": OPERATION, "index": 0, "kind": "entrypoint", "declaration": "TypedWitness.ScalarWitness",
       "circuit": "TypedWitness.scalarRelation", "source": "contracts/WitnessSource.lean",
       "sourceSha256": COVERAGE["BODY_TRACE"]["FRAME_SHA256"], "binding": f"bindings/typescript/{OPERATION}.ts",
       "plan": f"{OPERATION}.impact.json", "zkir": f"{OPERATION}.zkir", "artifactSha256": RECEIPT["artifactSha256"]}


class ScalarTraceTest(unittest.TestCase):
    def setUp(self):
        snapshot = COVERAGE["CHECKERS"][OPERATION]["source_snapshot"]
        folder = Path(self.enterContext(TemporaryDirectory()))
        original = runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["test_input"]
        for name in snapshot():
            target = folder / name
            target.parent.mkdir(parents=True, exist_ok=True)
            if name == ROW["source"]:
                target.write_bytes(original("scripts/proofs/check-sdk-scalar-body.py", name, ROW["sourceSha256"]))
            else:
                target.write_bytes((ROOT / name).read_bytes())
        self.enterContext(patch.dict(snapshot.__globals__, ROOT=folder))
        reports = {name: RECEIPT[name] for name in RECEIPT if name.endswith("ReportSha256")}
        reports["proofReportSha256"] = REGISTRATION["REPORT"]
        current = REGISTRATION["receipt_bytes"](
            OPERATION, 0, RECEIPT["artifactSha256"],
            {**reports, "diagnosticSha256": RECEIPT["diagnosticSha256"]}, RECEIPTS["RUN"])
        RECEIPTS["name_as_current"](self, REGISTRATION, current)
        self.enterContext(patch.dict(COVERAGE["scalar_trace"].__globals__,
                                     supporting_trace=lambda root, operations, checker, scope: scope))

    def test_a_trace_joins_the_files_of_its_replay_and_no_edition(self):
        for name, checker in TRACES.items():
            with self.subTest(name=name):
                self.assertEqual(COVERAGE[name]({OPERATION: ROW}, ROOT), COVERAGE[checker]["SCOPE"])
                self.assertFalse([path for path in COVERAGE[checker]["SUPPORT"] if "edition" in path])

    def test_a_different_proof_report_is_refused(self):
        with patch.dict(REGISTRATION["validate_receipt"].__globals__, REPORT="0" * 64):
            for name in TRACES:
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "receipt.proofReportSha256"):
                    COVERAGE[name]({OPERATION: ROW}, ROOT)

    def test_a_changed_file_is_refused(self):
        self.assertEqual(len(ROW["artifactSha256"]), 6)
        for name in TRACES:
            for path in ROW["artifactSha256"]:
                row = {**ROW, "artifactSha256": {**ROW["artifactSha256"], path: "0" * 64}}
                with self.subTest(name=name, path=path), self.assertRaisesRegex(ValueError, "selected evidence"):
                    COVERAGE[name]({OPERATION: row}, ROOT)


class FreshReceiptTest(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(TemporaryDirectory())).resolve()
        self.current = {}
        for name in ("REGISTRATION", "PAIR_REGISTRATION"):
            checker = COVERAGE[name]
            old = json.loads((ROOT / checker["REPLAY_RECEIPT"]).read_bytes())
            raw = RECEIPTS["NAMED"]["render"]({**old, "schemaVersion": 2, **RECEIPTS["RUN"]})
            path = self.work / "current" / Path(checker["REPLAY_RECEIPT"]).name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(raw)
            self.enterContext(patch.dict(checker, REPLAY_RECEIPT=str(path)))
            self.current[path.name] = raw

    def check(self, **files):
        for name, raw in {**self.current, **files}.items():
            (self.work / name).write_bytes(raw)
        COVERAGE["check_fresh_receipts"](self.work)

    def test_a_directory_without_receipts_is_accepted(self):
        COVERAGE["check_fresh_receipts"](self.work)

    def test_a_fresh_receipt_may_only_have_another_commit(self):
        self.check(**{name: RECEIPTS["later"](raw) for name, raw in self.current.items()})
        for name, raw in self.current.items():
            fault = RECEIPTS["later"](raw, diagnosticSha256="0" * 64)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "another diagnosticSha256"):
                self.check(**{name: fault})

    def test_the_receipt_of_the_other_registration_is_refused(self):
        scalar, pair = self.current
        for name, other in ((scalar, pair), (pair, scalar)):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed value"):
                self.check(**{name: self.current[other]})

    def test_a_dangling_link_is_refused(self):
        (self.work / next(iter(self.current))).symlink_to(self.work / "missing.json")
        with self.assertRaisesRegex(ValueError, "expected regular readback file"):
            COVERAGE["check_fresh_receipts"](self.work)


class EmittedOperationTest(unittest.TestCase):
    def setUp(self):
        self.emitted = Path(self.enterContext(TemporaryDirectory())).resolve() / "first"
        self.emitted.mkdir()
        files = {name: hashlib.sha256(name.encode()).hexdigest() for name in ROW["artifactSha256"]
                 if name != "noctium.json"}
        operation = {key: ROW[key] for key in ("operation", "index", "kind", "declaration", "binding", "plan", "zkir")}
        self.sources = [{"manifestSha256": "1" * 64, "files": files, "operations": [operation]}]
        self.expected = (0, {"noctium.json": "1" * 64, **files})

    def write(self, sources):
        data = json.dumps({"sources": sources}).encode()
        (self.emitted.parent / "sdk-registry.json").write_bytes(data)
        return patch.dict(SDK["emitted_operation"].__globals__, registry_pin=hashlib.sha256(data).hexdigest())

    def test_the_reviewed_registry_gives_the_files_of_one_operation(self):
        with self.write(self.sources):
            self.assertEqual(SDK["emitted_operation"](self.emitted, OPERATION), self.expected)

    def test_an_unreviewed_registry_is_refused(self):
        self.write(self.sources)
        with self.assertRaisesRegex(ValueError, "unreviewed SDK registry"):
            SDK["emitted_operation"](self.emitted, OPERATION)

    def test_a_missing_registry_or_operation_is_refused(self):
        with self.assertRaisesRegex(ValueError, "missing_SDK registry_file"):
            SDK["emitted_operation"](self.emitted, OPERATION)
        for sources in ([], self.sources * 2):
            with self.write(sources), self.assertRaisesRegex(ValueError, "missing from the SDK registry"):
                SDK["emitted_operation"](self.emitted, OPERATION)


if __name__ == "__main__":
    unittest.main()
