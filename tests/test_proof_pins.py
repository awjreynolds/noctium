import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import claim_fixtures
import record_pins


class ProofPins(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.directory = self.root / "tests/fixtures/claim-manifests"
        for name in ("tests/fixtures/claim-manifests/deployment.json", "scripts/record-pins/private-claim.json",
                     "runtime/include/noctium_native.h"):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, self.root / name)

    def test_fixture_preserves_deployment_except_for_the_header(self):
        claim_fixtures.write(self.root)
        old, new = [json.loads((self.directory / name).read_bytes()) for name in ("deployment.json", "fixture.json")]
        for doc, path in ((old, self.directory / "abi.schema.json"), (new, self.root / "runtime/include/noctium_native.h")):
            row, = [item for item in doc["entries"] if item["role"] == "abi"]
            self.assertEqual(row["sha256"], hashlib.sha256(path.read_bytes()).hexdigest())
            self.assertEqual(row["size"], path.stat().st_size)
            self.assertEqual(row["path"], "schema/" + path.name)
            doc["entries"].remove(row)
        self.assertEqual(old, new)
        record_pins.save("claim-fixtures", record_pins.digests("claim-fixtures", self.root), self.root)
        self.assertEqual(record_pins.digests("claim-fixtures", self.root),
                         record_pins.load("claim-fixtures", record_pins.OWNERS["claim-fixtures"], self.root))

    def test_changed_deployment_with_old_pin(self):
        path = self.directory / "deployment.json"
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "unverified deployment"):
            claim_fixtures.write(self.root)

    def test_sample_swap_during_corpus_replay(self):
        import runpy
        from unittest.mock import patch
        producer = runpy.run_path(str(ROOT / "scripts/proofs/produce-sdk-deployment.py"))
        corpus = producer["CORPUS"]
        with patch.dict(corpus["SAMPLE"], report=lambda *args: {"checked": True}), \
                patch.dict(corpus, report=lambda *args: {"sampleReportSha256": "0" * 64}):
            with self.assertRaisesRegex(ValueError, "sample changed"):
                producer["produce"](None, None, None, None, None, self.root)
        self.assertFalse((self.root / "corpus.json").exists())

    def test_review_pin_edit_without_review_stops_with_diff(self):
        import os
        import runpy
        from contextlib import redirect_stderr
        from io import StringIO
        from unittest.mock import patch
        review = runpy.run_path(str(ROOT / "scripts/proofs/pin_review.py"))
        path = self.root / "source"
        pin = self.root / "checker"
        path.write_text("before")
        old = review["digest"](path.read_bytes())
        pin.write_text(old)
        rows = [("R6-i", "source", old, "checker")]
        with patch.dict(os.environ, NOCTIUM_PIN_REVIEW=str(self.root / "review")), redirect_stderr(StringIO()) as log:
            review["check_sources"]("R6-i", rows, self.root)
            path.write_text("after")
            new = review["digest"](path.read_bytes())
            pin.write_text(new)
            with self.assertRaises(SystemExit) as stop:
                review["check_sources"]("R6-i", rows, self.root)
            self.assertEqual(stop.exception.code, 78)
            for text in ("REVIEW", "-" + old, "+" + new):
                self.assertIn(text, log.getvalue())
            self.assertEqual(pin.read_text(), new)

    def test_changed_root_list_stops_before_export(self):
        import os
        import runpy
        from contextlib import redirect_stderr
        from io import StringIO
        from unittest.mock import patch
        checker = runpy.run_path(str(ROOT / "scripts/proofs/check-observer-export.py"))
        candidate = self.root / "report.json"
        candidate.write_bytes(b'{"evidence":[]}')
        with patch.dict(os.environ, NOCTIUM_PIN_REVIEW=str(self.root / "review")), redirect_stderr(StringIO()) as log, \
                patch("subprocess.run", return_value=type("Diff", (), {"stdout": "source diff", "stderr": ""})()) as calls:
            with self.assertRaises(SystemExit) as stop:
                checker["audit_report"](self.root, "exporter", module="module", stem="test",
                                        report_pin=checker["REPORT"], model_pin=checker["MODEL"], proofs_pin=checker["PROOFS"])
            self.assertEqual(stop.exception.code, 78)
            self.assertEqual([c.args[0][:2] for c in calls.call_args_list], [["git", "diff"]])
            for text in (checker["REPORT"], hashlib.sha256(candidate.read_bytes()).hexdigest(), "source diff"):
                self.assertIn(text, log.getvalue())

    def test_compiler_product_drift_lists_all_affected_files(self):
        import os
        import runpy
        from contextlib import redirect_stderr
        from io import StringIO
        from unittest.mock import patch
        review = runpy.run_path(str(ROOT / "scripts/proofs/pin_review.py"))
        old = review["digest"](b"old")
        (self.root / "checker").write_text(old)
        case = {"source": "source", "pins": {name: {"sha256": old, "holders": ["checker"]}
                                              for name in ("plan", "noctium.json")}}
        for name in case["pins"]:
            (self.root / name).write_bytes(b"old")
        with patch.dict(os.environ, NOCTIUM_PIN_REVIEW=str(self.root / "review")), redirect_stderr(StringIO()) as log:
            self.assertFalse(review["check_emission"](self.root, case, self.root))
            for name in case["pins"]:
                (self.root / name).write_text(name)
            self.assertTrue(review["check_emission"](self.root, case, self.root))
            for name in case["pins"]:
                self.assertIn("new " + review["digest"](name.encode()), log.getvalue())
            self.assertEqual((self.root / "checker").read_text(), old)
