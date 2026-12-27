"""Exercise the recorder of the BoundedScalars audit with a small audit program."""
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
record = runpy.run_path(str(ROOT / "scripts/proofs/record-bounded-scalars-audit.py"))
SCOPE = record["record"].__globals__
Compiler = record["COMMITTED_COMPILER"].__globals__["Compiler"]
ReplayError, CURRENT = record["ReplayError"], record["CURRENT"]
COMMIT, COMPILER = "2" * 40, "1" * 64


class BoundedScalarsRecord(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.report = {"status": "passed", "targetProfile": {"name": CURRENT.name},
                       "operationArtifacts": {"targetProfile": {"name": CURRENT.name}}}
        self.commits, self.compilers, self.allowed = [COMMIT], [COMPILER], []
        self.enterContext(patch.dict(
            SCOPE, ROOT=self.root, AUDIT_PROGRAM="audit.py",
            export_model=lambda scratch: scratch / "model.ndjson",
            COMMITTED_COMPILER=lambda root: Compiler(self.next(self.compilers), COMMIT, None),
            REPLAY={"committed_revision": self.revision}))

    def next(self, values):
        return values.pop(0) if len(values) > 1 else values[0]

    def revision(self, records=()):
        self.allowed.append(records)
        return self.next(self.commits)

    def audit(self, code=0):
        (self.root / "audit.py").write_text(
            f"import sys\nassert sys.argv[1] == '--trusted-model-export', sys.argv\n"
            f"print({json.dumps(self.report)!r})\nsys.exit({code})\n")

    def refuse(self, message):
        with self.assertRaisesRegex(ReplayError, message):
            record["record"]()

    def test_the_record_is_the_report_with_commit_and_compiler(self):
        self.audit()
        self.assertEqual(record["record"](),
                         {"commit": COMMIT, "compilerDigest": COMPILER, **self.report})
        self.assertEqual(self.allowed, [(record["RECORD"],)] * 2)

    def test_a_failed_or_incomplete_audit_is_refused(self):
        self.audit()
        record["record"]()
        self.audit(code=3)
        self.refuse("the audit failed:\n.*passed")
        self.report["status"] = "rejected"
        self.audit()
        self.refuse("the audit reports the status rejected")

    def test_another_target_is_refused(self):
        self.audit()
        record["record"]()
        for part, name in ((self.report, "the audit"),
                           (self.report["operationArtifacts"], "the artifacts")):
            with self.subTest(name=name):
                part["targetProfile"] = {"name": "other"}
                self.audit()
                self.refuse(f"{name} used the target other, not {CURRENT.name}")
                part["targetProfile"] = {"name": CURRENT.name}

    def test_a_checkout_that_changes_during_the_audit_is_refused(self):
        self.audit()
        record["record"]()
        self.commits = [COMMIT, "3" * 40]
        self.refuse("the checkout changed during the audit")
        self.commits, self.compilers = [COMMIT], [COMPILER, "4" * 64]
        self.refuse("the checkout changed during the audit")


if __name__ == "__main__":
    unittest.main()
