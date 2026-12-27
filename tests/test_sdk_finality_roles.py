"""Keep local receipt evidence on the exact reviewed operation."""
import json
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT / "sdk/typescript/test"), *sys.path]):
    import scalar_review
    import synthetic_run

COVERAGE = runpy.run_path(str(ROOT / "scripts/proofs/sdk-operation-coverage.py"))


class FinalityRoles(unittest.TestCase):
    def setUp(self):
        self.op = "ConstructorPreflight.inspect"
        self.target = {"name": "test", "sha256": "1" * 64}
        self.role = {"role": "deployed-identity", "status": "missing", "repairAction": "required"}
        self.index = {self.op: {"operation": self.op, "artifactSha256": {"plan": "a" * 64},
                               "roles": [self.role]}}
        self.record = {"operation": self.op, "scope": "retained-disposable-finality",
                       "artifactSha256": {"plan": "a" * 64}, "releaseCredit": False,
                       "targetProfile": self.target, "registrySha256": COVERAGE["SDK"]["registry_pin"],
                       "genesis": COVERAGE["FINALIZED"]["FINALITY"]["AUDIT"]["GENESIS"]}

    def apply(self, **changes):
        COVERAGE["apply_finality"](self.index, self.target, self.op, {**self.record, **changes})

    def test_identity_is_scoped_and_unique(self):
        self.apply()
        self.assertEqual(self.role, {"role": "deployed-identity", "scope": self.record["scope"],
                                     "status": "fixture-identity", "finality": self.record})
        with self.assertRaisesRegex(ValueError, "duplicate deployment"):
            self.apply()

    def test_wrong_identity(self):
        for key, value in (("operation", "ConstructorPreflight.constructor"),
                           ("artifactSha256", {"plan": "b" * 64}), ("genesis", "0" * 64),
                           ("registrySha256", "0" * 64), ("targetProfile", {}),
                           ("releaseCredit", True), ("releaseCredit", 0)):
            with self.subTest(field=key):
                with self.assertRaisesRegex(ValueError, "crossed retained deployment"):
                    self.apply(**{key: value})
                self.assertEqual(self.role["status"], "missing")


class ScalarReviews(unittest.TestCase):
    def setUp(self):
        self.op = COVERAGE["OP"]
        self.role = {"role": "deployed-identity", "status": "missing", "repairAction": "required"}
        self.index = {self.op: {"operation": self.op, "sourceSha256": "a" * 64, "artifactSha256": {},
                                "roles": [self.role]}}
        self.target = {"name": "test", "sha256": "1" * 64}
        self.report = {"operation": self.op, "profile": self.target,
                       "gates": [{"name": "host", "status": "missing", "repairAction": "run"}]}
        self.finality = {
            "operation": self.op, "scope": "retained-scalar-development-finality", "artifactSha256": {},
            "releaseCredit": False, "targetProfile": self.target, "verifierKeySha256": "2" * 64,
            "registrySha256": COVERAGE["SDK"]["registry_pin"], "reportSha256": "3" * 64,
            "genesis": COVERAGE["FINALIZED"]["FINALITY"]["AUDIT"]["GENESIS"]}
        self.checked = []
        self.enterContext(patch.object(scalar_review, "verify_source_review", side_effect=self.verify))
        self.enterContext(patch.dict(COVERAGE["SCALAR_FINALIZED"], check=lambda *_: self.finality))

    def verify(self, *arguments):
        self.checked.append(arguments)

    def review(self):
        reviews = COVERAGE["scalar_reviews"](self.report, b"registry")
        COVERAGE["apply_scalar_finality"](self.index, self.target, reviews)
        return reviews

    def gaps(self, reviews):
        reports = {op: {"evidence": {"operation": op, "gates": []}} for op in COVERAGE["REPORT_DIRS"]}
        result = {"reviews": reviews, "operations": list(self.index.values()), "reports": reports}
        return {name: repair for operation, name, repair in COVERAGE["gaps"](result) if operation == self.op}

    def subjects(self):
        return COVERAGE["gate_subjects"](self.index, {self.op: self.report})

    def test_an_unsigned_review_credits_nothing_and_is_named(self):
        with synthetic_run.signed_runs({}, synthetic_run.UNSIGNED):
            raw = json.dumps({**synthetic_run.UNSIGNED, "part": "run"}).encode()
            Path(scalar_review.FILES["run"]).write_bytes(raw)
            scalar_review.PINS["run"] = scalar_review.sha(raw)
            reviews = self.review()
        self.assertEqual(reviews, {"operation": self.op, "parts": {"source": "not signed", "run": "not signed"},
                                   "runs": dict.fromkeys(("hosts", "native", "native-loss"), "no run yet")})
        self.assertEqual((self.role["status"], self.checked, self.subjects()), ("missing", [], {}))
        self.assertIn("sign those runs", self.role["repairAction"])
        self.assertEqual(self.gaps(reviews).keys(), {
            "deployed-identity", "review/source", "review/run/hosts", "review/run/native", "review/run/native-loss"})

    def test_the_source_part_alone_credits_no_run(self):
        with synthetic_run.signed_runs({}):
            Path(scalar_review.RUNS["hosts"]).write_bytes(b"hosts")
            reviews = self.review()
        self.assertEqual(len(self.checked), 1)
        self.assertEqual(reviews["runs"], {"hosts": "not signed", "native": "no run yet", "native-loss": "no run yet"})
        self.assertEqual((self.role["status"], self.subjects()), ("missing", {}))
        self.assertNotIn("review/source", self.gaps(reviews))
        self.assertTrue(self.gaps(reviews)["review/run/hosts"].startswith("not signed"))

    def test_signed_host_and_native_runs_credit_the_deployment(self):
        for missing in ("hosts", "native"):
            raws = {run: run.encode() for run in ("hosts", "native", "native-loss") if run != missing}
            with self.subTest(missing=missing), synthetic_run.signed_runs(raws):
                self.review()
                self.assertEqual(self.role["status"], "missing")
        with synthetic_run.signed_runs({"hosts": b"hosts", "native": b"native"}):
            reviews = self.review()
        self.assertEqual((self.role["status"], self.role["finality"]), ("fixture-identity", self.finality))
        self.assertEqual(self.gaps(reviews).keys(), {"review/run/native-loss"})
        self.assertEqual(self.subjects()[self.op]["receipts"], {"3" * 64})

    def test_a_signature_for_another_program_and_a_changed_run_are_errors(self):
        with synthetic_run.signed_runs({"hosts": b"hosts"}):
            with patch.object(scalar_review, "verify_source_review", side_effect=ValueError("does not cover")), \
                    self.assertRaisesRegex(ValueError, "does not cover"):
                self.review()
            Path(scalar_review.RUNS["hosts"]).write_bytes(b"other")
            with self.assertRaisesRegex(ValueError, "changed after it was signed"):
                self.review()


if __name__ == "__main__":
    unittest.main()
