"""Check that kept ScalarWitness runs need a signature, one program and their own receipts."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

import scalar_review
import synthetic_run as synthetic

CHECKER = runpy.run_path(str(Path(__file__).with_name("check-scalar-runs.py")))
NATIVE = CHECKER["NATIVE"]
OPERATION = synthetic.OPERATION
IDENTITY = {"profile": NATIVE["PROFILE"], "entrypoint": NATIVE["OP"], "k": 9,
            "genesis": NATIVE["FINALITY"]["GENESIS"], "parametersSha256": NATIVE["FINALITY"]["SRS"],
            "manifestSha256": OPERATION["manifestSha256"], "impactSha256": OPERATION["planSha256"],
            "circuitSha256": synthetic.digest("circuit"), "witnessControlSha256": synthetic.digest("control")}
RECORDED = {**IDENTITY, "sourceReviewSha256": synthetic.SOURCE_REVIEW}


class KeptRuns(unittest.TestCase):
    def setUp(self):
        self.runs = {"hosts": synthetic.summary("hosts")}
        for run in NATIVE["PACKAGES"]:
            self.runs[run] = synthetic.RUNS["native_audit"](
                RECORDED, run, NATIVE["MOBILE"], lost=run == "native-loss")
        self.enterContext(patch.dict(CHECKER["PUBLICATION"], check_publication=lambda directory, summary: None))
        self.enterContext(patch.dict(NATIVE, current_subject=lambda: IDENTITY))

    def raws(self):
        return {run: json.dumps(record).encode() for run, record in self.runs.items()}

    def run_command(self, *options):
        output, errors = io.StringIO(), io.StringIO()
        with patch("sys.argv", ["runs", "report", *options]), redirect_stdout(output), redirect_stderr(errors):
            try:
                CHECKER["main"]()
                code = 0
            except SystemExit as stopped:
                code = stopped.code
        return code, output.getvalue()

    def test_signed_runs_pass_together(self):
        with synthetic.signed_runs(self.raws()):
            code, output = self.run_command()
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(output), {
            "deployments": 4, "receipts": 12, "releaseApproved": False,
            "runs": {"hosts": "signed", "native": "paused", "native-loss": "paused"}})

    def test_an_unsigned_missing_or_changed_run_is_an_error(self):
        with synthetic.signed_parts(synthetic.UNSIGNED):
            self.assertIn("source part of the ScalarWitness review is not signed", self.run_command()[0])
        raws = self.raws()
        for run in raws:
            if run != "hosts":
                with synthetic.signed_runs(raws):
                    Path(scalar_review.RUNS[run]).write_bytes(b"stale")
                    self.assertEqual(self.run_command()[0], 0)
                    with self.assertRaisesRegex(ValueError, "changed after it was signed"):
                        self.compare_all()
                continue
            others = {name: raw for name, raw in raws.items() if name != run}
            with self.subTest(unsigned=run), synthetic.signed_runs(others):
                Path(scalar_review.RUNS[run]).write_bytes(raws[run])
                self.assertIn("does not sign the run", self.run_command()[0])
            with self.subTest(changed=run), synthetic.signed_runs(raws):
                Path(scalar_review.RUNS[run]).write_bytes(raws[run] + b" ")
                self.assertIn("changed after it was signed", self.run_command()[0])
            with self.subTest(missing=run), synthetic.signed_runs(raws):
                Path(scalar_review.RUNS[run]).unlink()
                self.assertIn("No such file", self.run_command()[0])

    def test_a_reviewed_source_changed_after_the_signature_ends_every_run(self):
        with synthetic.signed_runs(self.raws(), synthetic.OLDER_SOURCE_PART):
            self.assertIn("SDKScalarPolicy.lean changed after", self.run_command()[0])

    def test_a_candidate_is_checked_but_never_passes(self):
        raws = self.raws()
        with synthetic.signed_runs({}):
            for run, raw in raws.items():
                Path(scalar_review.RUNS[run]).write_bytes(raw)
            code, output = self.run_command("--candidate")
            self.assertEqual(code, "run part not signed: these runs are no evidence")
            self.assertEqual(json.loads(output)["runs"], {"hosts": "not signed", "native": "paused", "native-loss": "paused"})
            Path(scalar_review.RUNS["hosts"]).unlink()
            code, output = self.run_command("--candidate")
            self.assertIn("no run yet", code)
            self.assertEqual(output, "")

    def test_the_publication_check_decides_about_the_hosts(self):
        def refuse(directory, summary):
            raise ValueError("unexpected live SDK summary")

        with patch.dict(CHECKER["PUBLICATION"], check_publication=refuse), synthetic.signed_runs(self.raws()):
            self.assertIn("unexpected live SDK summary", self.run_command()[0])

    def test_runs_of_different_programs_are_refused(self):
        original = self.runs["hosts"]["operationProfile"]
        for field in ("manifestSha256", "planSha256"):
            self.runs["hosts"]["operationProfile"] = {**original, field: "0" * 64}
            with self.subTest(field=field), synthetic.signed_runs(self.raws()):
                self.assertIn("different programs", self.run_command()[0])

    def compare_all(self):
        return CHECKER["compare"](Path("report"), IDENTITY, scalar_review.signed_run, NATIVE["PACKAGES"])

    def test_no_run_reuses_a_receipt_of_another(self):
        copied = deepcopy(self.runs["native"])
        self.runs["native-loss"].update(receipts=copied["receipts"], starts=copied["starts"])
        with synthetic.signed_runs(self.raws()):
            with self.assertRaisesRegex(ValueError, "reused contract"):
                self.compare_all()
        chain = self.runs["native"]["receipts"]["rust"]
        for key in ("transactionId", "extrinsicHash"):
            self.runs["native-loss"] = synthetic.RUNS["native_audit"](
                RECORDED, "native-loss", NATIVE["MOBILE"], lost=True)
            second = self.runs["hosts"]["followupReceipts"]["dropped"]["browser"]
            before = second[key]
            second[key] = chain["call"][key]
            with self.subTest(key=key), synthetic.signed_runs(self.raws()):
                with self.assertRaisesRegex(ValueError, f"reused {key}"):
                    self.compare_all()
            second[key] = before


if __name__ == "__main__":
    unittest.main()
