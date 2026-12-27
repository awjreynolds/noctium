"""Check the ScalarWitness registration replay receipt and its output boundary."""
import hashlib
import re
import json
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-registration.py"))
REPLAY = CHECKER["replay"]
CHECK_RECEIPT = CHECKER["check_replay_receipt"]
RECEIPTS = runpy.run_path(str(ROOT / "tests/sdk_registration_receipts.py"))
COMMITTED = (ROOT / CHECKER["REPLAY_RECEIPT"]).read_bytes()
ARTIFACTS = json.loads(COMMITTED)["artifactSha256"]
CURRENT = {
    "schemaVersion": 2, "operation": CHECKER["OPERATION"], "entrypointIndex": 0,
    "artifactSha256": ARTIFACTS, "wrapperReportSha256": CHECKER["WRAPPER"]["REPORT"],
    "bodyReportSha256": CHECKER["BODY"]["REPORT"], "proofReportSha256": CHECKER["REPORT"],
    "diagnosticSha256": hashlib.sha256(CHECKER["DIAGNOSTIC"]).hexdigest(), **RECEIPTS["RUN"]}
RETAINED = RECEIPTS["NAMED"]["render"](CURRENT)


class CommittedReceipt(unittest.TestCase):
    def test_the_committed_receipt_is_current(self):
        self.assertEqual(CHECK_RECEIPT(ROOT, CHECKER["OPERATION"], 0, ARTIFACTS), json.loads(COMMITTED))


class RegistrationReceiptTest(unittest.TestCase):
    def setUp(self):
        self.path = RECEIPTS["name_as_current"](self, CHECKER, RETAINED)

    def check_receipt(self, root=ROOT, operation=CHECKER["OPERATION"], index=0,
                      artifacts=ARTIFACTS):
        return CHECK_RECEIPT(root, operation, index, artifacts)

    def test_retained_receipt_matches_selected_evidence(self):
        self.assertEqual(self.check_receipt(), json.loads(RETAINED))
        for overrides in ({"operation": "TypedWitness.PairWitness.claim"}, {"index": 1}, {"index": False},
                          {"artifacts": {**ARTIFACTS, "noctium.json": "0" * 64}}):
            field = {"index": "entrypointIndex", "artifacts": "artifactSha256.noctium.json",
                     "operation": "operation"}[next(iter(overrides))]
            with self.subTest(overrides=overrides), self.assertRaisesRegex(ValueError, re.escape("receipt." + field) + "$"):
                self.check_receipt(**overrides)

    def test_pin_rejects_changed_bytes(self):
        self.path.unlink()
        with self.assertRaisesRegex(ValueError, "missing regular file"):
            self.check_receipt()
        self.path.symlink_to(ROOT / CHECKER["RETAINED"])
        with self.assertRaisesRegex(ValueError, "missing regular file"):
            self.check_receipt()
        self.path.unlink()
        self.path.write_bytes(RETAINED + b" \n")
        with self.assertRaisesRegex(ValueError, "unexpected registration replay receipt"):
            self.check_receipt()

    def test_each_changed_value_is_refused_under_its_own_digest(self):
        self.assertEqual(self.check_receipt(), CURRENT)
        paths = set()
        for path, raw in RECEIPTS["faults"](CURRENT):
            paths.add(path[0])
            RECEIPTS["name_as_current"](self, CHECKER, raw)
            with self.subTest(path=path):
                if path == ("compilerDigest",):
                    self.check_receipt()
                    with self.assertRaisesRegex(ValueError, "another compilerDigest"):
                        self.exercise_replay()
                else:
                    reason = {"commit": "^no commit:", "targetProfile": "^old target:"}.get(
                        path[0], re.escape("registration selected evidence: receipt." + ".".join(path)) + "$")
                    with self.assertRaisesRegex(ValueError, reason):
                        self.check_receipt()
        self.assertEqual(paths, set(CURRENT))

    def test_a_missing_or_malformed_run_is_refused(self):
        for key, raw in RECEIPTS["bad_runs"](CURRENT):
            RECEIPTS["name_as_current"](self, CHECKER, raw)
            with self.subTest(key=key, raw=raw), self.assertRaisesRegex(
                    ValueError, f"does not name its {key}|no {key}|old target"):
                self.check_receipt()

    def exercise_replay(self, *, wrong_output=None, wrong_export=False, inputs=None,
                        error=ValueError, text=None, preexisting_report=False, written=False,
                        old_report=False, new_report=False, runs=(RECEIPTS["LATER"], RECEIPTS["LATER"])):
        audit = json.loads((ROOT / CHECKER["RETAINED"]).read_bytes())
        audit.pop("commit", None)
        render = RECEIPTS["NAMED"]["render"]
        report = json.dumps(audit, sort_keys=True).encode() + b"\n"
        outputs = [(ROOT / CHECKER[key]["RETAINED"]).read_bytes() for key in ("WRAPPER", "BODY")]
        outputs.extend([CHECKER["DIAGNOSTIC"], report])
        if new_report:
            outputs[3] = json.dumps({**audit, "proofExportSha256": "0" * 64}).encode()
        elif wrong_output is not None:
            outputs[wrong_output] += b"changed\n"
        export = b"mock export\n"
        pin = hashlib.sha256(export).hexdigest()
        validate = Mock(side_effect=inputs)
        with TemporaryDirectory() as temporary:
            directory = Path(temporary).resolve()
            retained = directory / "retained.json"
            retained.write_bytes(render(audit if old_report else {**audit, "commit": "1" * 40}))
            receipt = directory / CHECKER["REPLAY_FILENAME"]
            replay_report = directory / "report.json"

            def export_module(command, *, check, stdout, cwd):
                stdout.write(export + b"wrong" if wrong_export else export)
                return subprocess.CompletedProcess(command, 0)

            if preexisting_report:
                replay_report.write_bytes(b"existing\n")
            with patch.dict(REPLAY.__globals__, {"output": Mock(side_effect=outputs), "check_inputs": validate,
                                                 "RETAINED": str(retained),
                                                 "SDK": {"emitted_operation": lambda *_: (0, ARTIFACTS)},
                                                 "MODEL": pin, "PROOFS": pin}), \
                    patch.dict(CHECKER["NAMED"], committed_identity=Mock(side_effect=runs)), \
                    patch.object(subprocess, "run", side_effect=export_module):
                if text is None:
                    REPLAY(directory, directory, "/mock/leanexport")
                    self.assertEqual(receipt.read_bytes(), RECEIPTS["later"](RETAINED))
                    self.assertEqual(replay_report.read_bytes(),
                                     render({**audit, "commit": RECEIPTS["LATER"]["commit"]}))
                    self.assertEqual(validate.call_count, 2)
                else:
                    with self.assertRaisesRegex(error, text):
                        REPLAY(directory, directory, "/mock/leanexport")
                    self.assertEqual(receipt.exists(), written)
                    if written:
                        expected = json.loads(RECEIPTS["later"](RETAINED))
                        if old_report or new_report:
                            expected["proofReportSha256"] = hashlib.sha256(replay_report.read_bytes()).hexdigest()
                            self.assertNotEqual(expected["proofReportSha256"], CHECKER["REPORT"])
                        self.assertEqual(receipt.read_bytes(), render(expected))

    def test_success_emits_exact_receipt(self):
        self.exercise_replay()

    def test_failed_checks_emit_no_receipt(self):
        self.exercise_replay()
        for step, text in enumerate((
            "unexpected syntax report SourceReconstruction", "unexpected syntax report Body",
            "registration driver did not confirm the compiled claim",
        )):
            with self.subTest(step=step):
                self.exercise_replay(wrong_output=step, text=text)
        self.exercise_replay(wrong_export=True, text=r"unexpected registration input model\.ndjson")
        self.exercise_replay(inputs=[ValueError("initial input"), None], text="initial input")
        self.exercise_replay(inputs=[None, ValueError("final input")], text="final input")

        refusal = ValueError("uncommitted source changes")
        self.exercise_replay(runs=[refusal], text="uncommitted source changes")
        self.exercise_replay(runs=[RECEIPTS["LATER"], RECEIPTS["RUN"]], text="checkout changed")

    def test_an_old_receipt_is_refused_after_the_new_one_is_written(self):
        old = {key: value for key, value in CURRENT.items() if key not in RECEIPTS["RUN"]}
        RECEIPTS["name_as_current"](self, CHECKER, RECEIPTS["NAMED"]["render"](old))
        self.exercise_replay(text="old record format", written=True)

    def test_a_changed_report_is_refused_after_the_receipt_that_names_it_is_written(self):
        self.exercise_replay(new_report=True, text="another proofExportSha256", written=True)
        self.exercise_replay(old_report=True, text="another commit", written=True)

    def test_receipt_requires_writing_the_replay_report(self):
        self.exercise_replay()
        self.exercise_replay(preexisting_report=True, error=FileExistsError, text=r"report\.json")


if __name__ == "__main__":
    unittest.main()
