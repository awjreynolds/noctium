"""Check the ScalarWitness registration replay receipt and its output boundary."""
import hashlib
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
EDITION = json.loads((ROOT / CHECKER["BODY"]["EDITION"]).read_bytes())
ARTIFACTS = EDITION["artifacts"]["sha256"]
RETAINED = (ROOT / CHECKER["REPLAY_RECEIPT"]).read_bytes()


class RegistrationReceiptTest(unittest.TestCase):
    def check_receipt(self, root=ROOT, operation=EDITION["operation"], index=EDITION["entrypointIndex"],
                      artifacts=ARTIFACTS):
        return CHECK_RECEIPT(root, operation, index, artifacts)

    def test_retained_receipt_matches_selected_evidence(self):
        self.assertEqual(self.check_receipt(), json.loads(RETAINED))
        for overrides in ({"operation": "TypedWitness.PairWitness.claim"}, {"index": 1}, {"index": False},
                          {"artifacts": {**ARTIFACTS, "noctium.json": "0" * 64}}):
            with self.subTest(overrides=overrides), self.assertRaisesRegex(ValueError, "selected evidence"):
                self.check_receipt(**overrides)

    def test_pin_rejects_changed_bytes(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = root / CHECKER["REPLAY_RECEIPT"]
            path.parent.mkdir(parents=True)
            with self.assertRaisesRegex(ValueError, "missing regular file"):
                self.check_receipt(root)
            path.symlink_to(ROOT / CHECKER["REPLAY_RECEIPT"])
            with self.assertRaisesRegex(ValueError, "missing regular file"):
                self.check_receipt(root)
            path.unlink()
            path.write_bytes(RETAINED + b" \n")
            with self.assertRaisesRegex(ValueError, "unexpected registration replay receipt"):
                self.check_receipt(root)

    def test_proof_report_alone_does_not_satisfy_receipt_check(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            report = root / CHECKER["RETAINED"]
            report.parent.mkdir(parents=True)
            report.write_bytes((ROOT / CHECKER["RETAINED"]).read_bytes())
            with self.assertRaisesRegex(ValueError, "missing regular file"):
                self.check_receipt(root)

    def exercise_replay(self, *, wrong_output=None, wrong_export=False, inputs=None,
                        error=None, preexisting_report=False):
        report = (ROOT / CHECKER["RETAINED"]).read_bytes()
        outputs = [(ROOT / CHECKER[key]["RETAINED"]).read_bytes() for key in ("WRAPPER", "BODY")]
        outputs.extend([CHECKER["DIAGNOSTIC"], report])
        if wrong_output is not None:
            outputs[wrong_output] += b"changed\n"
        export = b"mock export\n"
        pin = hashlib.sha256(export).hexdigest()
        validate = Mock(side_effect=inputs)
        with TemporaryDirectory() as temporary:
            directory = Path(temporary).resolve()
            receipt = directory / CHECKER["REPLAY_FILENAME"]
            replay_report = directory / "report.json"

            def export_module(command, *, check, stdout, cwd):
                stdout.write(export + b"wrong" if wrong_export else export)
                return subprocess.CompletedProcess(command, 0)

            if preexisting_report:
                replay_report.write_bytes(b"existing\n")
            with patch.dict(REPLAY.__globals__, {"output": Mock(side_effect=outputs), "check_inputs": validate,
                                                 "MODEL": pin, "PROOFS": pin}), \
                    patch.object(subprocess, "run", side_effect=export_module):
                if error is None:
                    REPLAY(directory, directory, "/mock/leanexport")
                    self.assertEqual(receipt.read_bytes(), RETAINED)
                    self.assertEqual(replay_report.read_bytes(), report)
                    self.assertEqual(validate.call_count, 2)
                else:
                    with self.assertRaises(error):
                        REPLAY(directory, directory, "/mock/leanexport")
                    self.assertFalse(receipt.exists())

    def test_success_emits_exact_receipt(self):
        self.exercise_replay()

    def test_failed_checks_emit_no_receipt(self):
        for step in range(4):
            with self.subTest(step=step):
                self.exercise_replay(wrong_output=step, error=ValueError)
        self.exercise_replay(wrong_export=True, error=ValueError)
        self.exercise_replay(inputs=[ValueError("initial input"), None], error=ValueError)
        self.exercise_replay(inputs=[None, ValueError("final input")], error=ValueError)

    def test_receipt_requires_writing_the_replay_report(self):
        self.exercise_replay(preexisting_report=True, error=FileExistsError)


if __name__ == "__main__":
    unittest.main()
