import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "scripts/proofs"
SCRIPT = PROOFS / "replay-eligibility-escrow-source-audit.py"
MAIN = runpy.run_path(str(SCRIPT))["main"]
MODEL = ROOT / "reviewed-model.ndjson"
PROOF = ROOT / "escrow-proof.ndjson"
PIN = "a1" * 32
PREFIX = "Noctium.EligibilityEscrowVerification."
BOOLEANS = {
    "sourceFunctionalChecked": True,
    "sourcePrivacyChecked": True,
    "externalModelPinChecked": True,
    "compiledContractVerified": False,
    "specificationReviewVerified": False,
    "sourceAuthorizationCorrespondenceProved": False,
}
REPORT = {
    "status": "source-functional-and-scoped-privacy-checked",
    "operation": "EligibilityEscrow.release",
    "policy": PREFIX + "policy",
    "functionalProof": PREFIX + "functional",
    "privacyProof": PREFIX + "privacy",
    "trustedModelSha256": PIN,
    "specification": {"privacyScope": "successful-only-under-pinned-precondition",
                      "releasePolicy": "none"},
    **BOOLEANS,
}
CLI = [str(SCRIPT), "replay", "--trusted-model-export", str(MODEL),
       "--proof-export", str(PROOF)]


class EligibilityEscrowSourceAuditTests(unittest.TestCase):
    def replay(self, report):
        child = subprocess.CompletedProcess([], 0, stdout=json.dumps(report).encode())
        stdout = io.TextIOWrapper(io.BytesIO())
        stderr = io.StringIO()
        with (
            patch.object(sys, "argv", [*CLI, "--trusted-model-sha256", PIN]),
            patch("subprocess.run", return_value=child) as audit,
            redirect_stdout(stdout),
            redirect_stderr(stderr),
        ):
            status = MAIN()
        audit.assert_called_once()
        return status, stdout.buffer.getvalue(), stderr.getvalue(), audit.call_args

    def assert_rejected(self, report, error):
        status, output, stderr, _ = self.replay(report)
        self.assertEqual(status, 1)
        self.assertEqual(output, b"")
        self.assertIn(error, stderr)

    def test_replay_requires_explicit_model_digest(self):
        stderr = io.StringIO()
        with (
            patch.object(sys, "argv", CLI),
            patch("subprocess.run") as audit,
            redirect_stderr(stderr),
            self.assertRaises(SystemExit) as exit_status,
        ):
            MAIN()
        self.assertEqual(exit_status.exception.code, 2)
        self.assertIn("--trusted-model-sha256", stderr.getvalue())
        audit.assert_not_called()

    def test_replay_uses_the_supplied_pin_and_exact_proof_roles(self):
        with patch.dict(os.environ, {"LEAN_PATH": "untrusted", "LEAN_SRC_PATH": "untrusted"}):
            status, output, stderr, call = self.replay(REPORT)
        self.assertEqual((status, output, stderr), (0, json.dumps(REPORT).encode(), ""))
        self.assertEqual(call.args[0], [
            sys.executable, "-B", str(PROOFS / "audit-source-proof.py"),
            "--model-export", str(MODEL), "--proof-export", str(PROOF),
            "--trusted-model-sha256", PIN, "--policy", PREFIX + "policy",
            "--functional-proof", PREFIX + "functional", "--privacy-proof", PREFIX + "privacy",
        ])
        self.assertNotIn("LEAN_PATH", call.kwargs["env"])
        self.assertNotIn("LEAN_SRC_PATH", call.kwargs["env"])

    def test_rejects_changed_source_identity(self):
        for field, substitute in {
            "status": "source-functional-only",
            "operation": "EscrowVault.release",
            "policy": PREFIX + "credentialOnlyPolicy",
            "functionalProof": PREFIX + "privacy",
            "privacyProof": PREFIX + "functional",
            "trustedModelSha256": "b2" * 32,
        }.items():
            with self.subTest(field=field):
                self.assert_rejected(REPORT | {field: substitute}, repr(field))

    def test_rejects_changed_privacy_scope_or_release(self):
        for field, substitute in {
            "privacyScope": "all-outcomes-under-pinned-precondition",
            "releasePolicy": "declared-function-unlinked-to-source-authorization",
        }.items():
            with self.subTest(field=field):
                specification = REPORT["specification"] | {field: substitute}
                self.assert_rejected(REPORT | {"specification": specification}, "privacy scope")

    def test_rejects_numeric_values_in_boolean_fields(self):
        for field, expected in BOOLEANS.items():
            for number in (int(expected), float(expected)):
                with self.subTest(field=field, numeric_type=type(number).__name__):
                    self.assert_rejected(REPORT | {field: number}, repr(field))

    def test_rejects_missing_or_inverted_boolean_fields(self):
        for field, expected in BOOLEANS.items():
            with self.subTest(field=field):
                missing = REPORT.copy()
                del missing[field]
                self.assert_rejected(missing, repr(field))
                self.assert_rejected(REPORT | {field: not expected}, repr(field))


if __name__ == "__main__":
    unittest.main()
