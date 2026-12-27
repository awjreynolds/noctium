"""Check the independent PrivateClaim ledger record joins without waiving strict roles."""
import copy
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
FOUNDATION = runpy.run_path(str(ROOT / "scripts/proofs/check-foundation-source-profile.py"))
CURRENT = runpy.run_path(str(ROOT / "tests/check-private-claim-current.py"))
PATH = ROOT / "docs/development/private-claim-ledger-review-2026-12-18.json"
PIN = CURRENT["LEDGER_PIN"]
OPERATION = "PrivateClaim.claim"
HASH_AGREEMENT_FIELD = "hashAndNativeImplementationAgreementRequired"


class ArtifactAuditTests(unittest.TestCase):
    def test_each_artifact_audit_claim(self):
        ledger = runpy.run_path(str(ROOT / "scripts/proofs/foundation-private-claim-ledger.py"))
        audit = json.loads(PATH.read_bytes())["artifactAudit"]
        check = ledger["check_audit"]
        check(audit, audit["axioms"])
        for key in (*ledger["REQUIRED"], *ledger["LIMITS"]):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, f"incomplete artifact audit: {key}$"):
                check(audit | {key: int(audit[key])}, audit["axioms"])


class PrivateClaimLedgerDependencyTests(unittest.TestCase):
    def setUp(self):
        self.profile, raw, self.target = FOUNDATION["profile_data"]()
        self.digest = hashlib.sha256(raw).hexdigest()
        self.operation = next(op for op in self.profile["operations"] if op["operation"] == OPERATION)
        operations = [{"operation": op["operation"],
                       "assuranceRoles": FOUNDATION["assurance_rows"](
                           self.profile, self.digest, op["operation"], {})}
                      for op in self.profile["operations"]]
        self.evidence = {"profileSha256": self.digest, "operations": operations}
        self.rows = next(op["assuranceRoles"] for op in operations if op["operation"] == OPERATION)

    def attach(self, path=PATH, pin=PIN, source_report=None, *, rows=None):
        FOUNDATION["attach_private_claim_ledger"](
            self.rows if rows is None else rows, path, pin, self.profile, self.digest,
            self.operation, self.target, source_report)

    def accept_retained_record(self):
        self.attach(rows=copy.deepcopy(self.rows))

    def test_real_record_attaches_to_open_roles_without_altering_strict_findings(self):
        before = FOUNDATION["strict_findings"](self.evidence)
        self.attach()
        self.assertEqual(FOUNDATION["strict_findings"](self.evidence), before)
        support = [(row["role"], row["supplementaryEvidence"][0]) for row in self.rows
                   if "supplementaryEvidence" in row]
        self.assertEqual([role for role, _ in support], ["native-soundness", "native-completeness"])
        self.assertEqual([item["proofDeclaration"] for _, item in support],
                         ["PrivateClaimArtifactCertificate.functional", "PrivateClaimArtifactCertificate.complete"])
        record = json.loads(PATH.read_bytes())
        for _, item in support:
            self.assertEqual(item["recordSha256"], PIN)
            self.assertEqual(item["artifactAuditAxioms"], record["artifactAudit"]["axioms"])
            self.assertNotIn("kernelAxioms", item)
            (premise,) = item["premises"]
            self.assertEqual(premise["kind"], "implementation-agreement")
            self.assertEqual(premise["origin"], "Noctium.Verification.NativeRelation.HashAgreement")
            self.assertEqual(premise["status"], "premise")
            self.assertEqual(premise["usedBy"], [item["proofDeclaration"]])
            self.assertEqual(premise["recordPointer"], f"/artifactAudit/{HASH_AGREEMENT_FIELD}")
            self.assertIs(record["artifactAudit"][HASH_AGREEMENT_FIELD], True)
            for key in ("sourceReportSha256", "auxiliaryStandaloneSha256"):
                self.assertEqual(item["identity"][key], record[key])
        self.assertTrue(all(row["dischargeEvidence"] is None for row in self.rows))

    def test_rejects_missing_false_or_non_boolean_hash_agreement(self):
        self.accept_retained_record()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "ledger.json"
            for replacement in (None, False, 1):
                with self.subTest(replacement=replacement):
                    record = json.loads(PATH.read_bytes())
                    if replacement is None:
                        del record["artifactAudit"][HASH_AGREEMENT_FIELD]
                    else:
                        record["artifactAudit"][HASH_AGREEMENT_FIELD] = replacement
                    raw = json.dumps(record).encode()
                    path.write_bytes(raw)
                    with self.assertRaisesRegex(ValueError, "incomplete artifact audit"):
                        self.attach(path, hashlib.sha256(raw).hexdigest())
                    self.assertFalse(any("supplementaryEvidence" in row for row in self.rows))

    def test_rejects_another_fresh_source_report(self):
        self.accept_retained_record()
        with self.assertRaisesRegex(ValueError, "Foundation identity"):
            self.attach(source_report="0" * 64)
        self.assertFalse(any("supplementaryEvidence" in row for row in self.rows))

    def test_validate_only_rejects_empty_ledger_pin(self):
        result = subprocess.run(
            [sys.executable, "-B", ROOT / "scripts/proofs/check-foundation-source-profile.py",
             "--validate-profile", "--private-claim-ledger-sha256", ""],
            capture_output=True, text=True,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("profile validation cannot replace", result.stderr)

    def test_rejects_output_alias_of_input_before_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "review.json"
            path.write_bytes(PATH.read_bytes())
            alias = path.with_name("report.json")
            alias.hardlink_to(path)
            result = subprocess.run(
                [sys.executable, "-B", ROOT / "scripts/proofs/check-foundation-source-profile.py",
                 "--report", "PrivateClaim.claim=unused", "--artifacts", "PrivateClaim.claim=unused",
                 "--json-output", alias, "--private-claim-ledger-record", path,
                 "--private-claim-ledger-sha256", PIN],
                capture_output=True, text=True,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("input record cannot be the report output", result.stderr)
            self.assertEqual(path.read_bytes(), PATH.read_bytes())

    def test_requires_separate_digest(self):
        self.accept_retained_record()
        separate = "requires a separate reviewed digest"
        for path, pin, text in ((PATH, None, separate), (None, PIN, separate),
                                (PATH, "0" * 64, f"{PATH.name} differs from reviewed evidence")):
            with self.subTest(path=path, pin=pin), self.assertRaisesRegex(ValueError, text):
                self.attach(path, pin)

    def test_rejects_individually_repinned_inconsistent_records(self):
        self.accept_retained_record()
        record = json.loads(PATH.read_bytes())
        identity = "differs from the Foundation identity"
        audit = "has an incomplete artifact audit"
        changes = [
            ("operation", "BoundedScalars.apply", identity),
            ("targetProfileSha256", "0" * 64, identity),
            ("releaseApproved", True, identity),
            ("authoritySourceExportsMatched", 1, identity),
            (("statementIdentity", "modelSha256"), "0" * 64, identity),
            (("statementIdentity", "proofExportSha256"), "0" * 64, identity),
            (("statementIdentity", "profileSha256"), "0" * 64, identity),
            (("sourceObserver", "releasePolicy"), "all", identity),
            (("sourceProofs", "privacy"), record["sourceProofs"]["functional"], identity),
            (("registry", "index"), False, identity),
            (("ledgerSha256", "PrivateClaim.claim.zkir"), "0" * 64, identity),
            (("ledgerSha256", "PrivateClaim.claim.impact.json"), "0" * 64, identity),
            (("ledgerSha256", "noctium.json"), "0" * 64, identity),
            (("artifactAudit", "observer"), "allOutcomes", audit),
            (("artifactAudit", "retainedBytesKernelMatched"), 1, audit),
            (("artifactAudit", "eligibleSourceCompletenessChecked"), False, audit),
            (("artifactAudit", "externalAuthoritySha256"), "", "identity externalAuthoritySha256"),
            ("certificateSha256", "", "identity certificateSha256"),
            ("artifactAudit", [], "expected PrivateClaim ledger review and artifact audit objects"),
            ("openFoundationRoles", [], identity),
            ("openFoundationRequirements", [], identity),
            ("sourceReportSha256", None, "review sourceReportSha256"),
            ("auxiliaryStandaloneSha256", False, "review auxiliaryStandaloneSha256"),
            ("compilerDigest", None, "review compilerDigest"),
        ]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "ledger.json"
            for key, value, text in changes:
                changed = copy.deepcopy(record)
                if text == identity:
                    text += ": " + (key[0] if isinstance(key, tuple) else key) + "$"
                elif text == audit:
                    text += ": " + key[1] + "$"
                if isinstance(key, tuple):
                    changed[key[0]][key[1]] = value
                else:
                    changed[key] = value
                raw = json.dumps(changed).encode()
                path.write_bytes(raw)
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, text):
                    self.attach(path, hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    unittest.main()
