import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
REPORT = runpy.run_path(str(ROOT / "scripts/proofs/report-eligibility-registry.py"))
CHECK = REPORT["funded_reference"]
PATH = REPORT["RECEIPT"]
OPERATIONS = [("EligibilityRegistry", 0, "authorize"), ("EscrowVault", 0, "release")]
REGISTRY_PROOFS = "Noctium.EligibilityRegistryVerification"


def source_coverage(contract, entrypoint, proofs=None):
    names = ["functional", "privacy"]
    status = "covered" if proofs else "incomplete"
    policy = f"{proofs}.policy"
    return {
        "schemaVersion": 1, "kind": "source-proof-coverage", "contract": contract, "status": status,
        "binding": REPORT["SOURCE"]["COVERAGE_BINDING"], "invalidRegistrations": [],
        "sourceProofsRechecked": True, "nativeVerification": False, "deployedVerification": False,
        "entrypoints": [{
            "index": 0, "entrypoint": entrypoint, "status": status,
            "policyPairing": "matched" if proofs else "incomplete",
            "compatiblePolicyPairs": [{role + "Policy": policy for role in names}] if proofs else [],
            "mismatchedPolicyPairs": [], "missingRoles": [] if proofs else names, "ambiguousRoles": [],
            "roles": [dict(role=role, status="covered" if proofs else "missing", duplicateRegistrationCount=0,
                           registrations=[{"policy": policy, "proof": f"{proofs}.{role}"}] if proofs else [])
                      for role in names],
        }],
    }


class SourceCoverageTests(unittest.TestCase):
    def setUp(self):
        experiments = ROOT / "build/experiments"
        experiments.mkdir(parents=True, exist_ok=True)
        scratch = tempfile.TemporaryDirectory(prefix="escrow-coverage-test.", dir=experiments)
        self.addCleanup(scratch.cleanup)
        self.work = Path(scratch.name)
        self.registry = source_coverage("EligibilityRegistry", "authorize", REGISTRY_PROOFS)
        self.vault = source_coverage("EscrowVault", "release")

    def check(self, reports, operations=OPERATIONS):
        (self.work / "coverage.log").write_text("".join(
            f"NOCTIUM_SOURCE_PROOF_COVERAGE {json.dumps(report)}\n" for report in reports))
        return REPORT["check_registration"](self.work, operations)

    def test_requires_both_reported_contracts(self):
        registry, vault = self.registry, self.vault
        self.assertEqual(self.check([vault, registry]), {"EligibilityRegistry": registry, "EscrowVault": vault})
        for name, reports, expected in (
            ("missing", [registry], "escrow_coverage_contract_mismatch"),
            ("duplicate", [registry, vault, vault], "duplicate_escrow_coverage_contract"),
            ("extra", [registry, vault, source_coverage("OtherVault", "release")],
             "escrow_coverage_contract_mismatch"),
        ):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, expected):
                self.check(reports)

    def test_rejects_missing_and_extra_emitted_entrypoints(self):
        for operations in (OPERATIONS[:1], OPERATIONS + [("EscrowVault", 1, "alias")]):
            with (
                self.subTest(operations=operations),
                self.assertRaisesRegex(ValueError, "escrow_emitted_entrypoint_mismatch"),
            ):
                self.check([self.registry, self.vault], operations)

    def test_rejects_crossed_registry_roles(self):
        functional, privacy = self.registry["entrypoints"][0]["roles"]
        functional["registrations"], privacy["registrations"] = privacy["registrations"], functional["registrations"]
        with self.assertRaisesRegex(ValueError, "functional_source_registration_mismatch"):
            self.check([self.registry, self.vault])

    def test_rejects_vault_role_claims_wrong_indices_and_numeric_flags(self):
        entrypoint = self.vault["entrypoints"][0]
        for name, vault in (
            ("covered", source_coverage("EscrowVault", "release", REGISTRY_PROOFS)),
            ("index", self.vault | {"entrypoints": [entrypoint | {"index": 1}]}),
            ("flag", self.vault | {"deployedVerification": 0}),
        ):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "vault_coverage_mismatch"):
                self.check([self.registry, vault])

    def test_linked_vault_reference_is_an_open_gate_with_no_added_role(self):
        pin = "a1" * 32
        policy = f"{REGISTRY_PROOFS}.policy"
        roles = []
        for role in ("functional", "privacy"):
            obligation = f"Noctium.Verification.{role.title()}Obligation"
            proposition = f"{obligation} {policy}"
            roles.append(dict(schemaVersion=1, role=role, obligationDeclaration=obligation,
                              policyDeclaration=policy, proofDeclaration=f"{REGISTRY_PROOFS}.{role}",
                              proposition=proposition, policyNormalizedProposition=proposition, axioms=[]))
        audit = dict(roleRecords=roles, proofExportSha256=pin,
                     specification={"privacyScope": "successful-only-under-pinned-precondition"})
        bound = dict(targetProfile={"name": "midnight-ledger-10-zkir-4.0.0-rc.2", "sha256": pin},
                     manifest={"file": "noctium.json", "sha256": pin}, artifacts=[])
        build = REPORT["build"]
        self.check([self.registry, self.vault])
        output = b"EligibilityRegistry.authorize: 28 instructions, 12 operations, 12 mutations rejected\n"
        with (
            patch.dict(build.__globals__, check_audit=lambda *_: (audit, b"fixture audit", roles),
                       bind=lambda _: (bound, OPERATIONS, "fixture receipt", {})),
            patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, stdout=output)),
        ):
            profile = build(self.work, pin)
        self.assertEqual([role["proofDeclaration"] for role in profile["roles"]],
                         [f"{REGISTRY_PROOFS}.functional", f"{REGISTRY_PROOFS}.privacy"])
        gates = {gate["name"]: gate for gate in profile["gates"]}
        self.assertEqual(gates["source-entrypoint-inventory"]["status"], "checked")
        gate = gates["linked-vault-source-roles"]
        self.assertEqual(gate["status"], "missing")
        self.assertIn("Noctium.EligibilityEscrowCompositionProof.vault_cannot_run_alone", gate["evidence"])
        self.assertIn("proofs/EligibilityEscrowComposition.lean", gate["evidence"])
        self.assertIn("examples/EligibilityEscrowComposition.lean", gate["evidence"])


class ReceiptReferenceTests(unittest.TestCase):
    def setUp(self):
        self.receipt = json.loads(PATH.read_bytes())

        def operation(role):
            bundle = self.receipt["bundles"][role]
            return {"manifest": {"sha256": "shared"},
                    "targetProfile": {"name": self.receipt["chain"]["profile"]},
                    "artifacts": [{"file": f"{role}.{kind}", "role": kind, "sha256": bundle[key]}
                                  for kind, key in (("impact", "impactSha256"), ("zkir", "circuitSha256"))]}

        self.registry = operation("registry")
        self.vault = operation("vault")

    def test_reference_scope(self):
        evidence, related = CHECK(PATH, self.registry, self.vault)
        self.assertIn("40 registry and 87 vault", evidence)
        self.assertIn("does not replay proofs or verify ledger finality", evidence)
        self.assertEqual(related[PATH.name], REPORT["RECEIPT_SHA256"])
        for role, statement in self.receipt["leanVerifiedStatements"].items():
            self.assertEqual(related[role + "Statement"], statement["sha256"])

    def test_altered_and_truncated_receipt(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / PATH.name
            path.write_bytes(PATH.read_bytes())
            CHECK(path, self.registry, self.vault)
            self.receipt["postFinalReplay"]["vaultStateUnchanged"] = False
            for raw, reason in ((json.dumps(self.receipt).encode(), "funded_receipt_mismatch"),
                                (PATH.read_bytes()[:100], "invalid_json:reference")):
                path.write_bytes(raw)
                with self.assertRaisesRegex(ValueError, f"^{reason}$"):
                    CHECK(path, self.registry, self.vault)

    def test_different_emission(self):
        self.vault["manifest"]["sha256"] = "other"
        with self.assertRaisesRegex(ValueError, "funded_emission_mismatch"):
            CHECK(PATH, self.registry, self.vault)

    def test_changed_operation(self):
        for role, operation in (("registry", self.registry), ("vault", self.vault)):
            for item in operation["artifacts"]:
                original = item["sha256"]
                item["sha256"] = "0" * 64
                with self.assertRaisesRegex(ValueError, role + "_artifact_mismatch"):
                    CHECK(PATH, self.registry, self.vault)
                item["sha256"] = original


if __name__ == "__main__":
    unittest.main()
